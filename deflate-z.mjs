// deflate-z.mjs — zopfli-style optimal-parse DEFLATE, v3 (cached matches + multi-pass DP).
// Pure JS, Node built-ins only. Design (learned from v2's failures):
//  - ONE match-finding pass (hash chains, chain 1024, submatch cache), matches cached
//    in lenArr/distArr and REUSED by every DP pass — v2 re-walked chains per pass.
//  - DP passes (default 3) refine the Huffman cost model; pass 1 starts from FIXED
//    costs, later passes from the previous tokens' frequencies (zopfli's iteration).
//  - DP candidate lengths are precomputed per mlen (bases + range tops), so the hot
//    loop is a tight scan over a small Uint8Array — no LEN_BASE/range math per step.
//  - Finder speed: 18-bit hash (shorter chains), quick-stop tiers (once a good match
//    is in hand, only a short confirmation walk), submatch cache trusted only at 258.
// Returns a complete zlib stream (0x78 0xDA + deflate + adler32). Deterministic.

// ------------------------------------------------------------- tables
const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];

function lenSymbol(len) {
  if (len === 258) return [285, 0];
  for (let s = 0; s < 28; s++) {
    if (len >= LEN_BASE[s] && len < LEN_BASE[s + 1]) return [257 + s, len - LEN_BASE[s]];
  }
  return [284, len - 227];
}
function distSymbol(dist) {
  for (let s = 0; s < 29; s++) {
    const next = s + 1 < 30 ? DIST_BASE[s + 1] : 32769;
    if (dist >= DIST_BASE[s] && dist < next) return [s, dist - DIST_BASE[s]];
  }
  return [29, dist - 24577];
}

const FIXED_LITLEN = new Uint8Array(288);
for (let i = 0; i < 288; i++) FIXED_LITLEN[i] = i < 144 ? 8 : i < 256 ? 9 : i < 280 ? 7 : 8;
const FIXED_DIST = new Uint8Array(30).fill(5);

// Candidate match lengths for each possible longest-match length mlen:
// for every length symbol, its base and its range maximum (capped by mlen).
// Cost only changes at symbol boundaries, so within a range the maximum
// dominates for coverage and the base is needed for alignment.
const CANDS = (() => {
  const offs = new Uint32Array(260);
  const flat = [];
  for (let mlen = 0; mlen <= 259; mlen++) {
    offs[mlen] = flat.length;
    if (mlen < 3) continue;
    const seen = new Set();
    for (let s = 0; s < 29; s++) {
      const base = LEN_BASE[s];
      if (base > mlen) break;
      const rangeMax = s === 28 ? 258 : LEN_BASE[s + 1] - 1;
      const top = Math.min(mlen, rangeMax);
      if (!seen.has(base)) { seen.add(base); flat.push(base); }
      if (top !== base && !seen.has(top)) { seen.add(top); flat.push(top); }
    }
  }
  offs[259] = flat.length;
  return { offs, flat: Uint16Array.from(flat) };
})();

// ------------------------------------------------------- Huffman helpers
function canonicalCodes(lengths) {
  const n = lengths.length;
  const blCount = new Uint16Array(16);
  for (let i = 0; i < n; i++) blCount[lengths[i]]++;
  blCount[0] = 0;
  const nextCode = new Uint32Array(16);
  let code = 0;
  for (let bits = 1; bits < 16; bits++) {
    code = (code + blCount[bits - 1]) << 1;
    nextCode[bits] = code;
  }
  const codes = new Uint32Array(n);
  for (let i = 0; i < n; i++) {
    const len = lengths[i];
    if (len !== 0) codes[i] = reverseBits(nextCode[len]++, len);
  }
  return { codes, lengths };
}
function reverseBits(v, len) {
  let r = 0;
  for (let i = 0; i < len; i++) { r = (r << 1) | (v & 1); v >>>= 1; }
  return r;
}

function lengthLimitedLengths(freqs, maxLen) {
  const n = freqs.length;
  const lengths = new Uint8Array(n);
  const syms = [];
  for (let i = 0; i < n; i++) if (freqs[i] > 0) syms.push(i);
  if (syms.length === 0) return lengths;
  if (syms.length === 1) { lengths[syms[0]] = 1; return lengths; }
  syms.sort((a, b) => freqs[a] - freqs[b] || a - b);
  const cap = 2 * syms.length - 2;
  const lists = [syms.map((s) => ({ f: freqs[s], syms: [s] }))];
  for (let lvl = 1; lvl < maxLen; lvl++) {
    const prev = lists[lvl - 1];
    const packaged = [];
    for (let j = 0; j < prev.length; j += 2) {
      if (j + 1 < prev.length) packaged.push({ f: prev[j].f + prev[j + 1].f, syms: prev[j].syms.concat(prev[j + 1].syms) });
      else packaged.push(prev[j]);
    }
    const leaves = lists[0];
    const merged = [];
    let a = 0, b = 0;
    while (merged.length < cap && (a < packaged.length || b < leaves.length)) {
      if (b >= leaves.length || (a < packaged.length && packaged[a].f <= leaves[b].f)) merged.push(packaged[a++]);
      else merged.push(leaves[b++]);
    }
    lists.push(merged);
  }
  const finalList = lists[maxLen - 1];
  for (const item of finalList) for (const s of item.syms) lengths[s]++;
  return lengths;
}

// ---------------------------------------------------------- bit writer
class BitWriter {
  constructor(capacity) {
    this.buf = new Uint8Array(Math.max(1024, capacity));
    this.at = 0;
    this.acc = 0;
    this.nbits = 0;
  }
  grow() {
    const nb = new Uint8Array(this.buf.length * 2);
    nb.set(this.buf.subarray(0, this.at));
    this.buf = nb;
  }
  write(value, len) {
    this.acc |= (value & ((1 << len) - 1)) << this.nbits;
    this.nbits += len;
    while (this.nbits >= 8) {
      if (this.at >= this.buf.length) this.grow();
      this.buf[this.at++] = this.acc & 0xff;
      this.acc >>>= 8;
      this.nbits -= 8;
    }
  }
  writeCode(code, len) { this.write(code, len); }
  align() {
    if (this.nbits > 0) {
      if (this.at >= this.buf.length) this.grow();
      this.buf[this.at++] = this.acc & 0xff;
      this.acc = 0; this.nbits = 0;
    }
  }
  pushByte(b) {
    if (this.at >= this.buf.length) this.grow();
    this.buf[this.at++] = b;
  }
  result() { this.align(); return this.buf.subarray(0, this.at); }
}

function adler32(bytes) {
  let a = 1, b = 0;
  for (let i = 0; i < bytes.length;) {
    const end = Math.min(bytes.length, i + 5552);
    for (; i < end; i++) { a += bytes[i]; b += a; }
    a %= 65521; b %= 65521;
  }
  return ((b << 16) | a) >>> 0;
}

// ------------------------------------------------------- block emission
const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];

function dynamicTable(litLen, distLen) {
  let hlit = 29; while (hlit > 0 && litLen[256 + hlit] === 0) hlit--;
  let hdist = 29; while (hdist > 0 && distLen[hdist] === 0) hdist--;
  const hlitCount = 257 + hlit;
  const hdistCount = 1 + hdist;
  const seq = [];
  for (let i = 0; i < hlitCount; i++) seq.push(litLen[i]);
  for (let i = 0; i < hdistCount; i++) seq.push(distLen[i]);
  const clFreq = new Uint32Array(19);
  const items = [];
  let j = 0;
  while (j < seq.length) {
    const v = seq[j];
    let run = 1;
    while (j + run < seq.length && seq[j + run] === v) run++;
    if (v === 0) {
      let left = run;
      while (left >= 11) { const take = Math.min(138, left); items.push([18, 7, take - 11]); clFreq[18]++; left -= take; }
      if (left >= 3) { items.push([17, 3, left - 3]); clFreq[17]++; left = 0; }
      while (left > 0) { items.push([0, 0, 0]); clFreq[0]++; left--; }
    } else {
      items.push([v, 0, 0]); clFreq[v]++;
      let left = run - 1;
      while (left >= 3) { const take = Math.min(6, left); items.push([16, 2, take - 3]); clFreq[16]++; left -= take; }
      while (left > 0) { items.push([v, 0, 0]); clFreq[v]++; left--; }
    }
    j += run;
  }
  const clLen = lengthLimitedLengths(clFreq, 7);
  const { codes: clCodes } = canonicalCodes(clLen);
  let hclen = 19;
  while (hclen > 4 && clLen[CL_ORDER[hclen - 1]] === 0) hclen--;
  let bits = 5 + 5 + 4 + hclen * 3;
  for (const [sym, eb] of items) bits += clLen[sym] + eb;
  return { clLen, clCodes, items, hlitCount, hdistCount, tableBits: bits };
}

function emitDynamicBlock(bw, tokens, litLen, distLen) {
  const { codes: litCodes } = canonicalCodes(litLen);
  const { codes: distCodes } = canonicalCodes(distLen);
  const t = dynamicTable(litLen, distLen);
  let hlit = t.hlitCount - 257;
  let hdist = t.hdistCount - 1;
  let hclen = 19;
  while (hclen > 4 && t.clLen[CL_ORDER[hclen - 1]] === 0) hclen--;
  bw.write(hlit, 5);
  bw.write(hdist, 5);
  bw.write(hclen - 4, 4);
  for (let k = 0; k < hclen; k++) bw.write(t.clLen[CL_ORDER[k]], 3);
  for (const [sym, eb, ev] of t.items) {
    bw.writeCode(t.clCodes[sym], t.clLen[sym]);
    if (eb > 0) bw.write(ev, eb);
  }
  for (const tok of tokens) {
    if (tok[0] === 0) {
      bw.writeCode(litCodes[tok[1]], litLen[tok[1]]);
    } else {
      const [lsym, lextra] = lenSymbol(tok[0]);
      const [dsym, dextra] = distSymbol(tok[1]);
      bw.writeCode(litCodes[lsym], litLen[lsym]);
      if (LEN_EXTRA[lsym - 257] > 0) bw.write(lextra, LEN_EXTRA[lsym - 257]);
      bw.writeCode(distCodes[dsym], distLen[dsym]);
      if (DIST_EXTRA[dsym] > 0) bw.write(dextra, DIST_EXTRA[dsym]);
    }
  }
  bw.writeCode(litCodes[256], litLen[256]);
}

function emitFixedBlock(bw, tokens) {
  const { codes: litCodes } = canonicalCodes(FIXED_LITLEN);
  const { codes: distCodes } = canonicalCodes(FIXED_DIST);
  for (const t of tokens) {
    if (t[0] === 0) {
      bw.writeCode(litCodes[t[1]], FIXED_LITLEN[t[1]]);
    } else {
      const [lsym, lextra] = lenSymbol(t[0]);
      const [dsym, dextra] = distSymbol(t[1]);
      bw.writeCode(litCodes[lsym], FIXED_LITLEN[lsym]);
      if (LEN_EXTRA[lsym - 257] > 0) bw.write(lextra, LEN_EXTRA[lsym - 257]);
      bw.writeCode(distCodes[dsym], FIXED_DIST[dsym]);
      if (DIST_EXTRA[dsym] > 0) bw.write(dextra, DIST_EXTRA[dsym]);
    }
  }
  bw.writeCode(litCodes[256], FIXED_LITLEN[256]);
}

function dynamicBitEstimate(tokens, litLen, distLen) {
  let bits = dynamicTable(litLen, distLen).tableBits;
  for (const tok of tokens) {
    if (tok[0] === 0) bits += litLen[tok[1]];
    else {
      const [lsym] = lenSymbol(tok[0]);
      const [dsym] = distSymbol(tok[1]);
      bits += litLen[lsym] + LEN_EXTRA[lsym - 257] + distLen[dsym] + DIST_EXTRA[dsym];
    }
  }
  bits += litLen[256];
  return bits;
}
function fixedBitEstimate(tokens) {
  let bits = 0;
  for (const t of tokens) {
    if (t[0] === 0) bits += FIXED_LITLEN[t[1]];
    else {
      const [lsym] = lenSymbol(t[0]);
      const [dsym] = distSymbol(t[1]);
      bits += FIXED_LITLEN[lsym] + LEN_EXTRA[lsym - 257] + 5 + DIST_EXTRA[dsym];
    }
  }
  bits += FIXED_LITLEN[256];
  return bits;
}

function emitBlockTokens(bw, data, start, end, tokens, litLen, distLen, last) {
  const dynBits = dynamicBitEstimate(tokens, litLen, distLen);
  const fixBits = fixedBitEstimate(tokens);
  const blockLen = end - start;
  const storedBits = 3 + 8 * (blockLen + 5 * Math.ceil(blockLen / 65535));
  const bestBits = Math.min(dynBits, fixBits) + 3;
  if (storedBits <= bestBits) {
    let p = start;
    while (p < end) {
      const chunk = Math.min(65535, end - p);
      const isFinal = last && p + chunk === end;
      bw.write(isFinal ? 1 : 0, 1);
      bw.write(0, 2);
      bw.align();
      bw.pushByte(chunk & 0xff); bw.pushByte((chunk >>> 8) & 0xff);
      bw.pushByte((~chunk) & 0xff); bw.pushByte(((~chunk) >>> 8) & 0xff);
      for (let k = 0; k < chunk; k++) bw.pushByte(data[p + k]);
      p += chunk;
    }
    return;
  }
  bw.write(last ? 1 : 0, 1);
  if (dynBits < fixBits) {
    bw.write(2, 2);
    emitDynamicBlock(bw, tokens, litLen, distLen);
  } else {
    bw.write(1, 2);
    emitFixedBlock(bw, tokens);
  }
}

// ------------------------------------------------------------ cost model
function buildCosts(litLen, distLen) {
  const litCost = new Float64Array(256);
  for (let i = 0; i < 256; i++) litCost[i] = litLen[i] || 9;
  const matchLenCost = new Float64Array(259);
  for (let l = 3; l <= 258; l++) {
    const [lsym] = lenSymbol(l);
    matchLenCost[l] = (litLen[lsym] || 9) + LEN_EXTRA[lsym - 257];
  }
  const distCost = new Float64Array(32769);
  for (let d = 1; d <= 32768; d++) {
    const [dsym] = distSymbol(d);
    distCost[d] = (distLen[dsym] || 5) + DIST_EXTRA[dsym];
  }
  return { litCost, matchLenCost, distCost };
}

// ---------------------------------------------------------- match finder
// One pass over the data. head/prev hash chains (3-byte hash, 18 bits).
// Submatch cache: a found match (len, dist) at i seeds positions i+1..i+len-1
// with (len-k, dist). The cache is trusted ONLY at 258 (skip the walk);
// otherwise it is the floor for the walk (two-byte fast rejection).
// Quick-stop tiers: once a match >= 32 is in hand the walk budget collapses
// (the best match is usually among the most recent entries); >= 128 collapses
// further; 258 stops. opts: chain (1024), quick32 (64), quick128 (16),
// hashBytes (3): with 4, chains are far shorter (a 4-byte pattern is much
// more specific, so the deep coincidental 3-byte matches that forced 512+
// step walks disappear); length-3 matches are then found only via the
// submatch cache. trust (258): skip the walk when the cache is this long.
// Row-aware finder (v4): the filtered stream is rows of fixed stride, so
// most long matches are (a) a run (distance 1) or (b) the same column in a
// previous row (distance k*stride). Check those directly — O(1)-ish — and
// walk the hash chain only when they did not already give a good match,
// with a budget that shrinks as the in-hand match grows (the newest chain
// entries are the most likely to beat it). This replaces the old walk at
// EVERY position (~80 steps/pos) with a walk at few positions.
// opts: stride (row length incl. filter byte; 0 disables row checks),
//   rows (how many previous rows to check, default 8), chain (budget when
//   best<32, default 256), midBudget (best 32..127, default 64),
//   hiBudget (best 128..257, default 16), quick32/quick128 (as before,
//   applied inside the walk), trust (258).
export function findMatches(data, opts = {}) {
  const n = data.length;
  const stride = opts.stride ?? 0;
  const rows = opts.rows ?? 8;
  const chain = opts.chain ?? 256;
  const midBudget = opts.midBudget ?? 64;
  const hiBudget = opts.hiBudget ?? 16;
  const quick32 = opts.quick32 ?? 64;
  const quick128 = opts.quick128 ?? 16;
  const earlyCap = opts.earlyCap ?? 0;
  const earlyLen = opts.earlyLen ?? 32;
  const trust = opts.trust ?? 258;
  // The submatch cache seeds later positions with (len-k, dist) of a found
  // match. With row/run direct checks it is largely redundant; opts.cache
  // === false disables it (floor + seeding) to save the O(len) seed loop.
  const useCache = opts.cache !== false;
  const d = data;
  const HASH_BITS = 18;
  const HASH_SIZE = 1 << HASH_BITS;
  const hash3 = (p) => {
    const v = (d[p] << 16) | (d[p + 1] << 8) | d[p + 2];
    return (Math.imul(v, 2654435761) >>> 14) & (HASH_SIZE - 1);
  };
  const matchLen = (a, b, maxLen, known) => {
    let l = known;
    while (l + 4 <= maxLen) {
      const x = d[a + l] | (d[a + l + 1] << 8) | (d[a + l + 2] << 16) | (d[a + l + 3] << 24);
      const y = d[b + l] | (d[b + l + 1] << 8) | (d[b + l + 2] << 16) | (d[b + l + 3] << 24);
      if (x !== y) break;
      l += 4;
    }
    while (l < maxLen && d[a + l] === d[b + l]) l++;
    return l;
  };
  // fwd[i] = length of the run of identical bytes starting at i.
  const fwd = new Int32Array(n + 1);
  fwd[n] = 0;
  for (let i = n - 1; i >= 0; i--) fwd[i] = d[i] === d[i + 1] ? fwd[i + 1] + 1 : 1;
  const head = new Int32Array(HASH_SIZE).fill(-1);
  const prev = new Int32Array(n).fill(-1);
  const lenArr = new Uint16Array(n);
  const distArr = new Uint16Array(n);
  const NEAR = 8192;
  const nearLenArr = new Uint16Array(n);
  const nearDistArr = new Uint16Array(n);
  const cacheLen = new Int32Array(n);
  const cacheDist = new Int32Array(n);
  let walks = 0;
  let walkSteps = 0;
  let skipped = 0;
  let rowHits = 0;
  const histSteps = new Uint32Array(6);
  const histLen = new Uint32Array(6);
  const stepBucket = (s) => (s <= 8 ? 0 : s <= 32 ? 1 : s <= 128 ? 2 : s <= 512 ? 3 : s <= 1024 ? 4 : 5);
  const lenBucket = (l) => (l < 3 ? 0 : l <= 7 ? 1 : l <= 31 ? 2 : l <= 127 ? 3 : l <= 257 ? 4 : 5);
  for (let i = 0; i < n; i++) {
    if (i + 3 <= n) {
      const h = hash3(i);
      prev[i] = head[h];
      head[h] = i;
    }
    if (i + 3 > n) continue;
    let bestLen = useCache ? cacheLen[i] : 0;
    let bestDist = useCache ? cacheDist[i] : 0;
    let nearLen = 0;
    let nearDist = 0;
    if (bestLen >= trust) { skipped++; lenArr[i] = bestLen; distArr[i] = bestDist; continue; }
    // (a) Run: distance-1 match from the identical-byte run containing i-1.
    if (i > 0 && fwd[i - 1] >= 4) {
      const l = Math.min(fwd[i - 1] - 1, 258, n - i);
      if (l > bestLen) { bestLen = l; bestDist = 1; }
      if (l > nearLen) { nearLen = l; nearDist = 1; }
    }
    // (b) Previous rows, same column: distances k*stride (capped at the
    // DEFLATE max distance 32768 — a larger distance is unencodable and
    // would poison the cache/near candidate).
    if (stride > 0 && bestLen < 258) {
      const maxK = Math.min(rows, Math.floor(i / stride), Math.floor(32768 / stride));
      for (let k = 1; k <= maxK; k++) {
        const dist = k * stride;
        const maxLen = Math.min(258, n - i);
        const len = matchLen(i - dist, i, maxLen, 0);
        if (len > bestLen) { bestLen = len; bestDist = dist; }
        if (dist <= NEAR && len > nearLen) { nearLen = len; nearDist = dist; }
        if (bestLen >= 258) { rowHits++; break; }
      }
    }
    // (c) Hash-chain walk, budget scaled by the match already in hand.
    let steps = 0;
    if (bestLen < 258) {
      const budget0 = bestLen < 32 ? chain : bestLen < 128 ? midBudget : hiBudget;
      const h = hash3(i);
      let cand = head[h] === i ? prev[i] : head[h];
      let budget = budget0;
      walks++;
      while (cand !== -1 && steps < budget) {
        if (earlyCap && steps >= earlyCap && bestLen < earlyLen) break;
        const dist = i - cand;
        if (dist > 32768) break;
        if (bestLen >= 2 && i + bestLen < n) {
          if (d[cand + bestLen] !== d[i + bestLen] || d[cand + bestLen - 1] !== d[i + bestLen - 1]) {
            cand = prev[cand];
            steps++;
            continue;
          }
        }
        if (d[cand] === d[i] && d[cand + 1] === d[i + 1] && d[cand + 2] === d[i + 2]) {
          const maxLen = Math.min(258, n - i);
          const len = matchLen(cand, i, maxLen, 3);
          if (dist <= NEAR && len > nearLen) { nearLen = len; nearDist = dist; }
          if (len > bestLen) {
            bestLen = len;
            bestDist = dist;
            if (len >= 258) break;
            if (len >= 128) budget = Math.min(budget, quick128);
            else if (len >= 32) budget = Math.min(budget, quick32);
          }
        }
        cand = prev[cand];
        steps++;
      }
    } else if (bestDist > 1 && n - i >= 258) {
      // Already hold a 258-match (row/run/cache), but maybe at a far
      // distance. Hunt a NEARER 258-match with a short walk: candidates are
      // visited newest-first, so the first 258 found is the nearest. Filter
      // on byte 257 (the last byte of a 258-match) before the full compare.
      const h = hash3(i);
      let cand = head[h] === i ? prev[i] : head[h];
      const tieBudget = opts.tieBudget ?? 32;
      while (cand !== -1 && steps < tieBudget) {
        const dist = i - cand;
        if (dist > 32768 || dist >= bestDist) break;
        if (d[cand + 257] === d[i + 257] && d[cand] === d[i] && d[cand + 1] === d[i + 1] && d[cand + 2] === d[i + 2]) {
          const len = matchLen(cand, i, 258, 3);
          if (len >= 258) { bestDist = dist; if (dist <= NEAR) { nearLen = 258; nearDist = dist; } break; }
        }
        cand = prev[cand];
        steps++;
      }
    }
    walkSteps += steps;
    histSteps[stepBucket(steps)]++;
    histLen[lenBucket(bestLen)]++;
    if (bestLen >= 3) {
      lenArr[i] = bestLen;
      distArr[i] = bestDist;
      if (nearLen >= 3) { nearLenArr[i] = nearLen; nearDistArr[i] = nearDist; }
      if (useCache) {
        const lim = Math.min(bestLen - 1, n - i - 1);
        for (let k = 1; k <= lim; k++) {
          const sub = bestLen - k;
          if (sub > cacheLen[i + k]) { cacheLen[i + k] = sub; cacheDist[i + k] = bestDist; }
        }
      }
    }
  }
  return { lenArr, distArr, nearLenArr, nearDistArr, stats: { walks, walkSteps, skipped, rowHits, histSteps: [...histSteps], histLen: [...histLen] } };
}

// ---------------------------------------------------------------- DP pass
// Shortest path over [start, end) using the cached matches. Returns tokens +
// frequencies. The hot loop scans CANDS[mlen] (precomputed base+top lengths).
function dpPass(data, start, end, lenArr, distArr, nearLenArr, nearDistArr, costs) {
  const m = end - start;
  const d = data;
  const { litCost, matchLenCost, distCost } = costs;
  const candOffs = CANDS.offs;
  const candFlat = CANDS.flat;
  const cost = new Float64Array(m + 1).fill(Infinity);
  const prevPos = new Int32Array(m + 1);
  const tokLen = new Uint16Array(m + 1);
  const tokDist = new Uint16Array(m + 1);
  cost[0] = 0;
  for (let j = 0; j < m; j++) {
    const ci = cost[j];
    if (ci === Infinity) continue;
    const i = start + j;
    const lc = ci + litCost[d[i]];
    if (lc < cost[j + 1]) {
      cost[j + 1] = lc; prevPos[j + 1] = j; tokLen[j + 1] = 1; tokDist[j + 1] = 0;
    }
    const mlen = lenArr[i];
    if (mlen >= 3) {
      const dc = distCost[distArr[i]];
      const mlc = matchLenCost;
      const from = candOffs[mlen];
      const to = candOffs[mlen + 1];
      for (let c = from; c < to; c++) {
        const l = candFlat[c];
        if (j + l > m) break;
        const mc = ci + mlc[l] + dc;
        if (mc < cost[j + l]) {
          cost[j + l] = mc; prevPos[j + l] = j; tokLen[j + l] = l; tokDist[j + l] = distArr[i];
        }
      }
    }
    // Second candidate: longest match at a near distance (cheap dist code).
    const nlen = nearLenArr ? nearLenArr[i] : 0;
    if (nlen >= 3) {
      const nd = nearDistArr[i];
      if (nd !== distArr[i]) {
        const dc = distCost[nd];
        const mlc = matchLenCost;
        const from = candOffs[nlen];
        const to = candOffs[nlen + 1];
        for (let c = from; c < to; c++) {
          const l = candFlat[c];
          if (j + l > m) break;
          const mc = ci + mlc[l] + dc;
          if (mc < cost[j + l]) {
            cost[j + l] = mc; prevPos[j + l] = j; tokLen[j + l] = l; tokDist[j + l] = nd;
          }
        }
      }
    }
  }
  const tokens = [];
  const litFreq = new Uint32Array(288);
  const distFreq = new Uint32Array(30);
  let j = m;
  while (j > 0) {
    const p = prevPos[j];
    const l = tokLen[j];
    if (l === 1) {
      tokens.push([0, d[start + p]]);
      litFreq[d[start + p]]++;
    } else {
      tokens.push([l, tokDist[j]]);
      const [lsym] = lenSymbol(l);
      const [dsym] = distSymbol(tokDist[j]);
      litFreq[lsym]++;
      distFreq[dsym]++;
    }
    j = p;
  }
  tokens.reverse();
  litFreq[256] = 1;
  return { tokens, litFreq, distFreq };
}

// ------------------------------------------------------------- main entry
// opts: chain (1024), passes (3), quick32 (64), quick128 (16),
//   blockSize (0 = whole input one block), stats (bool).
export function deflateZ(data, opts = {}) {
  const passes = opts.passes ?? 3;
  const blockSize = opts.blockSize ?? 0;
  const n = data.length;
  const tFind0 = Date.now();
  const found = findMatches(data, opts);
  const findMs = Date.now() - tFind0;
  const { lenArr, distArr, nearLenArr, nearDistArr } = found;
  const blocks = [];
  if (blockSize > 0) {
    for (let s = 0; s < n; s += blockSize) blocks.push([s, Math.min(n, s + blockSize)]);
  } else blocks.push([0, n]);
  const blockTables = blocks.map(() => ({ litLen: FIXED_LITLEN, distLen: FIXED_DIST }));
  const blockBest = blocks.map(() => null);
  let dpMs = 0;
  for (let pass = 0; pass < passes; pass++) {
    const t0 = Date.now();
    for (let bi = 0; bi < blocks.length; bi++) {
      const [start, end] = blocks[bi];
      const costs = buildCosts(blockTables[bi].litLen, blockTables[bi].distLen);
      const tk = dpPass(data, start, end, lenArr, distArr, nearLenArr, nearDistArr, costs);
      const ll = lengthLimitedLengths(tk.litFreq, 15);
      const dl = lengthLimitedLengths(tk.distFreq, 15);
      const bits = dynamicBitEstimate(tk.tokens, ll, dl) + 3;
      if (blockBest[bi] === null || bits < blockBest[bi].bits) {
        blockBest[bi] = { tokens: tk.tokens, litLen: ll, distLen: dl, bits };
      }
      blockTables[bi] = { litLen: ll, distLen: dl };
    }
    dpMs += Date.now() - t0;
  }
  const bw = new BitWriter(n + 1024);
  bw.write(0x78, 8);
  bw.write(0xda, 8);
  for (let bi = 0; bi < blocks.length; bi++) {
    const [start, end] = blocks[bi];
    const last = bi === blocks.length - 1;
    const best = blockBest[bi];
    emitBlockTokens(bw, data, start, end, best.tokens, best.litLen, best.distLen, last);
  }
  bw.align();
  const out = bw.result();
  const ad = adler32(data);
  const res = new Uint8Array(out.length + 4);
  res.set(out, 0);
  res[out.length] = (ad >>> 24) & 0xff;
  res[out.length + 1] = (ad >>> 16) & 0xff;
  res[out.length + 2] = (ad >>> 8) & 0xff;
  res[out.length + 3] = ad & 0xff;
  if (opts.stats) res.stats = { findMs, dpMs, walks: found.stats.walks, walkSteps: found.stats.walkSteps, skipped: found.stats.skipped };
  return res;
}

// ------------------------------------------------------------- self-test
if (process.argv[1] && import.meta.url.endsWith(process.argv[1].split('/').pop())) {
  const { inflateSync, deflateSync } = await import('node:zlib');
  const { readFileSync } = await import('node:fs');
  const mode = process.argv[2] ?? 'bench';
  if (mode === 'bench') {
    const summary = JSON.parse(readFileSync('/tmp/png-bench/summary.json', 'utf8'));
    const only = process.argv[3] ? process.argv[3].split(',') : null;
    for (const inst of summary) {
      if (only && !only.includes(inst.id)) continue;
      const data = new Uint8Array(readFileSync(`/tmp/png-bench/${inst.id}-top1.bin`));
      const z9 = Math.min(deflateSync(data, { level: 9 }).length, deflateSync(data, { level: 9, strategy: 1 }).length);
      const t0 = Date.now();
      const out = deflateZ(data, { stats: true });
      const ms = Date.now() - t0;
      const rt = inflateSync(out);
      const ok = rt.length === data.length && rt.every((v, i) => v === data[i]);
      console.log(`${inst.id} n=${data.length} z9=${z9} z=${out.length} (${((100 * (z9 - out.length)) / z9).toFixed(2)}% vs z9, ${(ms / 1000).toFixed(1)}s, find=${out.stats.findMs}ms dp=${out.stats.dpMs}ms, rt=${ok}, walks=${out.stats.walks} steps=${out.stats.walkSteps} skip=${out.stats.skipped})`);
    }
  } else {
    const data = new Uint8Array(readFileSync(process.argv[3]));
    const t0 = Date.now();
    const out = deflateZ(data, { stats: true });
    const ms = Date.now() - t0;
    const rt = inflateSync(out);
    const ok = rt.length === data.length && rt.every((v, i) => v === data[i]);
    const z9 = deflateSync(data, { level: 9 });
    console.log(`n=${data.length} z=${out.length} z9=${z9.length} roundtrip=${ok} ${ms}ms find=${out.stats.findMs}ms dp=${out.stats.dpMs}ms`);
  }
}
