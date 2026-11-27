// png-squeeze-01-run-20261127 — lossless PNG re-encoder (dev version).
// Written by hand in this session for make.fun's png-squeeze bounty.
// Node built-ins only (node:fs, node:path, node:zlib). Deterministic: no
// wall-clock, no randomness; every tie breaks toward the lower filter type /
// the first form, so two runs write identical bytes.
//
// Pipeline per image: decode the stored RGBA PNG -> analyse (colours, grey,
// opaque, transparent key) -> try colour forms (palette by count, palette by
// luminance, grey/RGB/RGBA with optional tRNS key) x filter choices (fixed
// 0-4, minsum, pairs, brute) -> screen each at zlib level 6 -> re-encode the
// best few at level 9 (default + filtered strategy) -> write the smallest
// exact PNG (IHDR, PLTE?, tRNS?, IDAT, IEND).
import { inflateSync, deflateSync, constants } from 'node:zlib';
import { readFileSync, writeFileSync, mkdirSync, readdirSync } from 'node:fs';
import { join } from 'node:path';
import { deflateZ } from './deflate-z.mjs';

// ---------------------------------------------------------------- CRC-32
const CRC_TABLE = (() => {
  const t = new Int32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    t[n] = c;
  }
  return t;
})();
export function crc32(bytes, start = 0, end = bytes.length) {
  let c = -1;
  for (let i = start; i < end; i++) c = CRC_TABLE[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}

// ------------------------------------------------------------ PNG writing
const SIG = Uint8Array.of(137, 80, 78, 71, 13, 10, 26, 10);
const ascii = (s) => Uint8Array.from(s, (ch) => ch.charCodeAt(0));
export function pngOf(chunks) {
  let size = SIG.length;
  for (const [, d] of chunks) size += 12 + d.length;
  const out = new Uint8Array(size);
  const view = new DataView(out.buffer);
  out.set(SIG, 0);
  let at = SIG.length;
  for (const [type, data] of chunks) {
    view.setUint32(at, data.length);
    out.set(ascii(type), at + 4);
    out.set(data, at + 8);
    view.setUint32(at + 8 + data.length, crc32(out, at + 4, at + 8 + data.length));
    at += 12 + data.length;
  }
  return out;
}
export function ihdrOf(width, height, colourType) {
  const d = new Uint8Array(13);
  new DataView(d.buffer).setUint32(0, width);
  new DataView(d.buffer).setUint32(4, height);
  d[8] = 8;
  d[9] = colourType;
  return d;
}

// ------------------------------------------------------------ PNG decoding
export function paeth(a, b, c) {
  const p = a + b - c;
  const pa = p > a ? p - a : a - p;
  const pb = p > b ? p - b : b - p;
  const pc = p > c ? p - c : c - p;
  if (pa <= pb && pa <= pc) return a;
  return pb <= pc ? b : c;
}

export function decodePng(bytes) {
  if (bytes.length < 8 || SIG.some((b, i) => bytes[i] !== b)) throw new Error('bad signature');
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  let at = 8;
  let header = null;
  let palette = null;
  let trns = null;
  const idat = [];
  let ended = false;
  while (at < bytes.length) {
    if (ended) throw new Error('bytes after IEND');
    const len = view.getUint32(at);
    const type = String.fromCharCode(bytes[at + 4], bytes[at + 5], bytes[at + 6], bytes[at + 7]);
    const data = bytes.subarray(at + 8, at + 8 + len);
    at += 12 + len;
    if (type === 'IHDR') {
      const dv = new DataView(data.buffer, data.byteOffset, 13);
      header = { width: dv.getUint32(0), height: dv.getUint32(4), depth: data[8], colourType: data[9], interlace: data[12] };
      if (header.depth !== 8 || header.interlace !== 0) throw new Error('unsupported IHDR');
    } else if (type === 'PLTE') palette = data;
    else if (type === 'tRNS') trns = data;
    else if (type === 'IDAT') idat.push(data);
    else if (type === 'IEND') ended = true;
    else throw new Error('unexpected chunk ' + type);
  }
  if (!header || idat.length === 0) throw new Error('missing IHDR/IDAT');
  const { width, height, colourType } = header;
  const CH = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 }[colourType];
  const stride = width * CH;
  const expected = height * (stride + 1);
  const raw = inflateSync(idat.length === 1 ? idat[0] : Buffer.concat(idat), { maxOutputLength: expected + 1 });
  if (raw.length !== expected) throw new Error('inflate length mismatch');
  const samples = new Uint8Array(height * stride);
  for (let y = 0; y < height; y++) {
    const ft = raw[y * (stride + 1)];
    const src = y * (stride + 1) + 1;
    const o = y * stride;
    const p = o - stride;
    if (ft === 0) samples.set(raw.subarray(src, src + stride), o);
    else if (ft === 1) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (i >= CH ? samples[o + i - CH] : 0);
    } else if (ft === 2) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (y > 0 ? samples[p + i] : 0);
    } else if (ft === 3) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (((i >= CH ? samples[o + i - CH] : 0) + (y > 0 ? samples[p + i] : 0)) >> 1);
    } else if (ft === 4) {
      for (let i = 0; i < stride; i++) {
        const a = i >= CH ? samples[o + i - CH] : 0;
        const b = y > 0 ? samples[p + i] : 0;
        const c = y > 0 && i >= CH ? samples[p + i - CH] : 0;
        samples[o + i] = raw[src + i] + paeth(a, b, c);
      }
    } else throw new Error('bad filter ' + ft);
  }
  const n = width * height;
  const rgba = new Uint8Array(n * 4);
  if (colourType === 6) rgba.set(samples);
  else if (colourType === 2) {
    const key = trns === null ? -1 : (trns[1] << 16) | (trns[3] << 8) | trns[5];
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 3, d += 4) {
      rgba[d] = samples[s]; rgba[d + 1] = samples[s + 1]; rgba[d + 2] = samples[s + 2];
      rgba[d + 3] = ((samples[s] << 16) | (samples[s + 1] << 8) | samples[s + 2]) === key ? 0 : 255;
    }
  } else if (colourType === 0) {
    const key = trns === null ? -1 : trns[1];
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const g = samples[i];
      rgba[d] = rgba[d + 1] = rgba[d + 2] = g;
      rgba[d + 3] = g === key ? 0 : 255;
    }
  } else if (colourType === 4) {
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 2, d += 4) {
      rgba[d] = rgba[d + 1] = rgba[d + 2] = samples[s];
      rgba[d + 3] = samples[s + 1];
    }
  } else {
    const entries = palette.length / 3;
    const lut = new Uint8Array(entries * 4);
    for (let e = 0; e < entries; e++) {
      lut[e * 4] = palette[e * 3]; lut[e * 4 + 1] = palette[e * 3 + 1]; lut[e * 4 + 2] = palette[e * 3 + 2];
      lut[e * 4 + 3] = trns !== null && e < trns.length ? trns[e] : 255;
    }
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const e = samples[i];
      rgba[d] = lut[e * 4]; rgba[d + 1] = lut[e * 4 + 1]; rgba[d + 2] = lut[e * 4 + 2]; rgba[d + 3] = lut[e * 4 + 3];
    }
  }
  return { width, height, rgba };
}

// --------------------------------------------------------------- filtering
export function filterRow(type, cur, prev, bpp, out) {
  const n = cur.length;
  if (type === 0) out.set(cur);
  else if (type === 1) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (i >= bpp ? cur[i - bpp] : 0);
  } else if (type === 2) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (prev === null ? 0 : prev[i]);
  } else if (type === 3) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (((i >= bpp ? cur[i - bpp] : 0) + (prev === null ? 0 : prev[i])) >> 1);
  } else {
    for (let i = 0; i < n; i++) {
      const a = i >= bpp ? cur[i - bpp] : 0;
      const b = prev === null ? 0 : prev[i];
      const c = prev !== null && i >= bpp ? prev[i - bpp] : 0;
      out[i] = cur[i] - paeth(a, b, c);
    }
  }
}
export function signedSum(row) {
  let s = 0;
  for (let i = 0; i < row.length; i++) {
    const v = row[i];
    s += v < 128 ? v : 256 - v;
  }
  return s;
}
function pairsOf(row, seen, stamp) {
  let n = 0;
  for (let i = 1; i < row.length; i++) {
    const pair = (row[i - 1] << 8) | row[i];
    if (seen[pair] !== stamp) { seen[pair] = stamp; n++; }
  }
  return n;
}

const BRUTE_CONTEXT = 32768;
const BRUTE_LEVEL = 4;

/** Filtered rows for `samples` by `choice`: fixed 0-4, 'minsum', 'pairs' or 'brute'. */
export function filtered(samples, width, height, bpp, choice) {
  const stride = width * bpp;
  const raw = new Uint8Array(height * (stride + 1));
  const trial = Array.from({ length: 5 }, () => new Uint8Array(stride + 1));
  const seen = new Uint32Array(65536);
  let stamp = 0;
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    if (typeof choice === 'number') {
      raw[at] = choice;
      filterRow(choice, cur, prev, bpp, raw.subarray(at + 1, at + 1 + stride));
      continue;
    }
    const before = raw.subarray(Math.max(0, at - BRUTE_CONTEXT), at);
    let type = 0;
    let best = Infinity;
    for (let t = 0; t < 5; t++) {
      filterRow(t, cur, prev, bpp, trial[t].subarray(1));
      trial[t][0] = t;
      let cost;
      if (choice === 'minsum') cost = signedSum(trial[t].subarray(1));
      else if (choice === 'pairs') cost = pairsOf(trial[t].subarray(1), seen, ++stamp);
      else cost = deflateSync(trial[t], before.length === 0 ? { level: BRUTE_LEVEL, memLevel: 9 } : { level: BRUTE_LEVEL, memLevel: 9, dictionary: before }).length;
      if (cost < best) { best = cost; type = t; }
    }
    raw.set(trial[type], at);
  }
  return raw;
}

// --------------------------------------------------------------- analysis
export function analyse(rgba) {
  const n = rgba.length >>> 2;
  let opaque = true;
  let grey = true;
  const counts = new Map();
  let many = false;
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    if (rgba[d + 3] !== 255) opaque = false;
    if (rgba[d] !== rgba[d + 1] || rgba[d] !== rgba[d + 2]) grey = false;
    if (!many) {
      const key = (rgba[d] << 24) | (rgba[d + 1] << 16) | (rgba[d + 2] << 8) | rgba[d + 3];
      const k = counts.get(key);
      if (k === undefined) {
        if (counts.size === 256) many = true;
        else counts.set(key, 1);
      } else counts.set(key, k + 1);
    }
  }
  let colours = null;
  if (!many) {
    colours = [...counts.entries()].map(([key, count]) => ({
      r: (key >>> 24) & 0xff, g: (key >>> 16) & 0xff, b: (key >>> 8) & 0xff, a: key & 0xff, word: key, count,
    }));
  }
  return { opaque, grey, colours };
}

/** Single fully-transparent value usable as a tRNS key (or null). */
export function transparentKey(rgba, grey) {
  let key = -1;
  for (let d = 0; d < rgba.length; d += 4) {
    const a = rgba[d + 3];
    if (a === 255) continue;
    if (a !== 0) return null;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (key === -1) key = v;
    else if (key !== v) return null;
  }
  if (key === -1) return null;
  for (let d = 0; d < rgba.length; d += 4) {
    if (rgba[d + 3] !== 255) continue;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (v === key) return null;
  }
  return key;
}

export function samplesOf(rgba, ct) {
  const n = rgba.length >>> 2;
  if (ct === 6) return rgba;
  const ch = ct === 0 ? 1 : ct === 4 ? 2 : 3;
  const out = new Uint8Array(n * ch);
  for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += ch) {
    if (ct === 0) out[s] = rgba[d];
    else if (ct === 4) { out[s] = rgba[d]; out[s + 1] = rgba[d + 3]; }
    else { out[s] = rgba[d]; out[s + 1] = rgba[d + 1]; out[s + 2] = rgba[d + 2]; }
  }
  return out;
}

function paletteForm(rgba, colours, order) {
  const lum = (c) => 299 * c.r + 587 * c.g + 114 * c.b;
  let entries;
  if (order === 'first') {
    // Order by first appearance in raster scan (spatially adjacent colours
    // tend to appear adjacently, which smooths the index stream).
    const firstSeen = new Map();
    for (let i = 0, d = 0; i < rgba.length / 4; i++, d += 4) {
      const key = (rgba[d] << 24) | (rgba[d + 1] << 16) | (rgba[d + 2] << 8) | rgba[d + 3];
      if (!firstSeen.has(key)) firstSeen.set(key, i);
    }
    entries = [...colours].sort((x, y) => {
      const ta = x.a === 255 ? 1 : 0;
      const tb = y.a === 255 ? 1 : 0;
      if (ta !== tb) return ta - tb;
      return firstSeen.get(x.word) - firstSeen.get(y.word);
    });
  } else if (order === 'greedy') {
    // Greedy nearest-colour path: start from the most frequent colour, then
    // repeatedly take the unused colour closest in RGB (alpha group first).
    // Adjacent indices then hold similar colours, so filter-0 index deltas
    // stay small and match well.
    const dist2 = (a, b) => {
      const dr = a.r - b.r, dg = a.g - b.g, db = a.b - b.b;
      return dr * dr + dg * dg + db * db;
    };
    const pool = [...colours].sort((x, y) => {
      const ta = x.a === 255 ? 1 : 0;
      const tb = y.a === 255 ? 1 : 0;
      if (ta !== tb) return ta - tb;
      if (ta === 0 && x.a !== y.a) return x.a - y.a;
      return y.count - x.count || x.word - y.word;
    });
    entries = [];
    const used = new Set();
    let cur = pool[0];
    entries.push(cur); used.add(cur.word);
    while (entries.length < pool.length) {
      let bestC = null, bestD = Infinity;
      for (const c of pool) {
        if (used.has(c.word)) continue;
        const d = dist2(cur, c);
        if (d < bestD) { bestD = d; bestC = c; }
      }
      entries.push(bestC); used.add(bestC.word); cur = bestC;
    }
  } else {
    entries = [...colours].sort((x, y) => {
      const ta = x.a === 255 ? 1 : 0;
      const tb = y.a === 255 ? 1 : 0;
      if (ta !== tb) return ta - tb;
      if (ta === 0 && x.a !== y.a) return x.a - y.a;
      if (order === 'luminance') return lum(x) - lum(y) || x.word - y.word;
      return y.count - x.count || x.word - y.word;
    });
  }
  const index = new Map(entries.map((c, i) => [c.word, i]));
  const plte = new Uint8Array(entries.length * 3);
  let transparent = 0;
  entries.forEach((c, i) => {
    plte[i * 3] = c.r; plte[i * 3 + 1] = c.g; plte[i * 3 + 2] = c.b;
    if (c.a !== 255) transparent = i + 1;
  });
  const trns = transparent === 0 ? null : Uint8Array.from(entries.slice(0, transparent), (c) => c.a);
  const n = rgba.length >>> 2;
  const indices = new Uint8Array(n);
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    indices[i] = index.get((rgba[d] << 24) | (rgba[d + 1] << 16) | (rgba[d + 2] << 8) | rgba[d + 3]);
  }
  return { plte, trns, indices };
}

export function formsOf(rgba) {
  const { opaque, grey, colours } = analyse(rgba);
  const forms = [];
  if (colours !== null) {
    for (const [order, filters] of [
      ['count', [0]],
      ['luminance', [0, 'minsum']],
    ]) {
      const p = paletteForm(rgba, colours, order);
      forms.push({ colourType: 3, bpp: 1, samples: p.indices, plte: p.plte, trns: p.trns, filters, label: 'pal-' + order });
    }
    if (!grey) return forms;
  }
  const key = opaque ? null : transparentKey(rgba, grey);
  let ct;
  let trns = null;
  if (grey) {
    ct = opaque || key !== null ? 0 : 4;
    if (key !== null) trns = Uint8Array.of(0, key);
  } else {
    ct = opaque || key !== null ? 2 : 6;
    if (key !== null) trns = Uint8Array.of(0, key >>> 16, 0, (key >>> 8) & 0xff, 0, key & 0xff);
  }
  const bpp = { 0: 1, 2: 3, 4: 2, 6: 4 }[ct];
  forms.push({ colourType: ct, bpp, samples: samplesOf(rgba, ct), plte: null, trns, filters: [0, 'pairs', 'brute'], label: 'ct' + ct + (key !== null ? '+trns' : '') });
  return forms;
}

const chunkBytes = (form) => (form.plte === null ? 0 : 12 + form.plte.length) + (form.trns === null ? 0 : 12 + form.trns.length);
const SCREEN = Object.freeze({ level: 6, memLevel: 8, strategy: constants.Z_DEFAULT_STRATEGY });

function pngOfForm(width, height, form, idat) {
  const chunks = [['IHDR', ihdrOf(width, height, form.colourType)]];
  if (form.plte !== null) chunks.push(['PLTE', form.plte]);
  if (form.trns !== null) chunks.push(['tRNS', form.trns]);
  chunks.push(['IDAT', idat]);
  chunks.push(['IEND', new Uint8Array(0)]);
  return pngOf(chunks);
}

/**
 * Best exact PNG for one image (v1: screen at zlib-6, re-encode the best few
 * at level 9 with default + filtered strategy, keep the smallest total).
 * Returns { png, bytes, form, choice, strategy, level }.
 */
export function encodeImage(rgba, width, height, deflate) {
  const def = deflate ?? ((raw, opts) => deflateSync(raw, opts));
  const cands = [];
  for (const form of formsOf(rgba)) {
    const chunks = chunkBytes(form);
    for (const choice of form.filters) {
      const data = filtered(form.samples, width, height, form.bpp, choice);
      const zlib = def(data, SCREEN);
      cands.push({ form, choice, data, bytes: zlib.length + chunks, zlib });
    }
  }
  cands.sort((a, b) => a.bytes - b.bytes);
  const TOP = 2;
  let best = null;
  for (let ci = 0; ci < Math.min(TOP, cands.length); ci++) {
    const c = cands[ci];
    const optsList = ci === 0
      ? [
          { level: 9, memLevel: 9, strategy: constants.Z_DEFAULT_STRATEGY },
          { level: 9, memLevel: 9, strategy: constants.Z_FILTERED },
        ]
      : [{ level: 9, memLevel: 9, strategy: constants.Z_DEFAULT_STRATEGY }];
    for (const opts of optsList) {
      const zlib = def(c.data, opts);
      const total = zlib.length + chunkBytes(c.form);
      if (best === null || total < best.bytes) {
        best = { form: c.form, choice: c.choice, strategy: opts.strategy, level: 9, bytes: total, zlib };
      }
    }
  }
  // Also keep the screened winner as-is if level-9 did not beat it.
  if (cands[0].bytes < best.bytes) {
    best = { form: cands[0].form, choice: cands[0].choice, strategy: SCREEN.strategy, level: 6, bytes: cands[0].bytes, zlib: cands[0].zlib };
  }
  // Optimal-parse deflate (deflateZ v5: row-aware finder, tie-walk, near
  // candidate, no submatch cache) on the screened winner: keep it only when
  // it beats every zlib-9 variant for that stream.
  // Config v5 (grade-local 749.0): chain 1024, mid/hi 128/32, rows 32,
  // 2 passes, 256K blocks, cache off — deflate ~41 s, wall ~53 s.
  try {
    const fast = deflateZ(cands[0].data, { blockSize: 262144, passes: 2, chain: 1024, midBudget: 128, hiBudget: 32, rows: 32, stride: cands[0].form.bpp * width + 1, trust: 258, cache: false });
    const total = fast.length + chunkBytes(cands[0].form);
    if (total < best.bytes) {
      best = { form: cands[0].form, choice: cands[0].choice, strategy: 99, level: 9, bytes: total, zlib: fast };
    }
  } catch { /* fall through to the zlib-9 best */ }
  return { png: pngOfForm(width, height, best.form, best.zlib), ...best, chunks: chunkBytes(best.form) };
}

// ------------------------------------------------------------------- CLI
if (process.argv[1] && import.meta.url.endsWith(process.argv[1].split('/').pop())) {
  const I = process.env.MAKEFUN_INPUT_DIR ?? process.argv[2] ?? '/input';
  const O = process.env.MAKEFUN_OUTPUT_DIR ?? process.argv[3] ?? '/output';
  const t0 = Date.now();
  for (const id of readdirSync(I).sort()) {
    const image = decodePng(new Uint8Array(readFileSync(join(I, id, 'image.png'))));
    const r = encodeImage(image.rgba, image.width, image.height);
    mkdirSync(join(O, id), { recursive: true });
    writeFileSync(join(O, id, 'image.png'), r.png);
    console.log(`${id}: ${r.bytes} bytes (${r.form.label}, filter ${r.choice}, zlib L${r.level} strat ${r.strategy})`);
  }
  console.log(`total wall ${((Date.now() - t0) / 1000).toFixed(1)}s`);
}
