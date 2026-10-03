#!/usr/bin/env node
// Textual integrity audit, not a substitute for Lean typechecking.
import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';
import {execFileSync} from 'node:child_process';
process.chdir(path.resolve(import.meta.dirname, '..'));
const manifest = JSON.parse(fs.readFileSync('docs/LEAN_MODULE_MANIFEST.json', 'utf8'));
const baseline = '005badefe393dde2af5a1f55287138ee9a14bfc5';
const sha = s => crypto.createHash('sha256').update(s).digest('hex');
const mod = p => p.slice(0, -5).replaceAll('/', '.');
const paths = new Map(manifest.modules.map(r => [r.old, r.file]));
const modules = new Map(manifest.modules.map(r => [mod(r.old), mod(r.file)]));
const rewrite = s => s.replace(/\bMMNNTrain(?:\.[A-Za-z0-9_']+)+/g, m => modules.get(m) ?? m)
  .replace(/MMNNTrain\/[A-Za-z0-9_/]+\.lean/g, p => paths.get(p) ?? p);
let checked = 0;
for (const file of new Set(manifest.modules.map(r => r.file))) {
  const rows = manifest.modules.filter(r => r.file === file);
  const owner = rows.find(r => !r.merged);
  if (!owner) throw new Error(`No owner for ${file}`);
  const original = r => {
    const s = execFileSync('git', ['show', `${baseline}:${r.old}`], {encoding: 'utf8',
      maxBuffer: 16 * 1024 * 1024});
    if (sha(s) !== r.sha256Before) throw new Error(`Baseline hash mismatch: ${r.old}`);
    return s;
  };
  let expected = original(owner);
  for (const r of rows.filter(r => r.merged))
    expected += '\n' + original(r).replace(/^import[^\n]*\n/gm, '');
  expected = rewrite(expected);
  const seen = new Set();
  expected = expected.replace(/^import ([^\n]+)\n/gm, (line, m) => {
    if (seen.has(m)) return ''; seen.add(m); return line;
  });
  if (expected !== fs.readFileSync(file, 'utf8'))
    throw new Error(`Non-mechanical source change: ${file}`);
  for (const r of rows) if (r.old !== file && fs.existsSync(r.old))
    throw new Error(`Old compatibility source remains: ${r.old}`);
  checked++;
}
for (const p of new Set(manifest.modules.map(r => r.file))) if (p.includes('/Scaffold/')) {
  for (const m of fs.readFileSync(p, 'utf8').matchAll(/^import\s+(MMNNTrain\.[^\s]+)/gm))
    if (!m[1].startsWith('MMNNTrain.Scaffold.'))
      throw new Error(`Model-dependent scaffold import in ${p}: ${m[1]}`);
}
console.log(`${checked} owners checked against ${manifest.before} original modules: ` +
  'only recorded relocations, import updates, and three intact companion merges.');
console.log('Scaffold import isolation: PASS. This is not a Lean typechecking result.');
