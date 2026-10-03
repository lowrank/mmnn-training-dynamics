#!/usr/bin/env node
// Sequential file gates only: no Lake project build or parallel compiler workers.
import fs from 'node:fs';
import path from 'node:path';
import {spawnSync} from 'node:child_process';
import crypto from 'node:crypto';

process.chdir(path.resolve(import.meta.dirname, '..'));
const manifest = JSON.parse(fs.readFileSync('docs/LEAN_MODULE_MANIFEST.json', 'utf8'));
const files = [...new Set(manifest.modules.map(r => r.file))];
const names = new Map(files.map(p => [p.slice(0, -5).replaceAll('/', '.'), p]));
const order = [], state = new Map();
const imports = p => [...fs.readFileSync(p, 'utf8')
  .matchAll(/^\s*(?:public\s+)?import\s+([^\n]+)/gm)]
  .flatMap(m => m[1].trim().split(/\s+/)).filter(m => m.startsWith('MMNNTrain.'));
function visit(p) {
  if (state.get(p) === 2) return;
  if (state.get(p) === 1) throw new Error(`Import cycle at ${p}`);
  state.set(p, 1);
  for (const m of imports(p)) {
    if (!names.has(m)) throw new Error(`Missing source import ${m} in ${p}`);
    visit(names.get(m));
  }
  state.set(p, 2); order.push(p);
}
// The three merged owners and their scaffold prerequisites are checked first.
for (const p of [...new Set(manifest.modules.filter(r => r.merged).map(r => r.file))]) visit(p);
for (const p of files.filter(p => p.includes('/Scaffold/'))) visit(p);
for (const p of files) visit(p);
order.push('MMNNTrain.lean');
const fingerprint = p => crypto.createHash('sha256').update(fs.readFileSync(p)).digest('hex');
const reportPath = 'docs/LEAN_REORGANIZATION_VERIFICATION.json';
let report = fs.existsSync(reportPath) ? JSON.parse(fs.readFileSync(reportPath)) :
  {toolchain: fs.readFileSync('lean-toolchain', 'utf8').trim(), workers: 1, cpu: 0,
    total: order.length, passed: {}, failed: null};
const save = () => fs.writeFileSync(reportPath, JSON.stringify(report, null, 2) + '\n');
save();
console.log(`Sequential verification: ${order.length} file gates, CPU 0, Lean -j 1.`);
const limitArg = process.argv.find(x => x.startsWith('--limit='));
const limit = limitArg ? Number(limitArg.slice(8)) : Infinity;
let checked = 0;
for (const p of order) {
  const sha256 = fingerprint(p);
  const out = `.lake/build/lib/lean/${p.slice(0, -5)}.olean`;
  if (report.passed[p]?.sha256 === sha256 && fs.existsSync(out)) continue;
  if (checked >= limit) break;
  fs.mkdirSync(path.dirname(out), {recursive: true});
  console.log(`CHECK ${Object.keys(report.passed).length + 1}/${order.length} ${p}`);
  const started = Date.now();
  const r = spawnSync('taskset', ['-c', '0', 'lake', 'env', 'lean', '-j', '1', p,
    '-o', out], {stdio: 'inherit'});
  if (r.error || r.status !== 0) {
    report.failed = {file: p, code: r.status, error: r.error?.message ?? null};
    save(); console.log(`FAIL ${p}`); process.exit(1);
  }
  report.passed[p] = {sha256, seconds: (Date.now() - started) / 1000};
  report.failed = null; save(); checked++;
  console.log(`PASS ${Object.keys(report.passed).length}/${order.length} ${p}`);
}
console.log(`Verified ${Object.keys(report.passed).length}/${order.length} owners; ` +
  'resume with the same command to check the remainder.');
