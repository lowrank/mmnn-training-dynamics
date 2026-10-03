#!/usr/bin/env node
// Audit local source reachability; this never consults cached .olean files.
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const roots = ['MMNNTrain.Paper.FiniteWidthFirstHitting',
  'MMNNTrain.Scaffold.Probability.Concentration.HilbertBernstein',
  'MMNNTrain.Scaffold.Probability.Concentration.HilbertBernsteinProduct',
  'MMNNTrain.Scaffold.Analysis.Inequalities.FiniteHilbertRpow'];
function walk(dir) {
  return fs.readdirSync(dir, { withFileTypes: true }).flatMap(entry => {
    const p = path.join(dir, entry.name);
    return entry.isDirectory() ? walk(p) : entry.isFile() && p.endsWith('.lean') ? [p] : [];
  });
}
// Strip nested Lean block comments and line comments before reading imports.
function withoutComments(source) {
  let out = '', depth = 0;
  for (let i = 0; i < source.length;) {
    if (source.startsWith('/-', i)) { depth++; i += 2; }
    else if (depth && source.startsWith('-/', i)) { depth--; i += 2; }
    else if (!depth && source.startsWith('--', i)) {
      while (i < source.length && source[i] !== '\n') i++;
    } else { if (!depth || source[i] === '\n') out += source[i]; i++; }
  }
  if (depth) throw new Error('Unterminated Lean block comment');
  return out;
}
function imports(file) {
  return [...withoutComments(fs.readFileSync(file, 'utf8'))
    .matchAll(/^\s*(?:public\s+)?import\s+([^\n]+)/gm)]
    .flatMap(m => m[1].trim().split(/\s+/)).filter(m => m.startsWith('MMNNTrain.'));
}
const files = walk(path.join(root, 'MMNNTrain')).map(p => path.relative(root, p)).sort();
const modules = new Map(files.map(p => [p.slice(0, -5).replaceAll(path.sep, '.'), p]));
const keep = new Set(), missing = [];
function visit(module, from) {
  const file = modules.get(module);
  if (!file) { missing.push({ from, module }); return; }
  if (keep.has(file)) return;
  keep.add(file);
  for (const dependency of imports(path.join(root, file))) visit(dependency, file);
}
for (const module of roots) visit(module, 'retention root');
const excluded = files.filter(p => !keep.has(p));
const umbrellaMissing = imports(path.join(root, 'MMNNTrain.lean'))
  .filter(m => !modules.has(m));
const report = { roots, total: files.length, kept: keep.size, excluded,
  missing, umbrellaMissing, retained: [...keep].sort() };
if (process.argv.includes('--json')) console.log(JSON.stringify(report, null, 2));
else {
  console.log(`${files.length} project modules; ${keep.size} retained; ${excluded.length} unused.`);
  for (const item of missing) console.error(`Missing ${item.module}, imported by ${item.from}`);
  for (const module of umbrellaMissing) console.error(`Missing umbrella import: ${module}`);
}
if (missing.length || umbrellaMissing.length ||
    (process.argv.includes('--strict') && excluded.length)) process.exitCode = 1;
