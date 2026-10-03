#!/usr/bin/env node
// Mechanically quote complete source contracts in the paper, never proof bodies.
import fs from 'node:fs';
import path from 'node:path';
import {fileURLToPath} from 'node:url';
const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const paper = path.join(root, 'paper/FULL_PROOF.md');
const original = fs.readFileSync(paper, 'utf8');
const fence = String.fromCharCode(96).repeat(3);

function declaration(file, name) {
  const source = fs.readFileSync(file, 'utf8');
  const match = [...source.matchAll(/^(?:theorem|lemma)\s+([^\s({]+)/gm)]
    .find(m => m[1] === name || m[1].split('.').pop() === name);
  if (!match) throw new Error('Missing source declaration: ' + name);
  let depth = 0, comment = 0, quoted = false, pendingLet = 0;
  for (let i = match.index; i < source.length; i++) {
    if (!quoted && source.startsWith('/-', i)) { comment++; i++; continue; }
    if (comment && source.startsWith('-/', i)) { comment--; i++; continue; }
    if (comment) continue;
    if (!quoted && source.startsWith('--', i)) {
      const end = source.indexOf('\n', i);
      i = end === -1 ? source.length : end;
      continue;
    }
    if (source[i] === '"' && source[i - 1] !== '\\') quoted = !quoted;
    if (quoted) continue;
    if ('({['.includes(source[i])) depth++;
    if (')}]'.includes(source[i])) depth--;
    if (depth === 0 && !/[\w']/.test(source[i - 1] ?? '') &&
        /^letI?\b/.test(source.slice(i))) pendingLet++;
    if (depth === 0 && source.startsWith(':=', i) && pendingLet > 0) {
      pendingLet--; i++; continue;
    }
    if (depth === 0 && source.startsWith(':=', i)) return {
      statement: source.slice(match.index, i).trimEnd(),
      line: source.slice(0, match.index).split('\n').length,
    };
  }
  throw new Error('No proof delimiter: ' + name);
}

let count = 0;
const pieces = original.split(/^### /m);
for (let i = 1; i < pieces.length; i++) {
  let section = pieces[i].replace(
    /<!-- BEGIN SOURCE STATEMENTS -->[\s\S]*?<!-- END SOURCE STATEMENTS -->\n\n/g, '');
  const seen = new Set(), blocks = [];
  for (const m of section.matchAll(/\[([^\]]+)\]\((\.\.\/MMNNTrain\/[^)#]+\.lean)(?:#L\d+)?\)/g)) {
    const [, name, file] = m;
    if (name.endsWith('.lean') || seen.has(name)) continue;
    seen.add(name);
    const d = declaration(path.resolve(root, 'paper', file), name);
    blocks.push('Source: [' + name + '](' + file + '#L' + d.line + ').\n\n' +
      fence + 'lean\n' + d.statement + '\n' + fence);
    count++;
  }
  if (!blocks.length) throw new Error('No statement for ' + section.split('\n')[0]);
  if (!section.includes('**Mathematical statement.**')) {
    section = section.replace(/(Lean: [\s\S]*?\n\n)/,
      '$1**Mathematical statement.**\n\n');
  }
  const quoted = '<!-- BEGIN SOURCE STATEMENTS -->\n' +
    '**Complete supporting Lean statement' + (blocks.length > 1 ? 's' : '') +
    ' (proof bodies omitted).**\n\n' + blocks.join('\n\n') +
    '\n<!-- END SOURCE STATEMENTS -->\n\n';
  if (!section.includes('**Proof.**')) throw new Error('Missing mathematical proof');
  pieces[i] = section.replace('**Proof.**', quoted + '**Proof.**');
}
const output = pieces.join('### ');
if (process.argv.includes('--check')) {
  if (output !== original) throw new Error('Source statements are missing or stale');
} else {
  // This is a bulk mechanical insertion of verbatim source headers.
  fs.writeFileSync(paper, output);
}
console.log('Checked ' + (pieces.length - 1) + ' mathematical statements and ' +
  count + ' complete source contracts.');
