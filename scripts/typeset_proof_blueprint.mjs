#!/usr/bin/env node
// Convert the audited Markdown blueprint without dropping its full Lean headers.
// Requires Pandoc and LuaLaTeX; compile the resulting .tex with latexmk -lualatex.
import {readFileSync, writeFileSync} from 'node:fs';
import {spawnSync} from 'node:child_process';
import {fileURLToPath} from 'node:url';
import path from 'node:path';

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const markdown = readFileSync(path.join(root, 'blueprint/PROOF_BLUEPRINT.md'), 'utf8');
const decode = s => s.replaceAll('&#10;', '\n').replaceAll('&lt;', '<')
  .replaceAll('&gt;', '>').replaceAll('&#124;', '|').replaceAll('&quot;', '"')
  .replaceAll('&amp;', '&');
function latex(s) {
  const result = spawnSync('pandoc', ['-f', 'markdown+raw_tex', '-t', 'latex', '--wrap=none', '--no-highlight'],
    {input: s, encoding: 'utf8', maxBuffer: 8 * 1024 * 1024});
  if (result.status !== 0) throw new Error(result.stderr);
  return result.stdout.trim().replace(/\\texttt\{([A-Za-z0-9.]+)\}/g, '\\nolinkurl{$1}');
}

let count = 0;
const lines = markdown.split('\n');
const converted = [];
for (let i = 0; i < lines.length; i++) {
  if (lines[i] !== '| Mathematical proof / role | Lean owner and complete theorem statement |') {
    converted.push(lines[i]);
    continue;
  }
  i += 2;
  const rows = [];
  for (; i < lines.length && lines[i].startsWith('| '); i++) {
    const cells = lines[i].slice(2, -2).split(' | ');
    if (cells.length !== 2) throw new Error('Malformed proof row');
    const match = cells[1].match(/^\[([^\]]+)\]\(([^)]+)\)<br><code>([^<]+)<\/code><pre><code class="language-lean">([\s\S]*)<\/code><\/pre>$/);
    if (!match) throw new Error('Malformed Lean statement cell');
    const [, file, location, name, encoded] = match;
    const statement = decode(encoded);
    if (!statement.startsWith('theorem ')) throw new Error('Missing full header');
    rows.push(String.raw`\begin{paracol}{2}
\small\raggedright
${latex(cells[0]).replace(/([≤≥−⟩²])/g, '$1\\allowbreak{}')}
\switchcolumn
{\scriptsize\color{blue!45!black}\nolinkurl{${file}}\enspace(line ${location.split('#L')[1]})}\par
\vspace{3pt}
\begin{Verbatim}[fontsize=\scriptsize,breaklines=true,breakanywhere=true]
${name}
\end{Verbatim}
\vspace{2pt}
\begin{Verbatim}[fontsize=\scriptsize,breaklines=true,breakanywhere=true]
${statement}
\end{Verbatim}
\end{paracol}
\par\vspace{6pt}\noindent\textcolor{black!20}{\rule{\linewidth}{0.4pt}}\par\vspace{8pt}`);
    count++;
  }
  i--;
  converted.push('```{=latex}\n' + rows.join('\n') + '\n```');
}
if (count !== 47) throw new Error(`Expected 47 complete statements, got ${count}`);
// The Markdown title becomes the PDF title page, not a duplicate numbered section.
converted.shift();
const body = latex(converted.join('\n'));
const preamble = String.raw`\documentclass[10pt,a4paper]{article}
\usepackage[margin=17mm]{geometry}
\usepackage{fontspec}
\directlua{luaotfload.add_fallback("blueprintmath", {"Noto Sans Math:mode=harf;"})}
\setmainfont{DejaVu Serif}[RawFeature={fallback=blueprintmath}]
\setsansfont{DejaVu Sans}[RawFeature={fallback=blueprintmath}]
\setmonofont{DejaVu Sans Mono}[Scale=0.88,RawFeature={fallback=blueprintmath}]
\usepackage{amsmath,amssymb}
\usepackage{unicode-math}
\setmathfont{Latin Modern Math}
\usepackage{xcolor,booktabs,longtable,array,calc}
\usepackage{paracol}
\columnratio{0.36}
\setlength{\columnsep}{7mm}
\usepackage{fvextra}
\RecustomVerbatimEnvironment{verbatim}{Verbatim}{breaklines=true,breakanywhere=true,fontsize=\small}
\usepackage{xurl}
\usepackage[colorlinks=true,linkcolor=blue!45!black,urlcolor=blue!45!black]{hyperref}
\usepackage{bookmark}
\usepackage{fancyhdr}
\pagestyle{fancy}
\fancyhf{}
\fancyhead[L]{\sffamily\small MMNN: proof blueprint}
\fancyhead[R]{\sffamily\small Lean 4.34.0-rc2}
\fancyfoot[C]{\thepage}
\setlength{\headheight}{14pt}
\setlength{\parindent}{0pt}
\setlength{\parskip}{5pt}
\setcounter{secnumdepth}{0}
\setlength{\emergencystretch}{4em}
\providecommand{\tightlist}{\setlength{\itemsep}{0pt}\setlength{\parskip}{0pt}}
\providecommand{\passthrough}[1]{#1}
\hypersetup{pdftitle={MMNN project blueprint and two-column proof outline},pdfauthor={MMNN formalization project}}
\title{\sffamily MMNN project blueprint\\[6pt]\large Two-column mathematical proof and Lean correspondence}
\author{Source snapshot: \texttt{5bde383}}
\date{Lean 4.34.0-rc2 / Mathlib v4.34.0-rc2}
\begin{document}
\maketitle
\tableofcontents
\clearpage
`;
const output = preamble + body + '\n\\end{document}\n';
writeFileSync(path.join(root, 'blueprint/PROOF_BLUEPRINT.tex'), output);
console.log(`Typeset blueprint source: ${count} complete Lean statements.`);
