#!/usr/bin/env node
// Generated navigation only; mathematical correspondence lives in the paper index.
import fs from 'node:fs';
import path from 'node:path';
process.chdir(path.resolve(import.meta.dirname, '..'));
const manifest = JSON.parse(fs.readFileSync('docs/LEAN_MODULE_MANIFEST.json', 'utf8'));
const purposes = {
  'Model/Network': 'Network parameters, trainable spaces and the exact initialized GD recursion.',
  'Model/Initialization': 'The actual independent initialization law, its marginals, support and moments.',
  'Model/Target': 'The trigonometric target, normalized source measure and target-coordinate constructions.',
  'Model/Calculus': 'Model-specific differentiability, variation, loss and Taylor estimates.',
  'Model/Analysis': 'Normalized-source interval L² and smooth Sobolev-jet analysis.',
  'Model/Operators': 'MMNN tangent operators, empirical covariance and ridge/filter adapters.',
  'Model/MathematicalAdapters': 'Mathematical helpers still coupled to the MMNN import graph; not isolated reusable scaffolds.',
  'Dynamics/Descent': 'Deterministic step, movement, curvature and fixed-filter descent estimates.',
  'Dynamics/StoppedPath': 'Stopped paths, tube/prefix tracking and capture-horizon estimates.',
  'Dynamics/Schedules': 'Deterministic learning-rate/rank schedules and exponent-budget arithmetic.',
  'Dynamics/Interfaces': 'Older conditional theorem interfaces retained as dependencies, not the unconditional main endpoint.',
  'Initialization/Conditioning/Amplitudes': 'Amplitude-coordinate environments, product decomposition and conditional moment controls.',
  'Initialization/Conditioning/OuterWeights': 'Outer-weight environments, projected energies, responses and conditional comparisons.',
  'Initialization/Fields/Score': 'Actual/environment-dependent point and chord score fields and finite-net estimates.',
  'Initialization/Fields/Uniform': 'Uniform sine, fixed-feature and hidden-quadratic field bounds.',
  'Initialization/Fields/FrozenTaylor': 'Frozen hidden Taylor fields: coefficients, covariance, sections, and their tail adapters.',
  'Initialization/Fields/FrozenResidual': 'Frozen residual/cosine fields and associated weighted Gram estimates.',
  'Initialization/Fields/Residual': 'Source-residual L² fields, finite tests and conditional norm bounds.',
  'Initialization/Fields/ChordJets': 'Frozen chord-chart jets, derivatives, integrated energies and uniform controls.',
  'Initialization/Fields/AdaptedGrids': 'Kernel-adapted chord grids: mesh, Gram, energy, covariance and scheduled small-ball estimates.',
  'Initialization/Compression/Taylor': 'Finite direct/source/hidden Taylor approximations and explicit remainder controls.',
  'Initialization/Compression/ComplexAnalytic': 'Complex extensions, Cauchy envelopes, disk lattices and analytic tail calibration.',
  'Initialization/Compression/Legendre': 'Shifted Legendre tests, coefficients and normalized-source bases.',
  'Initialization/Compression/Spectral': 'Adaptive cutoff/compression, null/complement fields and effective-dimension bounds.',
  'Initialization/Covariance': 'Empirical outer-feature covariance, finite Gram matrices and five-direction margins.',
  'Initialization/Reference': 'Strict-reference construction, finite-subspace margins and complement controls.',
  'Initialization/EntryEvent': 'The common full-entry event, its tail estimates and rate calibration.',
  'Initialization/EntryKick/Output': 'First-kick output/residual/amplitude controls and correction estimates.',
  'Initialization/EntryKick/Fields': 'Post-kick score/chord fields and analytic-curve comparisons.',
  'Initialization/EntryKick/Covariance': 'Post-kick normalized covariance, parametrix and ridge transfers.',
  'Initialization/EntryKick/PopulationGaussian': 'Post-kick population Gaussian covariance and local hard-cutoff/defect constructions.',
  'Initialization/EntryKick/Reference': 'Post-kick strict-reference and safe-core installation and lower-bound adapters.',
  'Initialization/EntryKick/Schedules': 'Scheduled post-kick probability and Gaussian calibration bounds.',
  'Initialization/SourceOutput': 'Actual source-output L² representatives, bases, normalizations and moments.',
  'Initialization/Trajectory': 'Probabilistic renewal, selected stopped-path controls and shared trajectory events.',
  'Initialization/Schedules': 'Logarithmic-rank and explicit tail-degree schedule choices.',
  'Initialization/ProbabilityBounds': 'Elementary initialization tails, quadratic Gaussian estimates and probability-budget adapters.',
  'Scaffold/Probability/Concentration': 'Generic Hilbert Bernstein/cosh bounds, bounded empirical Hoeffding tails and finite unions.',
  'Scaffold/Probability/Conditioning': 'Generic conditional maps/kernels, tail integration and real-probability inequalities.',
  'Scaffold/Probability/Gaussian': 'Generic scalar Gaussian moments/Laplace identities and Hilbert sample/rank estimates.',
  'Scaffold/Probability/SmallBall': 'Generic scalar, five-coordinate and finite-dimensional Hilbert Gaussian small-ball bounds.',
  'Scaffold/LinearAlgebra': 'Finite Gram/projector/determinant/eigenvalue and subspace-approximation estimates.',
  'Scaffold/OperatorTheory/Ridge': 'Generic finite-rank spectral/ridge/resolvent and Hilbert inverse-order estimates.',
  'Scaffold/Analysis/Analytic': 'Generic real-analytic sinc facts.',
  'Scaffold/Analysis/Asymptotics': 'Polynomial versus exponential decay estimates.',
  'Scaffold/Analysis/Inequalities': 'Finite Hilbert coordinate-power inequalities.',
  'Paper': 'Paper-facing exact-kick, regularity, renewal and finite-width first-hitting proofs.',
};
const folders = Object.keys(manifest.groups).sort();
for (const dir of folders) {
  const role = dir.slice('MMNNTrain/'.length);
  if (!purposes[role]) throw new Error(`Missing subject description: ${role}`);
  const rows = manifest.modules.filter(r => path.dirname(r.file) === dir && !r.merged);
  const prefix = path.relative(dir, '.').replaceAll('\\', '/');
  const text = `# ${role}\n\n${purposes[role]}\n\n` +
    `${rows.length} module owners. Declaration namespaces and names are preserved.\n` +
    'Folder membership is not a claim that an individual helper proves a whole paper lemma.\n\n' +
    `See [source layout](${prefix}/README.md) and\n` +
    `[written theorem correspondence](${prefix}/PAPER_THEOREM_INDEX.md).\n\n` +
    '## Modules\n\n' + rows.map(r => `- [${path.basename(r.file, '.lean')}](${path.basename(r.file)})`).join('\n') + '\n';
  fs.writeFileSync(`${dir}/README.md`, text);
}
console.log(`Generated ${folders.length} subject-folder indexes.`);
