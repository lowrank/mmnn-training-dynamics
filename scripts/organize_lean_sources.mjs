#!/usr/bin/env node
// Mechanical source relocation. Default: inspect; --apply: move and rewrite references.
import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';

const root = path.resolve(import.meta.dirname, '..');
process.chdir(root);
const walk = dir => fs.readdirSync(dir, {withFileTypes: true}).flatMap(e => {
  const p = path.join(dir, e.name);
  return e.isDirectory() ? walk(p) : [p];
});
const files = walk('MMNNTrain').filter(p => p.endsWith('.lean')).sort();
if (!files.includes('MMNNTrain/Architecture.lean')) {
  throw new Error('Already organized: use docs/LEAN_MODULE_MANIFEST.json for the recorded mapping.');
}
const source = new Map(files.map(p => [p, fs.readFileSync(p, 'utf8')]));
const moduleName = p => p.slice(0, -5).replaceAll('/', '.');
const byModule = new Map(files.map(p => [moduleName(p), p]));
const strip = s => {
  let depth = 0, out = '';
  for (let i = 0; i < s.length;) {
    if (s.startsWith('/-', i)) { depth++; i += 2; }
    else if (depth && s.startsWith('-/', i)) { depth--; i += 2; }
    else if (!depth && s.startsWith('--', i)) {
      while (i < s.length && s[i] !== '\n') i++;
    } else { if (!depth || s[i] === '\n') out += s[i]; i++; }
  }
  return out;
};
const imports = s => [...strip(s).matchAll(/^\s*(?:public\s+)?import\s+([^\n]+)/gm)]
  .flatMap(m => m[1].trim().split(/\s+/));
const dependencies = new Map(files.map(p => [p, imports(source.get(p))
  .filter(m => m.startsWith('MMNNTrain.')).map(m => byModule.get(m))]));
const genericFolder = name => {
  if (/^(Gaussian.*SmallBall|FiniteIndependentAmplification|FiniteFiveBoxAntiConcentration)/.test(name))
    return 'Scaffold/Probability/SmallBall';
  if (/^(Gaussian|IndependentHilbert)/.test(name)) return 'Scaffold/Probability/Gaussian';
  if (/^(FiniteEmpiricalMean|Finite.*Gram.*Union)/.test(name))
    return 'Scaffold/Probability/Concentration';
  if (/^(MeasureReal|ConditionalKernel|ParametricConditionalMap|ConditionalPhaseProduct)/.test(name))
    return 'Scaffold/Probability/Conditioning';
  if (/^(PositiveRidge|RealHilbertRidge|Finite.*(Ridge|Resolvent|Spectral)|EmpiricalPopulationRidge)/.test(name))
    return 'Scaffold/OperatorTheory/Ridge';
  if (/^(Finite(Five|Two|Matrix|Rank)|TwoByTwoGram|OperatorGram|OperatorQuadratic|SubspaceQuadratic|UnitSubspace|FiniteNetQuadratic)/.test(name))
    return 'Scaffold/LinearAlgebra';
  if (/^(RealAnalytic|RealSinc|ComplexSine)/.test(name)) return 'Scaffold/Analysis/Analytic';
  if (/^(PolynomialExponentialNatDecay)/.test(name)) return 'Scaffold/Analysis/Asymptotics';
  if (name === 'CompactifiedChordFiniteGrid') return 'Scaffold/Analysis/FiniteNets';
  return null;
};
// Conservative reusability test: an entire local import closure must consist of
// mathematical candidates or existing scaffold modules, never model adapters.
const candidates = new Set(files.filter(p => p.includes('/Scaffold/') ||
  (!p.startsWith('MMNNTrain/Paper/') && genericFolder(path.basename(p, '.lean')))));
let generic = new Set(candidates);
for (;;) {
  const next = new Set([...generic].filter(p => dependencies.get(p).every(d => generic.has(d))));
  if (next.size === generic.size) break;
  generic = next;
}
function folder(p) {
  if (p.includes('/Scaffold/')) return path.dirname(p).slice('MMNNTrain/'.length);
  if (p.includes('/Paper/')) return 'Paper'; // stable canonical manuscript entry paths
  const name = path.basename(p, '.lean');
  if (generic.has(p)) return genericFolder(name);
  if (name === 'Initialization') return 'Model/Initialization';
  if (name.startsWith('Initialization')) {
    const n = name.slice('Initialization'.length);
    if (/^(PostKick|FirstKick|ActualPostKick)/.test(n)) {
      if (/^PostKickPopulationGaussian/.test(n)) return 'Initialization/EntryKick/PopulationGaussian';
      if (/Covariance|Parametrix|Ridge|Cutoff/.test(n)) return 'Initialization/EntryKick/Covariance';
      if (/Reference|SafeCore|SmallBall|Lower|Nondegeneracy/.test(n)) return 'Initialization/EntryKick/Reference';
      if (/Score|Derivative|AnalyticCurve|Chord/.test(n)) return 'Initialization/EntryKick/Fields';
      if (/Schedule|Headline|Budget|Exponent/.test(n)) return 'Initialization/EntryKick/Schedules';
      return 'Initialization/EntryKick/Output';
    }
    if (/^FullEntry|^(BasicEntry|EntryTaylor|AllHidden|AllOuter|AllOutput|TrainableTails|TangentBounds)/.test(n))
      return 'Initialization/EntryEvent';
    if (/ChordJet/.test(n)) return 'Initialization/Fields/ChordJets';
    if (/^KernelAdapted/.test(n)) return 'Initialization/Fields/AdaptedGrids';
    if (/^Residual/.test(n)) return 'Initialization/Fields/Residual';
    if (/^(LogarithmicRank|ExplicitTail)/.test(n)) return 'Initialization/Schedules';
    if (/^(TA1Spatial|HilbertComponent)/.test(n)) return 'Initialization/Trajectory';
    if (/^FrozenHiddenTaylor/.test(n)) return 'Initialization/Fields/FrozenTaylor';
    if (/^(FrozenResidual|FrozenWeighted|FrozenCosine|FrozenCentered|FrozenReference)/.test(n))
      return 'Initialization/Fields/FrozenResidual';
    if (/^(Complex|Cauchy|FactorialCauchy)/.test(n)) return 'Initialization/Compression/ComplexAnalytic';
    if (/Legendre/.test(n)) return 'Initialization/Compression/Legendre';
    if (/^(DirectTaylor|SourceDirectTaylor|SourceTaylor|FiniteTaylor|FiniteOrder|GeometricTaylor|TaylorSeries|HiddenTaylor|HiddenZeroTaylor|DeterministicAnalytic)/.test(n))
      return 'Initialization/Compression/Taylor';
    if (/^(Adaptive|ZeroCutoff|LowerCutoff|RelativeBand|RenewalCutoff|RidgeEffective|FiniteSource|ActualCompression|AmplitudeCompression|CompressedSource|ReadableEffective)/.test(n))
      return 'Initialization/Compression/Spectral';
    if (/^(OuterFeatureMatrix|OuterFeatureAnchor|OuterFeatureRow|CenteredCovariance|PopulationCovariance|OutputCovariance|TrigonometricFive|OuterBias|SourceGram|NearIdentity)/.test(n))
      return 'Initialization/Covariance';
    if (/^(OuterWeight|OuterRow|OuterResponse|ProjectedRow|RawSame)/.test(n))
      return 'Initialization/Conditioning/OuterWeights';
    if (/^(Amplitude|Standardized|NonAmplitude|PhysicalAmplitude|PhysicalOutput|AllUniform)/.test(n))
      return 'Initialization/Conditioning/Amplitudes';
    if (/^(SourceOutput|SourceInitial|SourceAmplitude|SourceHilbert|SourceCoordinate|SourceNormalization|SourceL2|UnitInterval|SourceHidden|Source$)/.test(n))
      return 'Initialization/SourceOutput';
    if (/^(ActualStrict|PositiveStrict|Strict|ReferenceCosine|FrozenHigh|FrozenCandidate|FixedSubspace|FixedBlock|TargetProjection|CompactifiedFive|CoordinateExclusion)/.test(n))
      return 'Initialization/Reference';
    if (/^(Stopped|Selected|PaperStopped|ActualRenewal|Renewal|TargetRidgeStopped|PostEntry|HorizonBudget)/.test(n))
      return 'Initialization/Trajectory';
    if (/^(Environment|ExactScore|ActualScore|ActualPoint|ActualHidden|PointScore|PointKernel|Compactified|GaussianChord|FrozenScore|FrozenPoint|FrozenScaled|InitialCurve|InitialHidden|InitialDeterministic)/.test(n))
      return 'Initialization/Fields/Score';
    if (/^(Uniform|HiddenQuadratic|HiddenWeight|HiddenRow|HiddenResponse|HiddenDerivative|HiddenCoordinate|OuterPhase|OuterFeature|ParametricOuter|ParametricTaylor|UnconditionalHidden|LimitSine|AffineSine|MeshResolved)/.test(n))
      return 'Initialization/Fields/Uniform';
    if (/^(Marginals|Independence|Moments|CrossMoments|Phase|RawSupport|UniformSupport|AllFrequency|CompactDensity|NormalizedCosine|RowVariance|DecodedJoint|Outer$)/.test(n))
      return 'Model/Initialization';
    return 'Initialization/ProbabilityBounds';
  }
  if (/^(Architecture|Trainable|Training|Run$|ConcreteRun|InitializedRun$|GradientInterface|InitialFeatureEnvironment)/.test(name))
    return 'Model/Network';
  if (/^(Schedule|Exponent|ManuscriptExponent|LogarithmicHiddenRank|HorizonComparison)/.test(name))
    return 'Dynamics/Schedules';
  if (/^(Target|Trigonometric|PhaseLaw|PhaseAveraging|NormalizedIntegral)/.test(name))
    return 'Model/Target';
  if (/^(BoundedInterval|CompactifiedChart|ParametricL2|ParametricNormalized|NormalizedInterval|SourceCell|SourceEqual|CompactDomination)/.test(name))
    return 'Model/Analysis';
  if (/^(L2Tangent|NormalizedL2Tangent|NormalizedTangent|NormalizedUniform|NormalizedOutput|Tangent|InnerKernel|InnerFeature|OuterFeature|OuterCovariance|OuterEmpirical|IntegralRow|Operator|PositiveRidge|RealHilbertRidge|FiniteSource|FiniteRank|FiniteSpectral|FiniteResolvent|EmpiricalPopulation|Subspace|UnitSubspace)/.test(name))
    return 'Model/Operators';
  if (name === 'UniformTangentKernelBounds') return 'Model/Operators';
  if (/^(Population|Network|Residual|Variation|FirstVariation|SecondVariation|LineNetwork|HiddenCurve|NegativeTime|OuterPhaseDirectional)/.test(name))
    return 'Model/Calculus';
  if (/^(Actual|FixedEntry|PositiveTangent|RelativeResidual)/.test(name)) return 'Dynamics/Descent';
  if (/^(Initialized.*(MainTheorem|TailMainTheorem)|MainTheorem)/.test(name)) return 'Dynamics/Interfaces';
  if (/^(Initialized|Stopped|ScheduledFixed|Trajectory|PostEntry)/.test(name)) return 'Dynamics/StoppedPath';
  if (/^(Candidate|Descent|EntryMovement|FirstStep|ManuscriptScalar|SimultaneousStep)/.test(name))
    return 'Dynamics/Descent';
  // Mathematical helpers coupled through imports to model definitions are
  // intentionally NOT advertised as independently reusable scaffolds.
  if (genericFolder(name)) return 'Model/MathematicalAdapters';
  throw new Error(`Unclassified source: ${p}`);
}
const merges = new Map([
  ['MMNNTrain/FiniteEmpiricalMeanHoeffdingTwoSided.lean', 'MMNNTrain/FiniteEmpiricalMeanHoeffding.lean'],
  ['MMNNTrain/GaussianFiveSmallBallShift.lean', 'MMNNTrain/GaussianFiveCovarianceSmallBall.lean'],
  ['MMNNTrain/GaussianHilbertCovarianceFiveSmallBallShift.lean', 'MMNNTrain/GaussianHilbertCovarianceFiveSmallBall.lean'],
]);
const target = p => { const owner = merges.get(p) ?? p;
  return `MMNNTrain/${folder(owner)}/${path.basename(owner)}`; };
const mapping = new Map(files.map(p => [p, target(p)]));
const moduleMap = new Map(files.map(p => [moduleName(p), moduleName(mapping.get(p))]));
const rewrite = s => s.replace(/\bMMNNTrain(?:\.[A-Za-z0-9_']+)+/g, m => moduleMap.get(m) ?? m)
  .replace(/MMNNTrain\/[A-Za-z0-9_/]+\.lean/g, p => mapping.get(p) ?? p);
const manifest = files.map(p => ({old: p, file: mapping.get(p),
  role: folder(merges.get(p) ?? p), merged: merges.has(p),
  sha256Before: crypto.createHash('sha256').update(source.get(p)).digest('hex'),
  declarations: [...strip(source.get(p)).matchAll(/^\s*(?:(?:private|protected|noncomputable|unsafe|partial)\s+)*(?:theorem|lemma|def|abbrev|structure|class|inductive)\s+([A-Za-z0-9_'.]+)/gm)].map(m => m[1])}));
const groups = {};
for (const p of new Set(mapping.values())) {
  const dir = path.dirname(p); groups[dir] = (groups[dir] ?? 0) + 1;
}
console.log(JSON.stringify({before: files.length, after: new Set(mapping.values()).size,
  moved: files.filter(p => mapping.get(p) !== p).length, groups}, null, 2));
if (!process.argv.includes('--apply')) process.exit(0);
// Read every affected document BEFORE moving anything. Historical archive lists
// are left untouched; live navigation and imports follow the new owner paths.
const references = ['MMNNTrain.lean', 'scripts/audit_lean_sources.mjs',
  ...walk('MMNNTrain').filter(p => p.endsWith('.md')),
  ...fs.readdirSync('.').filter(p => p.endsWith('.md') && p !== 'CLEANUP_SOURCE_INVENTORY.md')];
const docs = new Map(references.map(p => [p, fs.readFileSync(p, 'utf8')]));
const outputs = new Map();
for (const p of files.filter(p => !merges.has(p))) {
  let text = source.get(p);
  for (const [companion, owner] of merges) if (owner === p) {
    // Companion imports are already supplied by the owner (or its imports).
    // Whole closed namespace/section blocks and declaration docs stay verbatim.
    text += '\n' + source.get(companion).replace(/^import[^\n]*\n/gm, '');
  }
  text = rewrite(text);
  // Multiple old imports can now designate one merged owner.
  const seen = new Set();
  text = text.replace(/^import ([^\n]+)\n/gm, (line, m) => {
    if (seen.has(m)) return ''; seen.add(m); return line;
  });
  outputs.set(mapping.get(p), text);
}
for (const [p, text] of outputs) {
  if (fs.existsSync(p) && !source.has(p)) throw new Error(`Destination exists: ${p}`);
  fs.mkdirSync(path.dirname(p), {recursive: true}); fs.writeFileSync(p, text);
}
for (const p of files) if (!outputs.has(p)) fs.unlinkSync(p);
for (const [p, text] of docs) fs.writeFileSync(p, rewrite(text));
fs.mkdirSync('docs', {recursive: true});
fs.writeFileSync('docs/LEAN_MODULE_MANIFEST.json', JSON.stringify({
  schema: 1, description: 'Purpose-based source ownership; declaration names preserved.',
  before: files.length, after: outputs.size, groups, modules: manifest}, null, 2) + '\n');
console.log('Relocation and companion merges applied; Lean recompilation is still required.');
