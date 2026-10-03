#!/usr/bin/env node
// Source-audited documentation: quote complete declaration headers, never proof bodies.
import fs from 'node:fs';
import path from 'node:path';
process.chdir(path.resolve(import.meta.dirname, '..'));

const P = 'MMNNTrain/Paper/';
const physical = 'MMNNTrain/Initialization/EntryKick/Output/InitializationPostKickExactKickPhysicalShell.lean';
const spatial = 'MMNNTrain/Dynamics/Schedules/ScheduledFixedFilterSpatialCapture.lean';
const selected = 'MMNNTrain/Initialization/Trajectory/InitializationSelectedTA1ScheduledCapture.lean';
const headline = P + 'FiniteWidthFirstHitting.lean';
const rows = [];
function step(section, title, argument, file, name) {
  rows.push({section, title, argument, file, name});
}

step('1. Model, gradient and random experiment', 'The vector field is the population gradient',
  'Differentiate the population loss along every trainable direction. The residual–tangent integral equals the Euclidean/Frobenius gradient pairing. Consequently the recursively used vector field is the actual loss gradient, not an assumed gradient oracle.',
  'MMNNTrain/Model/Calculus/PopulationGradientTheorem.lean', 'isPopulationGradientAt_populationGradient');
step('1. Model, gradient and random experiment', 'Use the exact simultaneous recursion',
  'Define the trajectory by natural recursion and check its update identity. Fixed parameters are unchanged; every trainable block is updated at the same time using the same population gradient and scheduled rate. This is a pointwise identity, before probability is introduced.',
  'MMNNTrain/Model/Network/InitializedRun.lean', 'populationGradientTrajectory_exact_update');
step('1. Model, gradient and random experiment', 'Sample the specified independent laws',
  'The sample space is a finite coordinate-function space with a product of the prescribed continuous uniform and centered Gaussian marginals. Coordinate projection has exactly the assigned law. Decoding gives the fixed/trainable blocks used by the same recursive run.',
  'MMNNTrain/Model/Initialization/Initialization.lean', 'initializationCoordinate_hasLaw');
step('1. Model, gradient and random experiment', 'Identify the literal first hidden update',
  'At source iterate one, the hidden-coordinate update is the initial hidden curve minus the inner-kernel integral of the initialized residual paired with the outer response. This identity transfers score estimates to the real first kick rather than a surrogate update.',
  'MMNNTrain/Model/Network/InitializedRun.lean', 'initializedPopulationGradientRun_hiddenCoordinate_one_eq_integral_innerKernel');
step('1. Model, gradient and random experiment', 'Control the initialized residual',
  'Condition the source-output Gaussian field on its non-amplitude environment, then add bias/amplitude shell failures. Eventually the initial bias is at most one, amplitude norm at most two, and residual L² norm is bounded by a confidence-dependent constant times √(log log n). This supporting input is not yet the post-kick entry theorem.',
  P + 'InitializedResidual.lean', 'eventually_initializationPaperInitialResidualLemma');

step('2. Exact-kick moments and physical derivative shell', 'Prove a conditional score moment bound',
  'Separate the frozen residual offset from the Gaussian amplitude dependence. Row-covariance and fourth-moment controls give exponential score tails; integrate those tails to obtain a Gamma-function pth-moment bound. The displayed environment hypotheses are discharged on good environments downstream, not assumed by the headline.',
  P + 'ExactKickUpperMoment.lean', 'lintegral_initialHiddenKickScore_coordinate_abs_rpow_le_of_rowCovariance_rowFourth');
step('2. Exact-kick moments and physical derivative shell', 'Lift derivative moments to a Hilbert jet',
  'Apply coordinate moment estimates to the source derivatives, integrate their squared norms, and aggregate the finite derivative jet. The actual H¹⁰ object is a finite smooth L² jet, not an unproved identification with an arbitrary weak Sobolev space. Its pth moment has an explicit factorial/Gamma growth rate.',
  P + 'ExactKickPointH10Moment.lean', 'lintegral_initialHiddenKickPointScoreH10RowEnergy_rpow_le');
step('2. Exact-kick moments and physical derivative shell', 'Choose moments and take a finite union',
  'Choose the moment order logarithmically and absorb factorial growth into a logarithmic threshold. Integrate over good environments and union over the r hidden coordinates and nine derivative orders. Include the good-environment complement in the failure charge.',
  P + 'ExactKickPointH10ScheduledTail.lean', 'eventually_measureReal_exactKickPointH10ScheduledTail_le');
step('2. Exact-kick moments and physical derivative shell', 'Transfer score control to physical derivatives',
  'Intersect the initial curve-envelope event with the exact-kick H¹⁰ event. Bound each post-kick derivative as the sum of its initial derivative and its exact kick correction. The quoted event implication covers the physical derivative orders two through eight in Euclidean norm.',
  physical, 'initializationPostFirstKickExactKickPhysicalDerivativeShellGoodEvent_bounds');
step('2. Exact-kick moments and physical derivative shell', 'Obtain the absolute entry-loss cap',
  'The exact first-update residual decomposition separates its Gaussian field and nonlinear corrections. The scheduled score/renewal estimates bound those components. Reallocating confidence realizes any sufficiently large kick exponent while retaining an event on which the first post-entry loss is at most two, uniformly in the later rate.',
  P + 'ExactKickPointScoreScheduledClosure.lean', 'eventually_exists_paperScheduledFirstUpdateLoss_le_two_event_of_largeKickExponent');

step('3. Analytic nets, renewal and low-filter entry', 'Approximate the analytic curve by finitely many jets',
  'For bounded frequencies, every fixed derivative of a sine curve has a factorial Taylor remainder. Quantize the finite Taylor coefficients to obtain a finite curve net; combine curve approximation with a source endpoint grid. This replaces an adaptive random-curve assertion by uniform control over a deterministic finite class.',
  'MMNNTrain/Initialization/Compression/Taylor/InitializationDeterministicAnalyticCurveNet.lean', 'analyticSineCurve_finiteJet_taylor_approximation');
step('3. Analytic nets, renewal and low-filter entry', 'Evaluate the population renewal kernel',
  'Integrate Gaussian outer rows and full-period phases to compute the weighted cosine–sine covariance vector. Its explicit Gaussian exponential prefactor is bounded in the renewal regime. Empirical mixed kernels can then be compared to this population quantity uniformly on the net.',
  P + 'DeterministicTubeRenewal.lean', 'norm_postKickMixedCurvePopulationWeightedCosSinVector_le_renewal_envelope');
step('3. Analytic nets, renewal and low-filter entry', 'Build the high-probability analytic-net event',
  'Use independent-row concentration on the finite coefficient/endpoint grids, pass grid estimates to the continuum with deterministic envelopes, and include full-entry failures. The resulting net event costs δ plus exp(−n^(1/5)/4). It is one initialization event, not an independent fresh event at each GD iterate.',
  'MMNNTrain/Initialization/EntryKick/Schedules/InitializationPostKickMixedNetDiagonalSchedule.lean', 'eventually_measureReal_analyticCurveNetGoodEvent_renewalSchedule_lower');
step('3. Analytic nets, renewal and low-filter entry', 'Transfer population covariance to the empirical operator',
  'On the analytic-net event, finite-grid accuracy and deterministic passoff errors bound the norm of empirical post-kick output covariance minus its population Gaussian covariance. This is the operator bridge consumed by the parametrix/ridge argument.',
  'MMNNTrain/Initialization/EntryKick/Fields/InitializationPostKickAnalyticCurveNetOperatorBound.lean', 'norm_initializationPostFirstKickOutputFeatureCovariance_sub_population_le_of_analyticCurveNet');
step('3. Analytic nets, renewal and low-filter entry', 'Control the target ridge quadratic form',
  'Use the physical derivative shell to construct the target parametrix, including its constant mode, and make its basis defects and net covariance error smaller than the safe ridge budget. This gives a uniform ridge-resolvent quadratic bound over the concrete target L² subspace on a proved probability event.',
  physical, 'eventually_measureReal_normalizedPhysicalShell_actualTargetRidgeQuadratic_lower');
step('3. Analytic nets, renewal and low-filter entry', 'Pass from output ridge to the full tangent low filter',
  'The full tangent covariance dominates the output-feature covariance. The corresponding resolvent order and quadratic estimate transfer target control to the full actual tangent operator. This quoted theorem concerns the rational positive-ridge filter; it is not being identified with the cutoff multiplier.',
  physical, 'eventually_measureReal_normalizedPhysicalShell_fullActualTargetLowFilter_lower');
step('3. Analytic nets, renewal and low-filter entry', 'Assemble the cutoff-filtered entry residual',
  'Pass rational-ridge target control to the admissible cutoff multiplier. Decompose the actual post-kick residual into target/bias, initialized amplitude field, and exact first-update corrections; intersect their proved good events and use the triangle inequality. Their three √ε/96 budgets give √ε/32.',
  physical, 'eventually_measureReal_normalizedPhysicalShell_smoothEntryResidual_lower');
step('3. Analytic nets, renewal and low-filter entry', 'Put entry filter and first loss on the same actual-run event',
  'Choose explicit entry exponents, identify the first simultaneous update with postEntryTrajectory 0, and intersect the small-low-filter event with the absolute first-loss event. The conclusion is uniform in the late learning rate; scalar confidence absorption is performed in later assembly.',
  physical, 'eventually_measureReal_actualRun_smoothEntryResidual_and_firstLoss_selectedExponents');

step('4. Shared fields and spatial regularity', 'Extract pointwise first/matrix field bounds',
  'The combined field event excludes a bad projection or quadratic matrix field at any site in the ball and any unit direction. Taking its complement therefore yields both uniform pointwise bounds. These are initialization-field bounds, not an independence claim along the adaptive trajectory.',
  'MMNNTrain/Initialization/EntryKick/Output/InitializationPostKickCombinedFieldGoodEvent.lean', 'initializationPostKickCombinedFieldGoodEvent_bounds');
step('4. Shared fields and spatial regularity', 'Charge the TA1 input event',
  'Intersect the exact residual cap with the scheduled regularity event. Their complement charges are 2δ and 14δ, so the common TA1 input event has failure at most 16δ. Its concrete components supply residual, anchored-field, amplitude and row controls downstream.',
  'MMNNTrain/Initialization/EntryKick/Output/InitializationPostKickCombinedFieldGoodEvent.lean', 'eventually_initializationPostKickTA1InputGoodEvent_failure_le');
step('4. Shared fields and spatial regularity', 'Derive regularity on the whole trainable ball',
  'Transport anchored first/matrix fields through the post-kick amplitude change, use sharp row-energy and center-amplitude bounds, and control the entire trainable ball. Obtain actual network Jacobian and Hessian bounds uniformly for every parameter in that ball, not merely at sampled iterates.',
  P + 'RegularityBall.lean', 'initializedPostEntryRegularityBounds_on_trainableBall_of_scheduledNetGoodEvent_of_centerAmplitudeEnergy_sharpRows');
step('4. Shared fields and spatial regularity', 'Package spatial estimates without assuming a certificate',
  'Combine the actual net and TA1 memberships with the proved regularity bounds and kernel-motion envelope. Construct ReadableShellSpatialBounds at the literal first post-kick iterate. The remaining scalar motion fit is explicit here and is later discharged by the exponent ledger.',
  spatial, 'readableShellSpatialBounds_of_scheduledTA1NetGoodEvent');

step('5. Deterministic stopped-tube closure', 'Control every candidate segment geometrically',
  'If the accepted point is within 3ρ/4 of the center and the full next step has length at most ρ/10, the triangle inequality puts the complete candidate segment inside radius ρ. This lemma alone does not prove the accepted-radius or step-length estimates; those are established by the stopped induction.',
  'MMNNTrain/Dynamics/Descent/CandidateSegment.lean', 'ScheduledMMNNRun.postEntryCandidateSegment_center_distance_le');
step('5. Deterministic stopped-tube closure', 'Avoid circular use of the loss-Hessian bound',
  'The readable-shell Hessian bound is available only where loss is at most 2E. Prove by a continuous first-exit argument that the whole gradient segment remains below 2E, then apply Taylor’s theorem on that segment. Under ηH_L ≤ 1 this gives the usual half-descent inequality.',
  spatial, 'populationLoss_gradientStep_candidateTaylor_of_readableShell_firstExit');
step('5. Deterministic stopped-tube closure', 'Track the frozen low filter through a prefix',
  'Fix the spectral filter at entry. Write the exact residual update as tangent evolution plus a quadratic Taylor remainder. Contraction and telescoped half-descent bound the filter by its entry size plus drift and remainder. The scheduled bounds add as √ε/16 + √ε/32 + √ε/32 = √ε/8. Above ε this is at most ‖e‖/8, since ‖e‖²=2L. The fixed filter is not silently replaced by a moving one.',
  'MMNNTrain/Dynamics/Schedules/ScheduledFixedFilterTrackedCapsDescentPrefix.lean', 'ScheduledMMNNRun.smoothSpectralLowFilter_residual_bound_of_trackedCaps_halfDescent');
step('5. Deterministic stopped-tube closure', 'Convert small low filter and small drift to PL',
  'Finite-range spectral decomposition gives (3μ/2)‖e‖² ≤ ⟨K₀e,e⟩ + 6μ‖Pe‖². If ‖Pe‖≤‖e‖/8 and ‖K−K₀‖≤μ/8, then ⟨Ke,e⟩≥(3/2−6/64−1/8)μ‖e‖²≥(μ/2)‖e‖²=μL. The exact width-normalized gradient-energy identity then gives nμL ≤ ‖∇L‖².',
  'MMNNTrain/Model/Operators/PositiveRidgeActualMovingPL.lean', 'populationGradient_pl_of_smoothSpectralLowFilter_and_movingKernel');
step('5. Deterministic stopped-tube closure', 'Telescope descent into a path-energy budget',
  'Summing half-descent over the finite prefix yields Ση_t‖∇L_t‖² ≤ 2E, because the final loss is nonnegative. Weighted Cauchy–Schwarz and η_t≤2η∞ for post-entry steps give distance²≤2EΣη_t≤4Eη∞t. These deterministic bounds work for the actual adaptive run and use no renewed probabilistic independence.',
  'MMNNTrain/Dynamics/StoppedPath/StoppedTrajectoryPrefix.lean', 'ScheduledMMNNRun.postEntryWeightedGradientEnergy_le_of_halfDescent');
step('5. Deterministic stopped-tube closure', 'Leave a strict accepted-radius reserve',
  'For ρ² = 32E/(nμ) log(2E/ε), the scheduled step-size inequality absorbs the ceiling in N = ceil(4/(η∞nμ) log(2E/ε)). It proves 4Eη∞N ≤ (3ρ/4)². Together with the energy budget this prevents accepted iterates from exiting the smaller ball.',
  'MMNNTrain/Dynamics/Descent/CandidateRadiusBudget.lean', 'manuscript_strict_candidate_radius_budget');
step('5. Deterministic stopped-tube closure', 'Bootstrap radius and loss by strong induction',
  'Assume local half-descent only while radius≤3ρ/4 and loss≤E. Strong induction supplies these conditions at every earlier step, so the telescoped energy estimate proves the next radius bound and the last half-descent inequality proves the next loss bound. Thus both remain valid through N. PL is not needed to establish this bootstrap; it is applied afterward to force a hit.',
  'MMNNTrain/Dynamics/StoppedPath/StoppedTrajectoryRegion.lean', 'ScheduledMMNNRun.postEntry_stoppedRegion_of_local_halfDescent');
step('5. Deterministic stopped-tube closure', 'Close tube, half-descent, capture-or-PL and hitting together',
  'Induct on the stopped prefix. Radius and loss reserves justify candidate Taylor descent; descent controls energy and movement; fixed-filter drift plus remainder budgets give capture-or-PL. If no hit occurred by N, PL and half-descent would force terminal loss below ε, a contradiction. The quoted theorem explicitly exports half-descent and hitting rather than hiding them in a certificate.',
  spatial, 'ScheduledMMNNRun.captureOrPL_halfDescent_and_captureBy_paperHorizon_of_readableShell');
step('5. Deterministic stopped-tube closure', 'Choose the least hit and retain its geometric prefix',
  'Use Nat.find on the proved nonempty set of hit times. Before this least time, the capture alternative is impossible, so PL is available. Half-descent gives L_(t+1)≤L_t−η_t‖∇L_t‖²/2≤(1−η∞nμ/2)L_t. Iterate and compare (1−η∞nμ/2)^t to exp(−η∞nμt/2). No decay assertion after the first hit is needed.',
  'MMNNTrain/Dynamics/StoppedPath/StoppedTrajectoryPrefix.lean', 'ScheduledMMNNRun.firstHit_geometric_of_halfDescent_captureOrPL');

step('6. Discharge scalar assumptions and combine probabilities', 'Encode one compatible target-independent exponent ledger',
  'Set K=D+3, λ=20K+6ζ+10(D+1)+100 and Q=λ+4K+1. Encode these in the selected capture ledger with δ_exp=1/4 and nonnegative effective/target exponents. The quoted algebra proves the parameter identities, R≥2, Mη=2λ+1/4 and MT=3λ+Q+1/2.',
  'MMNNTrain/Dynamics/Schedules/ExponentLedger.lean', 'actualSmoothEntryExponents_selectedCaptureLedger');
step('6. Discharge scalar assumptions and combine probabilities', 'Turn net, TA1 and actual entry into a first-hit theorem',
  'The selected schedule proves Jacobian/Hessian step tests, radius ≤ n, drift ≤ μ/8, small remainder and movement budgets, and the source-index horizon reserve. Construct the capture data from event membership. If E≤ε, use post-entry hit zero; otherwise invoke the stopped-tube theorem. No scalar/capture record remains among the caller’s hypotheses.',
  selected, 'eventually_selectedTA1FirstHitGeometric_of_net_TA1_and_actualEntry');
step('6. Discharge scalar assumptions and combine probabilities', 'Intersect the actual initialization events',
  'Use real-measure complement/union inequalities: selected entry costs at most δ, the analytic net costs δ+exp(−n^(1/5)/4), and TA1 costs 16δ. Their common event thus has probability at least 1−18δ−exp(−n^(1/5)/4). No independence between these events is assumed.',
  physical, 'eventually_measureReal_actualRun_selectedCaptureCommonEvent_lower');
step('6. Discharge scalar assumptions and combine probabilities', 'Push the common event through deterministic capture',
  'Choose χ(t)=min(1,max(0,2−t)), verify its four spectral cutoff inequalities, and apply the selected deterministic first-hit theorem pointwise on the common event. Measure monotonicity transfers the probability bound to the actual entry-loss, least-hit and geometric-prefix event.',
  physical, 'eventually_measureReal_actualRun_selectedFirstHitGeometric_lower');
step('6. Discharge scalar assumptions and combine probabilities', 'Absorb the last stretched-exponential charge',
  'For every requested inverse-log exponent D, exp(−n^(1/5)/4) is eventually at most (log n)^(−D). This scalar comparison raises the common-event failure coefficient from 18 to 19 and produces the rate used by the headline.',
  physical, 'eventually_stretchedRenewalCharge_le_logTail');
step('6. Discharge scalar assumptions and combine probabilities', 'Obtain the actual post-entry probability theorem',
  'Combine the preceding inclusion with the stretched-exponential absorption. Obtain eventual probability at least 1−19δ for E≤2 and the least post-entry hit, geometric prefix, ceiling horizon and one-step source-index reserve. There is no analytic or trajectory certificate assumed in this theorem.',
  physical, 'eventually_measureReal_actualRun_selectedFirstHitGeometric_paperRate');

step('7. Measurability, source indexing and the final theorem', 'Make each finite-time loss continuous',
  'Encode the actual trainable iterate together with unchanged fixed coordinates. Induct on the exact recurrence using continuity of the decoded gradient coordinates, then compose with the continuous decoded loss. This proves measurability of every scalar loss variable without a surrogate trajectory.',
  'MMNNTrain/Dynamics/StoppedPath/InitializedRunScalarContinuity.lean', 'continuous_initializedPopulationGradientRun_lossTrace');
step('7. Measurability, source indexing and the final theorem', 'Make the complete first-hitting event measurable',
  'Loss comparisons are measurable; the logarithmic ceiling bound is measurable by measurable logarithm and natural ceiling. Express the existential hit time as a countable union and the pre-hit/geometric quantifiers as countable intersections. Intersect them with the source loss-one cap.',
  headline, 'measurableSet_sourceFiniteWidthFirstHittingEvent');
step('7. Measurability, source indexing and the final theorem', 'Translate post-entry time to source time',
  'The post-entry trace at t is source loss at t+1. Set τ_source=τ_post+1, rewrite m−1+1=m for m≥1, and expand paperHorizon into the displayed ceiling. The reserved +1 keeps the source hit inside the selected logarithmic horizon.',
  headline, 'mem_sourceFiniteWidthFirstHittingEvent_of_postEntry');
step('7. Measurability, source indexing and the final theorem', 'Transfer the probability to the source-index event',
  'Apply the source-index inclusion to every sample in the actual post-entry event and use measure monotonicity. This gives the eventual source first-hitting probability bound at the chosen rank, rates, ridge and tolerance.',
  headline, 'eventually_measureReal_sourceFiniteWidthFirstHittingEvent');
step('7. Measurability, source indexing and the final theorem', 'Choose exponents before the target and extract n₀',
  'Positivity of the explicit exponents is algebraic. Only after fixing a normalized trigonometric target invoke the eventual probability theorem. Combine its eventual set with n≥2 and use eventually_atTop to obtain one threshold n₀ valid for every n≥n₀. Thus n₀ may depend on the target, but all selected exponents do not.',
  headline, 'finiteWidthFirstHitting');
step('7. Measurability, source indexing and the final theorem', 'Recover the literal finite-minimum conclusion',
  'The finite image of source losses at indices 0,…,H is nonempty. The already proved hit τ is one of those indices; its value is at most ε. The finite minimum is no larger than that value. This is a derived deterministic conclusion, not an extra event hypothesis.',
  headline, 'sourceFiniteWidthLossMinimum_le_of_mem');

step('8. Reusable scaffold contracts (supporting, not additional headline assumptions)', 'Bounded empirical Hoeffding tails',
  'For an independent bounded family, Mathlib’s sub-Gaussian theory gives the centered upper tail. Negating the family gives the merged lower tail. Callers must prove independence, measurability and interval bounds for their concrete rows.',
  'MMNNTrain/Scaffold/Probability/Concentration/FiniteEmpiricalMeanHoeffding.lean', 'measureReal_sum_centered_ge_le_of_iIndepFun_mem_Icc');
step('8. Reusable scaffold contracts (supporting, not additional headline assumptions)', 'Gaussian fifth-direction small balls',
  'A finite-dimensional Hilbert Gaussian with covariance HH* and fifth singular value at least σ has five orthonormal nondegenerate projections. Their box-density bound implies a norm small-ball probability of order (u/σ)^5, uniformly under deterministic translation. Concrete covariance and singular-margin hypotheses remain obligations for callers.',
  'MMNNTrain/Scaffold/Probability/SmallBall/GaussianHilbertCovarianceFiveSmallBall.lean', 'measure_norm_const_add_le_of_hilbertGaussian_fifthMargin');
step('8. Reusable scaffold contracts (supporting, not additional headline assumptions)', 'Hilbert Bernstein tail conversion',
  'A proved integrable cosh-MGF bound yields the explicit square-root-plus-linear Bernstein tail. The generic conversion assumes the MGF estimate; independent-product iteration and row moments are separate supporting owners. It is not, by itself, a theorem that arbitrary MMNN increments are independent.',
  'MMNNTrain/Scaffold/Probability/Concentration/HilbertBernstein.lean', 'measureReal_norm_ge_le_of_cosh_mgf_bernstein');
step('8. Reusable scaffold contracts (supporting, not additional headline assumptions)', 'Finite Hilbert coordinate moments',
  'For nonnegative coordinates and p≥2, use the power-mean/Hölder inequality to bound the pth power of their Euclidean norm by the cardinality factor times the sum of pth powers. This is the dimension bookkeeping used when coordinate estimates are promoted to a finite Hilbert jet.',
  'MMNNTrain/Scaffold/Analysis/Inequalities/FiniteHilbertRpow.lean', 'sqrt_sum_sq_rpow_le_card_mul_sum_rpow');

function declaration(file, name) {
  const s = fs.readFileSync(file, 'utf8');
  const escaped = name.replace(/[.*+?^${}()|[\]\\]/g, '\\$&');
  const m = new RegExp(`^theorem\\s+${escaped}(?=\\s|\\{)`, 'm').exec(s);
  if (!m) throw new Error(`Missing theorem ${name} in ${file}`);
  let depth = 0, comment = 0, quoted = false, pendingLet = 0;
  for (let i = m.index; i < s.length; i++) {
    if (!quoted && s.startsWith('/-', i)) { comment++; i++; continue; }
    if (comment && s.startsWith('-/', i)) { comment--; i++; continue; }
    if (comment) continue;
    if (!quoted && s.startsWith('--', i)) {
      const end = s.indexOf('\n', i);
      i = end === -1 ? s.length : end;
      continue;
    }
    if (s[i] === '"' && s[i - 1] !== '\\') quoted = !quoted;
    if (quoted) continue;
    if ('({['.includes(s[i])) depth++;
    if (')}]'.includes(s[i])) depth--;
    // Proposition-level let-bindings also contain :=. Skip their assignments,
    // but retain the final theorem delimiter (including non-tactic proofs).
    if (depth === 0 && !/[\w']/.test(s[i - 1] ?? '') && /^letI?\b/.test(s.slice(i)))
      pendingLet++;
    if (depth === 0 && s.startsWith(':=', i) && pendingLet > 0) {
      pendingLet--;
      i++;
      continue;
    }
    if (depth === 0 && s.startsWith(':=', i)) return {
      statement: s.slice(m.index, i).trimEnd(),
      line: s.slice(0, m.index).split('\n').length,
    };
  }
  throw new Error(`Missing theorem body boundary: ${file}:${name}`);
}
const html = s => s.replaceAll('&', '&amp;').replaceAll('<', '&lt;')
  .replaceAll('>', '&gt;').replaceAll('|', '&#124;').replaceAll('\n', '&#10;');
const tableRow = r => {
  const d = declaration(r.file, r.name);
  return `| **${r.title}.** ${r.argument} | ` +
    `[${r.file}](${r.file}#L${d.line})<br>` +
    `<code>MMNNTrain.${r.name}</code><pre><code class="language-lean">` +
    `${html(d.statement)}</code></pre> |`;
};
const manifest = JSON.parse(fs.readFileSync('docs/LEAN_MODULE_MANIFEST.json', 'utf8'));
const purposeSource = fs.readFileSync('scripts/generate_lean_folder_indexes.mjs', 'utf8');
const purposes = new Map([...purposeSource.matchAll(/^  '([^']+)': '([^']+)',$/gm)]
  .map(m => [m[1], m[2]]));
const folderTable = Object.entries(manifest.groups).sort(([a], [b]) => a.localeCompare(b))
  .map(([dir, count]) => {
    const role = dir.slice('MMNNTrain/'.length);
    if (!purposes.has(role)) throw new Error(`No purpose for ${dir}`);
    return `| [${role}](${dir}/README.md) (${count} owners) | ${purposes.get(role)} |`;
  }).join('\n');
const sections = [...new Set(rows.map(r => r.section))];
const tables = sections.map(section => `## ${section}\n\n` +
  '| Mathematical proof / role | Lean owner and complete theorem statement |\n' +
  '| --- | --- |\n' + rows.filter(r => r.section === section).map(tableRow).join('\n')).join('\n\n');
const document = String.raw`# MMNN project blueprint and two-column proof outline

This is a blueprint of the **actual Lean proof**, not a reconstruction from
manuscript labels. It traces the constructive endpoint
\`MMNNTrain.finiteWidthFirstHitting\` and its principal supporting branches.
The complete manuscript statement/declaration catalogue remains
[PAPER_THEOREM_INDEX.md](PAPER_THEOREM_INDEX.md).

The right-hand column quotes **complete source theorem headers**, with all
displayed hypotheses and conclusions, and links to their owning source lines.
Only proof terms/tactic bodies are omitted; there are no ellipses in the quoted
statements. Read these statements in namespace \`MMNNTrain\`, with the imports and
open declarations of their owner files. Definitions appearing in the statements
have the meanings fixed below or in their linked owners.

Source snapshot: commit \`5bde383\`, Lean **4.34.0-rc2** and Mathlib
\`v4.34.0-rc2\`. This document is a source audit, **not new proof verification**.
After relocation, the local file-gate record contains 60/1,696 passes, including
all 57 scaffolds and the three merges; the remaining route has not been certified
locally at its new paths. The earlier pre-relocation headline audit reported only
\`propext\`, \`Classical.choice\` and \`Quot.sound\`; that historical result is not
a claim that the relocated route has completed verification. See the
[file-gate report](docs/LEAN_REORGANIZATION_VERIFICATION.json) and
[README verification instructions](README.md#verification).

## A. Mathematical contract and normalization

Write $\nu=\tfrac12\,dx$ on $[-1,1]$. The Lean definitions are

$$
\|h\|_{L^2(\nu)}^2=\int h(x)^2\,d\nu(x),\qquad
\mathcal L(\vartheta)=\tfrac12\|f_\vartheta-g\|_{L^2(\nu)}^2
=\tfrac14\int_{-1}^1(f_\vartheta(x)-g(x))^2\,dx.
$$

Thus the half in the loss is **in addition to** the half in the source measure.
The target hypothesis is exactly \`populationNormSq target.eval = 1\`.
The residual identity used by PL is $\|e\|_{L^2(\nu)}^2=2\mathcal L$.
These conventions come from
[PopulationLoss.lean](MMNNTrain/Model/Calculus/PopulationLoss.lean#L45).

The network is

$$
s_j(x)=\sin(w_jx+b_j),\quad
\Theta_i(x)=c_i+\sum_j a_{ij}s_j(x),\quad
f_\vartheta(x)=C+\sum_k A_k\sin(B_k+W_k\cdot\Theta(x)).
$$

Here $w,b,W,B$ are fixed after initialization and $(C,A,c,a)$ are updated
simultaneously. The independent laws are continuous uniforms $w_j,b_j$ on
$[-1,1]$, $B_k$ on $[-\pi,\pi]$, outer weights $W_{ki}\sim N(0,1/(3r))$,
and each initially trainable coordinate $\sim N(0,1/(3n))$.
See [Architecture.lean](MMNNTrain/Model/Network/Architecture.lean) and
[Initialization.lean](MMNNTrain/Model/Initialization/Initialization.lean).
No coordinate is resampled during training.

For $D,\zeta>0$, the headline chooses, before the target,

$$
\begin{aligned}
K&=D+3, & \lambda&=20K+6\zeta+10(D+1)+100, & Q&=\lambda+4K+1,\\
R&=7\lambda+3Q+\zeta+\tfrac14,
&M_\eta&=2\lambda+\tfrac14,
&M_T&=3\lambda+Q+\tfrac12.
\end{aligned}
$$

At sufficiently large widths, set $\ell=\log n$,
$r=\lceil\ell^R\rceil$, $\Lambda=\ell^\lambda$,
$\mu=\ell^{-(Q+\lambda)}$, $\varepsilon=\ell^{-\zeta}$,
$\eta_0=\sqrt r\Lambda/n$, $\eta_\infty=1/(n\ell^{M_\eta})$,
and $H=\lfloor\ell^{M_T}\rfloor$. The actual rate is
$\eta_m=\eta_\infty+(\eta_0-\eta_\infty)(\eta_\infty/\eta_0)^m$.
The positive-log identity $\mu=\ell^{-Q}/\Lambda$ is proved in
[ManuscriptScalarCandidate.lean](MMNNTrain/Dynamics/Descent/ManuscriptScalarCandidate.lean).

With initialization probability at least $1-19\ell^{-D}$, source loss $L_1\le2$
and there is a least source hit $1\le\tau\le H$ such that

$$
L_\tau\le\varepsilon,\quad
L_m>\varepsilon\ (1\le m<\tau),\quad
L_m\le e^{-\eta_\infty n\mu(m-1)/2}L_1\ (1\le m\le\tau),\quad
\tau\le1+\left\lceil\frac4{\eta_\infty n\mu}
\log\frac{2L_1}{\varepsilon}\right\rceil.
$$

The minimum over indices $0,\ldots,H$ is consequently at most $\varepsilon$.
There is no asserted geometric decay after the least hit. Only the eventual
width threshold may depend on the target, including its coefficient sum and
finite-dimensional target data; the exponents above do not.

## B. Logical blueprint

The core arrows below are proof-application dependencies, not merely imports.
Rows in Sections 1–7 expand these branches; Section 8 records reusable contracts.

\`\`\`text
Actual product initialization + exact recursive GD
  ├─ exact-score moments → H10 kick control → physical derivative shell
  │    → target parametrix + empirical ridge → small entry low filter and L1 ≤ 2
  ├─ deterministic analytic finite net → independent-row renewal concentration
  │    → common analytic-net event
  └─ residual/amplitude/first/matrix-field estimates → common TA1 event
       ↓
Common entry ∩ net ∩ TA1 event (failure ≤ 18δ + exp(−n^(1/5)/4))
       ↓                     explicit exponent ledger discharges scalar margins
Whole-ball regularity + kernel motion → readable-shell spatial bounds
       ↓
Stopped induction: candidate containment + first-exit Taylor + frozen-filter drift
       ↓
Capture-or-PL + half-descent → least post-entry hit and geometric prefix
       ↓
Stretched-exponential absorption → failure ≤ 19δ
       ↓
Source-index shift + measurable event + eventual threshold extraction
       ↓
finiteWidthFirstHitting → finite minimum of source losses ≤ ε
\`\`\`

The tube induction is simultaneous, not circular: conditional local descent
gives an energy reserve, the reserve keeps accepted points and complete
candidate steps in the tube, and local field/Hessian bounds then justify the
next descent step. The loss cap along a candidate segment is established by a
separate continuous first-exit argument.

The cutoff used at the final application is
$\chi(t)=\min(1,\max(0,2-t))$. Despite the identifier
\`TeXSmoothSpectralCutoff\`, its contract consists of four scalar bounds and
plateaus, **not a differentiability assumption**. The main application proves
those four properties directly. The rational positive-ridge filter and this
cutoff multiplier are distinct constructions, connected by explicit estimates.

Conditional intermediate records such as \`ReadableShellSpatialBounds\` and
\`SelectedTA1ScheduledNetCaptureData\` organize local estimates. They are
**constructed inside the endpoint proof** from actual events and selected
schedules, not assumed as analytic certificates by the final theorem.
The older \`Dynamics/Interfaces\` modules are retained dependencies, not the
canonical unconditional endpoint.

## C. Whole-project ownership blueprint

The 1,695 retained Lean modules are distributed across the 47 subject folders
below. They are dependency/scaffold owners, not 1,695 independent manuscript
theorems. The [ownership manifest](docs/LEAN_MODULE_MANIFEST.json) lists every
file and declaration; each linked folder index lists its module owners.
\`Scaffold\` has an isolated local import closure; model-dependent helpers live
under \`Model/MathematicalAdapters\`. Standard facts are reused from Mathlib.

| Subject folder | Mathematical responsibility |
| --- | --- |
${folderTable}

## D. Two-column proof outline

The left column explains why each step is true and how it is used. The right
column contains the corresponding full Lean theorem statement, without its
implementation. A local conditional theorem is marked as such in its proof
explanation; later rows show where its hypotheses are discharged.

${tables}

## E. Source-audit checks

The ${rows.length} quoted headers are extracted directly from their named owner
files up to the top-level \`:=\`, never reconstructed from prose. The generator
checks that each named theorem exists and that every folder has a purpose.
To regenerate after intentional source changes, or audit that the saved
document still matches the source:

\`\`\`sh
node scripts/generate_proof_blueprint.mjs
node scripts/generate_proof_blueprint.mjs --check
\`\`\`

These commands check documentation correspondence, not Lean elaboration,
kernel acceptance, axiom closure, or semantic equivalence with a removed
manuscript. For original manuscript statements and explicit support-versus-full
statement boundaries, use [PAPER_THEOREM_INDEX.md](PAPER_THEOREM_INDEX.md).
`.replaceAll('\\`', '`').replace(/\]\((?!https?:|#)([^)]+)\)/g, '](../$1)');
// String.raw preserves TeX; remove only template-literal backtick escaping.
if (process.argv.includes('--check')) {
  if (!fs.existsSync('blueprint/PROOF_BLUEPRINT.md') || fs.readFileSync('blueprint/PROOF_BLUEPRINT.md', 'utf8') !== document)
    throw new Error('Blueprint differs from source-generated statements or ownership data.');
  console.log(`${rows.length} complete theorem statements and 47 subject folders match the blueprint.`);
} else {
  fs.mkdirSync('blueprint', {recursive: true});
  fs.writeFileSync('blueprint/PROOF_BLUEPRINT.md', document);
  console.log(`Wrote blueprint/PROOF_BLUEPRINT.md with ${rows.length} complete theorem statements.`);
}
