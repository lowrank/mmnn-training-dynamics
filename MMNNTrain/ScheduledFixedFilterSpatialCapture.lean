import MMNNTrain.ScheduledFixedFilterSpatialLocalHorizon
import MMNNTrain.ScheduledFixedFilterCaptureOrPLPrefix
import MMNNTrain.PopulationLossTrainableBallInitializedStepMargin
import MMNNTrain.PopulationLossLineTaylorDescent
import MMNNTrain.CandidateRadiusBudget
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

set_option maxHeartbeats 1000000

/-!
# Capture from the paper's deterministic spatial conditions

This is the paper-facing stopped-ball assembly for `lem: decay iii`.  Its
spatial hypotheses are imposed only where both the radius and the loss cap
hold.  The first-exit argument below establishes that the loss cap holds on
each complete candidate segment before using the local curvature estimate.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- Continuity turns local Taylor control below a level into a global
two-times-level cap along the segment. -/
private theorem readableShell_continuous_loss_le_two_of_prefix_taylor
    (f : ℝ → ℝ) (eta E : ℝ) (hE : 0 < E)
    (hf : Continuous f) (hzero : f 0 ≤ E)
    (hprefix : ∀ s ∈ Icc 0 eta,
      (∀ u ∈ Icc 0 s, f u ≤ 2 * E) → f s ≤ E) :
    ∀ s ∈ Icc 0 eta, f s ≤ 2 * E := by
  intro s hs
  by_contra hbad
  have hbad' : 2 * E < f s := lt_of_not_ge hbad
  have hzero' : f 0 < 2 * E := by linarith
  let crossings : Set ℝ := Icc 0 s ∩ {u | f u = 2 * E}
  have hcompact : IsCompact crossings :=
    isCompact_Icc.inter_right (isClosed_singleton.preimage hf)
  have hnonempty : crossings.Nonempty := by
    have hvalue := (intermediate_value_Icc hs.1 hf.continuousOn)
      (show 2 * E ∈ Icc (f 0) (f s) by constructor <;> linarith)
    obtain ⟨u, hu, hfu⟩ := hvalue
    exact ⟨u, hu, hfu⟩
  obtain ⟨first, hfirst, hmin⟩ := hcompact.exists_isMinOn
    hnonempty continuous_id.continuousOn
  have hfirstIcc : first ∈ Icc 0 s := hfirst.1
  have hfirstValue : f first = 2 * E := hfirst.2
  have hbefore : ∀ u ∈ Icc 0 first, f u ≤ 2 * E := by
    intro u hu
    by_contra huBad
    have huBad' : 2 * E < f u := lt_of_not_ge huBad
    have hvalue := (intermediate_value_Icc hu.1 hf.continuousOn)
      (show 2 * E ∈ Icc (f 0) (f u) by constructor <;> linarith)
    obtain ⟨v, hv, hfv⟩ := hvalue
    have hvCross : v ∈ crossings :=
      ⟨⟨hv.1, (hv.2.trans hu.2).trans hfirstIcc.2⟩, hfv⟩
    have hfirstLe : first ≤ v := hmin hvCross
    have huEq : u = first := le_antisymm hu.2 (hfirstLe.trans hv.2)
    rw [huEq] at huBad'
    linarith
  have hfirstGlobal : first ∈ Icc 0 eta :=
    ⟨hfirstIcc.1, hfirstIcc.2.trans hs.2⟩
  have hfirstLow := hprefix first hfirstGlobal hbefore
  linarith

/-- The parameter direction whose coordinates are the correlations of a
source `L²` vector with the MMNN tangent coordinates. -/
def tangentPairingDirection {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r)
    (v : Lp ℝ 2 normalizedIntervalMeasure) : TrainableParameters n r :=
  { outputBias := inner ℝ (tangentCoordinateFeatureL2 fixed parameters .outputBias) v
    outputAmplitude := fun k =>
      inner ℝ (tangentCoordinateFeatureL2 fixed parameters (.outputAmplitude k)) v
    hiddenBias := fun i =>
      inner ℝ (tangentCoordinateFeatureL2 fixed parameters (.hiddenBias i)) v
    hiddenWeight := fun i j =>
      inner ℝ (tangentCoordinateFeatureL2 fixed parameters (.hiddenWeight i j)) v }

/-- The correlation direction's Euclidean norm is the quadratic form of the
finite-rank tangent operator. -/
theorem trainableNormSq_tangentPairingDirection
    {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r)
    (hn : n ≠ 0)
    (v : Lp ℝ 2 normalizedIntervalMeasure) :
    trainableNormSq (tangentPairingDirection fixed parameters v) =
      inner ℝ (populationL2TangentOperator fixed parameters v) v := by
  rw [populationL2TangentOperator_eq_finiteRankL2EnergyOperator fixed parameters hn]
  rw [inner_finiteRankL2EnergyOperator_apply]
  rw [trainableNormSq_eq_sum_squares]
  simp only [tangentPairingDirection]
  rw [← sum_tangentCoordinate_expand
    (fun c : TangentCoordinate n r =>
      (inner ℝ (tangentCoordinateFeatureL2 fixed parameters c) v) ^ 2)]

/-- The tangent feature applied to its correlation direction is the actual
population tangent operator applied to the source vector. -/
theorem networkFirstVariationL2_tangentPairingDirection
    {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r)
    (hn : n ≠ 0)
    (v : Lp ℝ 2 normalizedIntervalMeasure) :
    networkFirstVariationL2 fixed parameters
        (tangentPairingDirection fixed parameters v) =
      populationL2TangentOperator fixed parameters v := by
  classical
  let φ : TangentCoordinate n r → Lp ℝ 2 normalizedIntervalMeasure :=
    tangentCoordinateFeatureL2 fixed parameters
  let d := tangentPairingDirection fixed parameters v
  have hpoint (x : ℝ) :
      networkFirstVariation fixed parameters d x =
        ∑ c, inner ℝ (φ c) v * tangentCoordinateFeature fixed parameters c x := by
    rw [networkFirstVariation_eq_trainableInner]
    calc
      trainableInner (networkTangentFeature fixed parameters x) d =
          ∑ c, tangentFeatureCoordinateValue (networkTangentFeature fixed parameters x) c *
            tangentFeatureCoordinateValue d c := by
        simpa only [trainableInner, tangentFeatureCoordinateValue] using
          (sum_tangentCoordinate_expand
            (fun c : TangentCoordinate n r =>
              tangentFeatureCoordinateValue (networkTangentFeature fixed parameters x) c *
                tangentFeatureCoordinateValue d c)).symm
      _ = ∑ c, inner ℝ (φ c) v * tangentCoordinateFeature fixed parameters c x := by
        apply Finset.sum_congr rfl
        intro c _
        have hd : tangentFeatureCoordinateValue d c = inner ℝ (φ c) v := by
          cases c <;> rfl
        rw [hd, ← tangentCoordinateFeature_eq_coordinateValue]
        ring
  have hK : populationL2TangentOperator fixed parameters v =
      ∑ c, (inner ℝ (φ c) v) • φ c := by
    rw [populationL2TangentOperator_eq_finiteRankL2EnergyOperator fixed parameters hn]
    unfold finiteRankL2EnergyOperator
    rw [ContinuousLinearMap.sum_apply]
    rfl
  have hφ : ∀ᵐ x ∂normalizedIntervalMeasure,
      ∀ c : TangentCoordinate n r,
        φ c x = tangentCoordinateFeature fixed parameters c x := by
    rw [Filter.eventually_all]
    intro c
    exact tangentCoordinateFeatureL2_coeFn_ae fixed parameters c
  have hsmul : ∀ᵐ x ∂normalizedIntervalMeasure,
      ∀ c : TangentCoordinate n r,
        ((inner ℝ (φ c) v) • φ c : Lp ℝ 2 normalizedIntervalMeasure) x =
          inner ℝ (φ c) v * φ c x := by
    rw [Filter.eventually_all]
    intro c
    filter_upwards [Lp.coeFn_smul (inner ℝ (φ c) v) (φ c)] with x hx
    simpa only [Pi.smul_apply, smul_eq_mul] using hx
  rw [hK]
  apply Lp.ext
  filter_upwards [networkFirstVariationL2_coeFn_ae fixed parameters d,
    Lp.coeFn_finsetSum Finset.univ
      (fun c : TangentCoordinate n r => (inner ℝ (φ c) v) • φ c), hφ, hsmul]
      with x hvar hsum hφ hsmul
  calc
    networkFirstVariationL2 fixed parameters d x =
        networkFirstVariation fixed parameters d x := hvar
    _ = ∑ c, inner ℝ (φ c) v * tangentCoordinateFeature fixed parameters c x := hpoint x
    _ = ∑ c, inner ℝ (φ c) v * φ c x := by
      apply Finset.sum_congr rfl
      intro c _
      rw [hφ c]
    _ = (∑ c, (inner ℝ (φ c) v) • φ c) x := by
      calc
        _ = ∑ c, ((inner ℝ (φ c) v) • φ c : Lp ℝ 2 normalizedIntervalMeasure) x := by
          apply Finset.sum_congr rfl
          intro c _
          rw [hsmul c]
        _ = (∑ c, (inner ℝ (φ c) v) • φ c) x := by
          simpa only [Finset.sum_apply] using hsum.symm

/-- A Jacobian-energy bound controls the full tangent operator norm by the
square of the Jacobian bound.  This is the `J J*` implication used in the
paper's stability condition. -/
theorem norm_populationL2TangentOperator_le_sq_of_jacobianEnergyBound
    {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) (hn : n ≠ 0) {J : ℝ}
    (hjacobian : NetworkJacobianEnergyBound fixed parameters J) :
    ‖populationL2TangentOperator fixed parameters‖ ≤ J ^ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg J) fun v => ?_
  let d := tangentPairingDirection fixed parameters v
  have hquadratic : 0 ≤ inner ℝ (populationL2TangentOperator fixed parameters v) v :=
    populationL2TangentOperator_quadratic_nonneg fixed parameters v
  have hq : trainableNormSq d =
      inner ℝ (populationL2TangentOperator fixed parameters v) v :=
    trainableNormSq_tangentPairingDirection fixed parameters hn v
  have hvar := networkFirstVariationL2_tangentPairingDirection fixed parameters hn v
  have hnormVar :
      ‖networkFirstVariationL2 fixed parameters d‖ ^ 2 =
        populationNormSq (networkFirstVariation fixed parameters d) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    unfold populationNormSq
    apply integral_congr_ae
    filter_upwards [networkFirstVariationL2_coeFn_ae fixed parameters d] with x hx
    rw [hx, Real.inner_apply]
    ring
  have hvarEnergy :
      ‖populationL2TangentOperator fixed parameters v‖ ^ 2 ≤
        J ^ 2 * trainableNormSq d := by
    rw [← hvar, hnormVar]
    exact hjacobian d
  have hqzero : trainableNormSq d = 0 →
      ‖populationL2TangentOperator fixed parameters v‖ = 0 := by
    intro hzero
    have hle := hvarEnergy
    rw [hzero] at hle
    nlinarith [sq_nonneg (‖populationL2TangentOperator fixed parameters v‖)]
  have hqnorm : trainableNormSq d ≤
      ‖populationL2TangentOperator fixed parameters v‖ * ‖v‖ := by
    rw [hq]
    exact real_inner_le_norm _ _
  by_cases hvK : ‖populationL2TangentOperator fixed parameters v‖ = 0
  · simp [hvK]
    positivity
  · have hqpos : 0 < trainableNormSq d := by
      by_contra hnot
      have hzero : trainableNormSq d = 0 := by linarith
      exact hvK (hqzero hzero)
    have hsq : trainableNormSq d ^ 2 ≤
        (‖populationL2TangentOperator fixed parameters v‖ ^ 2) * ‖v‖ ^ 2 := by
      nlinarith [hqnorm, sq_nonneg (trainableNormSq d -
        ‖populationL2TangentOperator fixed parameters v‖ * ‖v‖)]
    have hbound : trainableNormSq d ≤ J ^ 2 * ‖v‖ ^ 2 := by
      nlinarith [hvarEnergy, hsq, hqpos]
    have hnorm_bound : ‖populationL2TangentOperator fixed parameters v‖ ^ 2 ≤
        J ^ 4 * ‖v‖ ^ 2 := by
      calc
        _ ≤ J ^ 2 * trainableNormSq d := hvarEnergy
        _ ≤ J ^ 2 * (J ^ 2 * ‖v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hbound (sq_nonneg J)
        _ = J ^ 4 * ‖v‖ ^ 2 := by ring
    have hright : 0 ≤ J ^ 2 * ‖v‖ := mul_nonneg (sq_nonneg J) (norm_nonneg _)
    nlinarith [hnorm_bound, norm_nonneg (populationL2TangentOperator fixed parameters v)]

/-- The permanent output-bias tangent coordinate has unit `L²` norm, so any
valid Jacobian-energy envelope is strictly positive.  This discharges the
minor positivity side condition in the standard gradient-vs-loss estimate. -/
theorem one_lt_or_eq_networkJacobianEnergyBound_sq
    {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) {J : ℝ}
    (hjacobian : NetworkJacobianEnergyBound fixed parameters J) :
    1 ≤ J ^ 2 := by
  let d : TrainableParameters n r :=
    { outputBias := 1
      outputAmplitude := fun _ => 0
      hiddenBias := fun _ => 0
      hiddenWeight := fun _ _ => 0 }
  have hnorm : trainableNormSq d = 1 := by
    simp [d, trainableNormSq_eq_sum_squares]
  have hvar : networkFirstVariation fixed parameters d = fun _ => 1 := by
    funext x
    simp [networkFirstVariation, outerPhaseDirectionalVariation,
      hiddenDirectionalVariation, d]
  have hpop : populationNormSq (networkFirstVariation fixed parameters d) = 1 := by
    rw [hvar]
    rw [populationNormSq, integral_const]
    change ENNReal.toReal (normalizedIntervalMeasure Set.univ) • 1 ^ 2 = 1
    rw [normalizedIntervalMeasure_univ]
    norm_num
  have hbound := hjacobian d
  rw [hnorm, hpop] at hbound
  simpa using hbound

/-- The nonzero output-bias coordinate makes every Jacobian operator-norm
bound strictly positive. -/
theorem positive_of_networkJacobianEnergyBound
    {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) {J : ℝ}
    (hJ : 0 ≤ J) (hjacobian : NetworkJacobianEnergyBound fixed parameters J) :
    0 < J := by
  have hsquare := one_lt_or_eq_networkJacobianEnergyBound_sq fixed parameters hjacobian
  by_contra hnot
  have hzero : J = 0 := le_antisymm (le_of_not_gt hnot) hJ
  rw [hzero] at hsquare
  norm_num at hsquare

/-- TeX's deterministic shell, expressed using the actual product Euclidean
distance and loss, with all regularity hypotheses confined to that shell.
`lossHessian` is the quadratic-form version of the operator-norm Hessian
bound; the remaining fields are exactly the Jacobian, network-Hessian, and
normalized tangent-kernel estimates used downstream. -/
structure ReadableShellSpatialBounds {n r : ℕ}
    (fixed : FixedParameters n r) (center : TrainableParameters n r)
    (target : ℝ → ℝ) (radius E J HL Hf delta : ℝ) : Prop where
  jacobianEnergy : ∀ p,
    trainableEuclideanDistance center p ≤ radius →
    populationLoss fixed p target ≤ 2 * E →
    NetworkJacobianEnergyBound fixed p J
  lossHessian : ∀ p,
    trainableEuclideanDistance center p ≤ radius →
    populationLoss fixed p target ≤ 2 * E →
    ∀ direction,
      |populationLossLineSecondVariationAlong fixed p direction target 0| ≤
        HL * trainableNormSq direction
  networkHessian : ∀ p,
    trainableEuclideanDistance center p ≤ radius →
    populationLoss fixed p target ≤ 2 * E →
    PointwiseNetworkHessianBound fixed p Hf
  kernelMovement : ∀ p,
    trainableEuclideanDistance center p ≤ radius →
    populationLoss fixed p target ≤ 2 * E →
    ‖normalizedL2TangentOperator fixed p -
      normalizedL2TangentOperator fixed center‖ ≤ delta

/-- Re-centering the network's second variation along the same affine
parameter direction preserves its time coordinate. -/
theorem networkSecondVariationAlong_recenter {n r : ℕ}
    (fixed : FixedParameters n r) (parameters direction : TrainableParameters n r)
    (t u x : ℝ) :
    networkSecondVariationAlong fixed parameters direction (t + u) x =
      networkSecondVariationAlong fixed (parameterPerturb parameters direction t)
        direction u x := by
  simp only [networkSecondVariationAlong, parameterPerturb_add]

/-- Conditional loss-Hessian control on the actual radius-and-loss shell is
enough to close the Taylor estimate for one complete candidate segment.  The
proof uses a first crossing of the `2E` loss boundary; it does not assume the
loss cap along the segment. -/
theorem populationLoss_gradientStep_candidateTaylor_of_readableShell_firstExit
    {n r : ℕ} (fixed : FixedParameters n r)
    (center parameters : TrainableParameters n r)
    {target : ℝ → ℝ} (htarget : Continuous target)
    (radius E eta HL : ℝ)
    (hE : 0 < E) (heta : 0 ≤ eta) (hHL : 0 ≤ HL)
    (hstart : populationLoss fixed parameters target ≤ E)
    (hsegment : ∀ u ∈ Icc (-eta) 0,
      trainableEuclideanDistance center
        (parameterPerturb parameters (populationGradient fixed parameters target) u) ≤ radius)
    (hspatialHessian : ∀ p,
      trainableEuclideanDistance center p ≤ radius →
      populationLoss fixed p target ≤ 2 * E →
      ∀ direction,
        |populationLossLineSecondVariationAlong fixed p direction target 0| ≤
          HL * trainableNormSq direction)
    (hstable : eta * HL ≤ 1) :
    (∀ u ∈ Icc (-eta) 0,
      populationLoss fixed
        (parameterPerturb parameters (populationGradient fixed parameters target) u) target ≤ 2 * E) ∧
    populationLoss fixed
      (simultaneousStep parameters (populationGradient fixed parameters target) eta) target ≤
      populationLoss fixed parameters target -
        eta * (1 - HL * eta / 2) *
          trainableNormSq (populationGradient fixed parameters target) := by
  let gradient := populationGradient fixed parameters target
  let q := trainableNormSq gradient
  let f : ℝ → ℝ := fun s =>
    populationLoss fixed (parameterPerturb parameters gradient (-s)) target
  have hq : 0 ≤ q := trainableNormSq_nonneg gradient
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun s =>
    (hasDerivAt_populationLoss_parameterPerturb_along_line
      fixed parameters gradient htarget (-s)).continuousAt.comp
        ((hasDerivAt_id' s).neg).continuousAt
  have hfzero : f 0 ≤ E := by simpa [f, parameterPerturb_zero] using hstart
  have hprefix (s : ℝ) (hs : s ∈ Icc 0 eta)
      (hcap : ∀ v ∈ Icc 0 s, f v ≤ 2 * E) : f s ≤ E := by
    have hcurvature : ∀ u ∈ Icc (-s) 0,
        populationLossLineSecondVariationAlong fixed parameters gradient target u ≤ HL * q := by
      intro u hu
      have huGlobal : u ∈ Icc (-eta) 0 := by
        constructor
        · linarith [hs.2, hu.1]
        · exact hu.2
      have hminus : -u ∈ Icc 0 s := by constructor <;> linarith [hu.1, hu.2]
      have hpoint := hsegment u huGlobal
      have hloss : populationLoss fixed
          (parameterPerturb parameters gradient u) target ≤ 2 * E := by
        simpa only [f, neg_neg] using hcap (-u) hminus
      have hfield := hspatialHessian (parameterPerturb parameters gradient u)
        hpoint hloss gradient
      have hrec := populationLossLineSecondVariationAlong_recenter
        fixed parameters gradient target u 0
      rw [add_zero] at hrec
      rw [← hrec] at hfield
      exact le_trans (le_abs_self _) hfield
    have hTaylor := populationLoss_populationGradientStep_le_of_lineSecondVariation_le
      fixed parameters htarget s (HL * q) hs.1 (by simpa only [q] using hcurvature)
    have hscale : s * HL ≤ 1 := by
      calc
        s * HL ≤ eta * HL := mul_le_mul_of_nonneg_right hs.2 hHL
        _ ≤ 1 := hstable
    have hproduct : 0 ≤ (1 - s * HL) * (s * q) :=
      mul_nonneg (by linarith) (mul_nonneg hs.1 hq)
    have hend : f s ≤ populationLoss fixed parameters target - s * q +
        s ^ 2 * (HL * q) / 2 := by
      simpa only [f, ← parameterPerturb_neg_eq_simultaneousStep, q] using hTaylor
    have hquad : s ^ 2 * (HL * q) ≤ s * q := by nlinarith [hproduct]
    have hsq : 0 ≤ s * q := mul_nonneg hs.1 hq
    linarith
  have hcap := readableShell_continuous_loss_le_two_of_prefix_taylor
    f eta E hE hf hfzero hprefix
  have hnegative : ∀ u ∈ Icc (-eta) 0,
      populationLoss fixed (parameterPerturb parameters gradient u) target ≤ 2 * E := by
    intro u hu
    have hminus : -u ∈ Icc 0 eta := by constructor <;> linarith [hu.1, hu.2]
    simpa only [f, neg_neg] using hcap (-u) hminus
  have hcurvature : ∀ u ∈ Icc (-eta) 0,
      populationLossLineSecondVariationAlong fixed parameters gradient target u ≤ HL * q := by
    intro u hu
    have hpoint := hsegment u hu
    have hfield := hspatialHessian (parameterPerturb parameters gradient u)
      hpoint (hnegative u hu) gradient
    have hrec := populationLossLineSecondVariationAlong_recenter
      fixed parameters gradient target u 0
    rw [add_zero] at hrec
    rw [← hrec] at hfield
    exact le_trans (le_abs_self _) hfield
  have hTaylor := populationLoss_populationGradientStep_le_of_lineSecondVariation_le
    fixed parameters htarget eta (HL * q) heta (by simpa only [q] using hcurvature)
  constructor
  · exact hnegative
  · have hTaylor' : populationLoss fixed (simultaneousStep parameters gradient eta) target ≤
        populationLoss fixed parameters target - eta * q + eta ^ 2 * (HL * q) / 2 := by
      simpa only [q] using hTaylor
    calc
      populationLoss fixed (simultaneousStep parameters gradient eta) target ≤
          populationLoss fixed parameters target - eta * q + eta ^ 2 * (HL * q) / 2 := hTaylor'
      _ = populationLoss fixed parameters target -
          eta * (1 - HL * eta / 2) * q := by ring

/-- Paper Lemma `lem: decay iii` (`Capture from uniform spatial conditions`).

The run is the exact scheduled simultaneous-GD run.  The single spatial
certificate is restricted to the manuscript's radius-and-loss tube; the
candidate margin and first-crossing argument below prove that every complete
update segment is eligible before using its Taylor estimate.  The aggregate
low-filter residual budget is kept in the manuscript's unsplit form. -/
theorem ScheduledMMNNRun.postEntry_captureBy_paperHorizon_of_readableShell
    {n r : ℕ} (run : ScheduledMMNNRun n r) (hn : n ≠ 0)
    (hgradient : ∀ parameters,
      run.parameterGradient parameters =
        populationGradient run.fixed parameters run.target.eval)
    {mu eps E J HL Hf delta : ℝ}
    (chi : ℝ → ℝ) (hcut : TeXSmoothSpectralCutoff chi)
    (hmu : 0 < mu) (heps : 0 < eps) (hthreshold : eps < E)
    (hInfinity : 0 < run.etaInfinity)
    (hKick : run.etaInfinity < run.etaKick)
    (hsmall : run.etaInfinity * ((n : ℝ) * mu) ≤ 1 / 4)
    (hentry : run.postEntryLossTrace 0 = E)
    (hJ : 0 ≤ J) (hHL : 0 ≤ HL) (hHf : 0 ≤ Hf)
    (hstableLoss : 2 * run.etaInfinity * HL ≤ 1)
    (hstableJacobian : 2 * run.etaInfinity * J ^ 2 ≤ 1)
    (hdelta : delta ≤ mu / 8)
    (hmargin : 4 * run.etaInfinity * Real.sqrt E * J ≤
      paperStoppedRadius E eps ((n : ℝ) * mu) / 10)
    (haggregate :
      ‖normalizedTangentSmoothSpectralLowFilter run.fixed
          (run.postEntryTrajectory 0) chi mu
          (residualL2 run.fixed (run.postEntryTrajectory 0)
            run.target.continuous_eval)‖ +
        (32 * delta / mu) * Real.log (2 * E / eps) * Real.sqrt (2 * E) +
          2 * Hf * run.etaInfinity * E ≤ Real.sqrt eps / 8)
    (hspatial : ReadableShellSpatialBounds run.fixed
      (run.postEntryTrajectory 0) run.target.eval
      (paperStoppedRadius E eps ((n : ℝ) * mu)) E J HL Hf delta) :
    HitsBy run.postEntryLossTrace eps
      (paperHorizon E eps (run.etaInfinity * ((n : ℝ) * mu) / 2)) := by
  let center := run.postEntryTrajectory 0
  let nmu : ℝ := (n : ℝ) * mu
  let rho : ℝ := paperStoppedRadius E eps nmu
  let N : ℕ := paperHorizon E eps (run.etaInfinity * nmu / 2)
  have hnreal : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hnmu : 0 < nmu := by dsimp [nmu]; positivity
  have hmuPositive : 0 < (n : ℝ) * mu := mul_pos hnreal hmu
  have hE : 0 < E := lt_trans heps hthreshold
  have hlog : 1 / 2 ≤ Real.log (2 * E / eps) := by
    calc
      (1 / 2 : ℝ) ≤ Real.log 2 := by
        have hlog2 := Real.log_two_gt_d9
        norm_num at hlog2 ⊢
        linarith
      _ ≤ Real.log (2 * E / eps) := by
        apply Real.log_le_log (by norm_num)
        apply (le_div_iff₀ heps).2
        nlinarith
  have hrho : 0 ≤ rho := by
    simpa [rho, nmu] using paperStoppedRadius_nonneg E eps ((n : ℝ) * mu)
  have hentryLe : run.postEntryLossTrace 0 ≤ E := by rw [hentry]
  have hcenterLoss : populationLoss run.fixed center run.target.eval ≤ 2 * E := by
    change run.postEntryLossTrace 0 ≤ 2 * E
    rw [hentry]
    linarith
  have hcenterDistance : trainableEuclideanDistance center center ≤ rho := by
    simpa only [trainableEuclideanDistance, dist_self] using hrho
  have hdeltaNonneg : 0 ≤ delta := by
    have h := hspatial.kernelMovement center hcenterDistance hcenterLoss
    simpa [center] using h
  have hcenterJacobian :
      NetworkJacobianEnergyBound run.fixed center J :=
    hspatial.jacobianEnergy center hcenterDistance hcenterLoss
  have hJpositive := positive_of_networkJacobianEnergyBound
    run.fixed center hJ hcenterJacobian
  have hpathBudget := manuscript_strict_candidate_radius_budget hE hInfinity hnmu
    hsmall hlog
  have hrate : run.etaInfinity * nmu / 2 ≤ 1 := by
    dsimp [nmu]
    nlinarith [hsmall]
  have hN : N = paperHorizon (run.postEntryLossTrace 0) eps
      (run.etaInfinity * nmu / 2) := by
    simp [N, hentry]

  have hstepLocal : ∀ t < N,
      trainableEuclideanDistance center (run.postEntryTrajectory t) ≤ 3 * rho / 4 →
      run.postEntryLossTrace t ≤ E →
      trainableEuclideanDistance (run.postEntryTrajectory t)
        (run.postEntryTrajectory (t + 1)) ≤ rho / 10 := by
    intro t ht haccepted hloss
    let p := run.postEntryTrajectory t
    have hpRadius : trainableEuclideanDistance center p ≤ rho := by
      dsimp [p]
      nlinarith [haccepted, hrho]
    have hpLoss : populationLoss run.fixed p run.target.eval ≤ 2 * E := by
      change run.postEntryLossTrace t ≤ 2 * E
      exact hloss.trans (by linarith)
    have hjac := hspatial.jacobianEnergy p hpRadius hpLoss
    have hgrad : trainableNormSq (run.parameterGradient p) ≤ 2 * J ^ 2 * E := by
      rw [hgradient p]
      have hbase := trainableNormSq_populationGradient_le_two_mul_jacobianEnergyBound_mul_loss
        run.fixed p run.target.continuous_eval J hJpositive hjac
      exact hbase.trans (mul_le_mul_of_nonneg_left hloss (by positivity))
    have hmarginSq : 4 * run.etaInfinity ^ 2 * (2 * J ^ 2 * E) ≤ (rho / 10) ^ 2 := by
      have hLnonneg : 0 ≤ 4 * run.etaInfinity * Real.sqrt E * J := by positivity
      have hRnonneg : 0 ≤ rho / 10 := by positivity
      have hsquare : (4 * run.etaInfinity * Real.sqrt E * J) ^ 2 ≤ (rho / 10) ^ 2 :=
        (sq_le_sq₀ hLnonneg hRnonneg).2 hmargin
      have hsqrt : Real.sqrt E ^ 2 = E := Real.sq_sqrt hE.le
      have hnonneg : 0 ≤ run.etaInfinity ^ 2 * J ^ 2 * E := by positivity
      have hidentity : (4 * run.etaInfinity * Real.sqrt E * J) ^ 2 =
          16 * run.etaInfinity ^ 2 * J ^ 2 * E := by
        calc
          _ = 16 * run.etaInfinity ^ 2 * J ^ 2 * Real.sqrt E ^ 2 := by ring
          _ = 16 * run.etaInfinity ^ 2 * J ^ 2 * E := by rw [hsqrt]
      rw [hidentity] at hsquare
      nlinarith [hsquare, hnonneg]
    exact run.postEntry_stepDistance_le_of_gradientNormSq_margin t
      (2 * J ^ 2 * E) (rho / 10) hInfinity hKick hgrad hmarginSq (by positivity)

  have hcandidateDistance (t : ℕ) (ht : t < N)
      (haccepted : trainableEuclideanDistance center (run.postEntryTrajectory t) ≤ 3 * rho / 4)
      (hloss : run.postEntryLossTrace t ≤ E) (s : ℝ) (hs : 0 ≤ s) (hsone : s ≤ 1) :
      trainableEuclideanDistance center (run.postEntryCandidateSegment t s) ≤ rho := by
    exact run.postEntryCandidateSegment_center_distance_le t s (3 * rho / 4) (rho / 10) rho
      (by positivity) hs hsone haccepted
      (hstepLocal t ht haccepted hloss) (by nlinarith [hrho])

  have hfirstExitAt (t : ℕ) (ht : t < N)
      (haccepted : trainableEuclideanDistance center (run.postEntryTrajectory t) ≤ 3 * rho / 4)
      (hloss : run.postEntryLossTrace t ≤ E) :
      (∀ u ∈ Icc (-learningRate run.etaKick run.etaInfinity (t + 1)) 0,
        populationLoss run.fixed
          (parameterPerturb (run.postEntryTrajectory t)
            (populationGradient run.fixed (run.postEntryTrajectory t) run.target.eval) u)
          run.target.eval ≤ 2 * E) ∧
      populationLoss run.fixed (run.postEntryTrajectory (t + 1)) run.target.eval ≤
        run.postEntryLossTrace t -
          learningRate run.etaKick run.etaInfinity (t + 1) *
            (1 - HL * learningRate run.etaKick run.etaInfinity (t + 1) / 2) *
              trainableNormSq (run.parameterGradient (run.postEntryTrajectory t)) := by
    let p := run.postEntryTrajectory t
    let gradient := populationGradient run.fixed p run.target.eval
    let eta := learningRate run.etaKick run.etaInfinity (t + 1)
    have hpRadius : trainableEuclideanDistance center p ≤ rho := by
      dsimp [p]
      nlinarith [haccepted, hrho]
    have hpLoss : populationLoss run.fixed p run.target.eval ≤ E := by
      change run.postEntryLossTrace t ≤ E at hloss
      exact hloss
    have hetaBounds := learningRate_postEntry_bounds
      (Nat.succ_le_succ (Nat.zero_le t)) hInfinity hKick
    have hetaPos : 0 < eta := by
      dsimp [eta]
      exact lt_trans hInfinity (etaInfinity_lt_learningRate hInfinity hKick)
    have hsegment : ∀ u ∈ Icc (-eta) 0,
        trainableEuclideanDistance center (parameterPerturb p gradient u) ≤ rho := by
      intro u hu
      let s := -u / eta
      have hs : 0 ≤ s := by
        dsimp [s]
        exact div_nonneg (by linarith [hu.2]) hetaPos.le
      have hsone : s ≤ 1 := by
        dsimp [s]
        have hnum : -u ≤ eta := by linarith [hu.1]
        exact (div_le_one hetaPos).2 hnum
      have hsame : parameterPerturb p gradient u = run.postEntryCandidateSegment t s := by
        unfold ScheduledMMNNRun.postEntryCandidateSegment
        rw [hgradient p, trainableCandidateSegment_eq_parameterPerturb]
        congr 1
        dsimp [s]
        field_simp [ne_of_gt hetaPos] <;> ring
      rw [hsame]
      exact hcandidateDistance t ht haccepted hloss s hs hsone
    have hfirst := populationLoss_gradientStep_candidateTaylor_of_readableShell_firstExit
      run.fixed center p run.target.continuous_eval rho E eta HL hE hetaPos.le hHL
      hpLoss hsegment
      (fun q hqRadius hqLoss direction =>
        hspatial.lossHessian q hqRadius hqLoss direction)
      (by
        calc
          eta * HL ≤ 2 * run.etaInfinity * HL :=
            mul_le_mul_of_nonneg_right hetaBounds.2.le hHL
          _ ≤ 1 := hstableLoss)
    constructor
    · exact hfirst.1
    · rw [run.postEntry_step_eq t, hgradient p]
      have htrace : run.postEntryLossTrace t =
          populationLoss run.fixed p run.target.eval := by rfl
      rw [htrace]
      simpa [p, eta] using hfirst.2

  have hlocalDescent : ∀ t < N,
      trainableEuclideanDistance center (run.postEntryTrajectory t) ≤ 3 * rho / 4 →
      run.postEntryLossTrace t ≤ E →
      run.postEntryLossTrace (t + 1) ≤ run.postEntryLossTrace t -
        learningRate run.etaKick run.etaInfinity (t + 1) / 2 *
          trainableNormSq (run.parameterGradient (run.postEntryTrajectory t)) := by
    intro t ht haccepted hloss
    have hsegment : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
        trainableEuclideanDistance center (run.postEntryCandidateSegment t s) ≤ rho := by
      intro s hs hsone
      exact hcandidateDistance t ht haccepted hloss s hs hsone
    have hTaylor : (∀ s : ℝ, 0 ≤ s → s ≤ 1 →
        trainableEuclideanDistance center (run.postEntryCandidateSegment t s) ≤ rho) →
        populationLoss run.fixed (run.postEntryCandidateSegment t 1) run.target.eval ≤
          run.postEntryLossTrace t -
            learningRate run.etaKick run.etaInfinity (t + 1) *
              (1 - HL * learningRate run.etaKick run.etaInfinity (t + 1) / 2) *
                trainableNormSq (run.parameterGradient (run.postEntryTrajectory t)) := by
      intro _
      have hfirst := hfirstExitAt t ht haccepted hloss
      rw [run.postEntryCandidateSegment_one t]
      exact hfirst.2
    exact run.postEntry_halfDescent_of_candidateTaylor t HL rho hHL hInfinity hKick
      hstableLoss hsegment hTaylor

  have hregion := run.postEntry_stoppedRegion_of_local_halfDescent N E (3 * rho / 4)
    (by positivity) hInfinity hKick hentryLe hpathBudget hlocalDescent

  have hstepNorm : ∀ m < N,
      learningRate run.etaKick run.etaInfinity (m + 1) *
        ‖populationL2TangentOperator run.fixed (run.postEntryTrajectory m)‖ ≤ 2 := by
    intro m hm
    have hacc := hregion m (Nat.le_of_lt hm)
    have hpRadius : trainableEuclideanDistance center (run.postEntryTrajectory m) ≤ rho := by
      calc
        _ ≤ 3 * rho / 4 := hacc.1
        _ ≤ rho := by nlinarith [hrho]
    have hpLoss : populationLoss run.fixed (run.postEntryTrajectory m) run.target.eval ≤ 2 * E := by
      change run.postEntryLossTrace m ≤ 2 * E
      exact hacc.2.trans (by nlinarith [hE])
    have hjac := hspatial.jacobianEnergy (run.postEntryTrajectory m) hpRadius hpLoss
    have hoperator := norm_populationL2TangentOperator_le_sq_of_jacobianEnergyBound
      run.fixed (run.postEntryTrajectory m) hn hjac
    have hrateUpper := (learningRate_postEntry_bounds
      (Nat.succ_le_succ (Nat.zero_le m)) hInfinity hKick).2.le
    calc
      _ ≤ (2 * run.etaInfinity) *
          ‖populationL2TangentOperator run.fixed (run.postEntryTrajectory m)‖ :=
        mul_le_mul_of_nonneg_right hrateUpper (norm_nonneg _)
      _ ≤ 2 * run.etaInfinity * J ^ 2 := by
        exact mul_le_mul_of_nonneg_left hoperator (by positivity)
      _ ≤ 1 := hstableJacobian
      _ ≤ 2 := by norm_num

  have hmove : ∀ m ≤ N,
      ‖normalizedL2TangentOperator run.fixed (run.postEntryTrajectory m) -
        normalizedL2TangentOperator run.fixed center‖ ≤ delta := by
    intro m hm
    have hacc := hregion m hm
    have hpRadius : trainableEuclideanDistance center (run.postEntryTrajectory m) ≤ rho := by
      nlinarith [hacc.1, hrho]
    have hpLoss : populationLoss run.fixed (run.postEntryTrajectory m) run.target.eval ≤ 2 * E := by
      change run.postEntryLossTrace m ≤ 2 * E
      exact hacc.2.trans (by linarith)
    exact hspatial.kernelMovement _ hpRadius hpLoss

  have hsecond : ∀ m < N, ∀ x t, t ∈ Icc (0 : ℝ) 1 →
      |networkSecondVariationAlong run.fixed (run.postEntryTrajectory m)
        (populationGradient run.fixed (run.postEntryTrajectory m) run.target.eval)
        (-learningRate run.etaKick run.etaInfinity (m + 1) * t) x| ≤
          Hf * trainableNormSq
            (populationGradient run.fixed (run.postEntryTrajectory m) run.target.eval) := by
    intro m hm x t ht
    have hacc := hregion m (Nat.le_of_lt hm)
    have hfirst := hfirstExitAt m hm hacc.1 hacc.2
    have hsegDistance := hcandidateDistance m hm hacc.1 hacc.2 t ht.1 ht.2
    have hpointLoss : populationLoss run.fixed (run.postEntryCandidateSegment m t)
        run.target.eval ≤ 2 * E := by
      have heta := learningRate_postEntry_bounds
        (Nat.succ_le_succ (Nat.zero_le m)) hInfinity hKick
      have hu : -learningRate run.etaKick run.etaInfinity (m + 1) * t ∈
          Icc (-learningRate run.etaKick run.etaInfinity (m + 1)) 0 := by
        constructor <;> nlinarith [ht.1, ht.2, heta.1.le]
      have hcap := hfirst.1 _ hu
      have hparam : run.postEntryCandidateSegment m t =
          parameterPerturb (run.postEntryTrajectory m)
            (populationGradient run.fixed (run.postEntryTrajectory m) run.target.eval)
            (-learningRate run.etaKick run.etaInfinity (m + 1) * t) := by
        unfold ScheduledMMNNRun.postEntryCandidateSegment
        rw [hgradient, trainableCandidateSegment_eq_parameterPerturb]
        congr 1
        ring
      rw [hparam]
      exact hcap
    have hparam : run.postEntryCandidateSegment m t =
        parameterPerturb (run.postEntryTrajectory m)
          (populationGradient run.fixed (run.postEntryTrajectory m) run.target.eval)
          (-learningRate run.etaKick run.etaInfinity (m + 1) * t) := by
      unfold ScheduledMMNNRun.postEntryCandidateSegment
      rw [hgradient, trainableCandidateSegment_eq_parameterPerturb]
      congr 1
      ring
    have hnetwork := hspatial.networkHessian (run.postEntryCandidateSegment m t)
      hsegDistance hpointLoss
      (populationGradient run.fixed (run.postEntryTrajectory m) run.target.eval) x
    have hrec := networkSecondVariationAlong_recenter run.fixed
      (run.postEntryTrajectory m)
      (populationGradient run.fixed (run.postEntryTrajectory m) run.target.eval)
      (-learningRate run.etaKick run.etaInfinity (m + 1) * t) 0 x
    rw [add_zero] at hrec
    rw [hparam] at hnetwork
    rw [← hrec] at hnetwork
    exact hnetwork

  have hlow : ∀ m ≤ N,
      ‖normalizedTangentSmoothSpectralLowFilter run.fixed center chi mu
        (residualL2 run.fixed (run.postEntryTrajectory m) run.target.continuous_eval)‖ ≤
          Real.sqrt eps / 8 := by
    intro m hm
    have hbase := run.smoothSpectralLowFilter_residual_localPrefixBudget
      hn hgradient chi hcut hmu hInfinity hKick m E Hf delta hHf
      hdeltaNonneg
      (fun t ht => by
        simpa only [simultaneousGDTangentOperator] using
          hstepNorm t (Nat.lt_of_lt_of_le ht hm))
      (fun t ht => hsecond t (Nat.lt_of_lt_of_le ht hm))
      (fun t ht => hmove t (Nat.le_trans ht.le hm)) hentryLe
      (fun t ht => hlocalDescent t (Nat.lt_of_lt_of_le ht hm)
        (hregion t (Nat.le_trans ht.le hm)).1
        (hregion t (Nat.le_trans ht.le hm)).2)
    have hlogCeil : (N : ℝ) < 4 / (run.etaInfinity * nmu) *
        Real.log (2 * E / eps) + 1 := by
      have hsource : 0 ≤ (4 / (run.etaInfinity * nmu)) *
          Real.log (2 * E / eps) := by positivity
      have hceil := Nat.ceil_lt_add_one hsource
      have hrewrite : (2 / (run.etaInfinity * nmu / 2)) *
          Real.log (2 * E / eps) =
          (4 / (run.etaInfinity * nmu)) * Real.log (2 * E / eps) := by
        field_simp
        ring
      dsimp [N, paperHorizon]
      rw [hrewrite]
      exact hceil
    have hdrift : 4 * ((n : ℝ) * delta) * (m : ℝ) * run.etaInfinity *
          Real.sqrt (2 * E) ≤
        (32 * delta / mu) * Real.log (2 * E / eps) * Real.sqrt (2 * E) := by
      have hcoeff : 0 ≤ 4 * ((n : ℝ) * delta) * run.etaInfinity * Real.sqrt (2 * E) := by
        positivity
      have hmN : (m : ℝ) ≤ N := by exact_mod_cast hm
      have hlinear : 4 * ((n : ℝ) * delta) * (m : ℝ) * run.etaInfinity ≤
          (32 * delta / mu) * Real.log (2 * E / eps) := by
        let coeff := 4 * ((n : ℝ) * delta) * run.etaInfinity
        have hcoeff' : 0 ≤ coeff := by dsimp [coeff]; positivity
        have hleft : 4 * ((n : ℝ) * delta) * (m : ℝ) * run.etaInfinity ≤
            4 * ((n : ℝ) * delta) * (N : ℝ) * run.etaInfinity := by
          calc
            4 * ((n : ℝ) * delta) * (m : ℝ) * run.etaInfinity =
                coeff * m := by dsimp [coeff]; ring
            _ ≤ coeff * N := mul_le_mul_of_nonneg_left hmN hcoeff'
            _ = 4 * ((n : ℝ) * delta) * (N : ℝ) * run.etaInfinity := by
              dsimp [coeff]
              ring
        have hscale : coeff *
            (4 / (run.etaInfinity * nmu) * Real.log (2 * E / eps) + 1) ≤
            (32 * delta / mu) * Real.log (2 * E / eps) := by
          have hsmall' : run.etaInfinity * nmu ≤ 1 / 4 := hsmall
          have hcalc :
              coeff * (4 / (run.etaInfinity * nmu) * Real.log (2 * E / eps) + 1) =
              (16 * delta / mu) * Real.log (2 * E / eps) +
                4 * ((n : ℝ) * delta) * run.etaInfinity := by
            dsimp [nmu] at *
            dsimp [coeff]
            field_simp
            ring
          rw [hcalc]
          have hround : 4 * ((n : ℝ) * delta) * run.etaInfinity ≤ delta / mu := by
            apply (le_div_iff₀ hmu).2
            have hmul := mul_le_mul_of_nonneg_left hsmall'
              (show 0 ≤ 4 * delta by positivity)
            calc
              4 * ((n : ℝ) * delta) * run.etaInfinity * mu =
                  (4 * delta) * (run.etaInfinity * nmu) := by
                    dsimp [nmu]
                    ring
              _ ≤ (4 * delta) * (1 / 4) := hmul
              _ = delta := by ring
          have hquotient : 0 ≤ delta / mu := div_nonneg hdeltaNonneg hmu.le
          have hfactor : 1 ≤ 16 * Real.log (2 * E / eps) := by
            nlinarith [hlog]
          have hquotientLog : delta / mu ≤
              16 * (delta / mu) * Real.log (2 * E / eps) := by
            calc
              delta / mu = (delta / mu) * 1 := by ring
              _ ≤ (delta / mu) * (16 * Real.log (2 * E / eps)) :=
                mul_le_mul_of_nonneg_left hfactor hquotient
              _ = 16 * (delta / mu) * Real.log (2 * E / eps) := by ring
          calc
            16 * delta / mu * Real.log (2 * E / eps) +
                4 * ((n : ℝ) * delta) * run.etaInfinity ≤
                16 * delta / mu * Real.log (2 * E / eps) + delta / mu :=
              add_le_add (le_refl _) hround
            _ ≤ 16 * delta / mu * Real.log (2 * E / eps) +
                16 * (delta / mu) * Real.log (2 * E / eps) :=
              add_le_add (le_refl _) hquotientLog
            _ = 32 * delta / mu * Real.log (2 * E / eps) := by ring
        calc
          _ ≤ coeff * N := by
            convert hleft using 1 <;> ring
          _ ≤ coeff * (4 / (run.etaInfinity * nmu) * Real.log (2 * E / eps) + 1) :=
            mul_le_mul_of_nonneg_left hlogCeil.le hcoeff'
          _ ≤ (32 * delta / mu) * Real.log (2 * E / eps) := hscale
      calc
        4 * ((n : ℝ) * delta) * (m : ℝ) * run.etaInfinity * Real.sqrt (2 * E) =
            (4 * ((n : ℝ) * delta) * (m : ℝ) * run.etaInfinity) *
              Real.sqrt (2 * E) := by ring
        _ ≤ ((32 * delta / mu) * Real.log (2 * E / eps)) * Real.sqrt (2 * E) :=
          mul_le_mul_of_nonneg_right hlinear (Real.sqrt_nonneg _)
        _ = (32 * delta / mu) * Real.log (2 * E / eps) * Real.sqrt (2 * E) := by ring
    have hbaseBudget :
        ‖normalizedTangentSmoothSpectralLowFilter run.fixed center chi mu
          (residualL2 run.fixed center run.target.continuous_eval)‖ +
        4 * ((n : ℝ) * delta) * (m : ℝ) * run.etaInfinity * Real.sqrt (2 * E) +
          2 * Hf * run.etaInfinity * E ≤ Real.sqrt eps / 8 := by
      calc
        _ ≤ ‖normalizedTangentSmoothSpectralLowFilter run.fixed center chi mu
              (residualL2 run.fixed center run.target.continuous_eval)‖ +
            (32 * delta / mu) * Real.log (2 * E / eps) * Real.sqrt (2 * E) +
              2 * Hf * run.etaInfinity * E := by
          nlinarith [hdrift]
        _ ≤ Real.sqrt eps / 8 := haggregate
    calc
      _ ≤ ‖normalizedTangentSmoothSpectralLowFilter run.fixed center chi mu
            (residualL2 run.fixed center run.target.continuous_eval)‖ +
          4 * ((n : ℝ) * delta) * (m : ℝ) * run.etaInfinity * Real.sqrt (2 * E) +
            2 * Hf * run.etaInfinity * E := by
        simpa only [normalizedTangentSmoothSpectralLowFilterCLM_apply,
          simultaneousGDResidualL2] using hbase
      _ ≤ Real.sqrt eps / 8 := hbaseBudget

  have hmovePL : ∀ m ≤ N,
      ‖normalizedL2TangentOperator run.fixed (run.postEntryTrajectory m) -
        normalizedL2TangentOperator run.fixed center‖ ≤ mu / 8 := by
    intro m hm
    calc
      _ ≤ delta := hmove m hm
      _ ≤ mu / 8 := hdelta
  have hchoice := run.capture_or_populationGradient_pl_of_smoothLowFilterPrefix
    hn hgradient hmu heps.le chi hcut N hmovePL hlow
  simpa only [hentry] using
    (run.postEntry_captureBy_paperHorizon_of_captureOrPL
      hn hmu heps hInfinity hKick hrate N hN
      (fun t ht => hlocalDescent t ht
        (hregion t (Nat.le_of_lt ht)).1 (hregion t (Nat.le_of_lt ht)).2)
        hchoice)

#print axioms ScheduledMMNNRun.postEntry_captureBy_paperHorizon_of_readableShell
