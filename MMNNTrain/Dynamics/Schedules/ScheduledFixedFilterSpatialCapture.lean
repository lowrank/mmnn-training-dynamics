import MMNNTrain.Dynamics.Schedules.ScheduledFixedFilterSpatialLocalHorizon
import MMNNTrain.Dynamics.Schedules.ScheduledFixedFilterCaptureOrPLPrefix
import MMNNTrain.Model.Calculus.PopulationLossTrainableBallInitializedStepMargin
import MMNNTrain.Model.Calculus.PopulationLossLineTaylorDescent
import MMNNTrain.Dynamics.Descent.CandidateRadiusBudget
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickMatrixFieldBallHiddenTransport
import MMNNTrain.Paper.RegularityBall
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
## Mathematical correspondence

Role: Deterministic spatial-capture proof.
Mathematical content: Readable-shell spatial estimates imply candidate-step descent and capture,
including a least hit and geometric loss decay.
Lean entry: `ScheduledMMNNRun.firstHit_geometric_of_readableShell`.
Manuscript references (secondary): `lem: decay iii`, `thm: post entry closure`.
A supporting module is not by itself a proof of the full referenced paper statement.
-/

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

/-- A ballwise Jacobian/network-Hessian certificate supplies all geometric
fields of the readable-shell package except the independent tangent-operator
movement estimate. The loss-Hessian field is derived in its absolute form,
so callers provide only the actual network regularity and kernel movement. -/
theorem readableShellSpatialBounds_of_regularityBall_and_kernelMovement
    {n r : ℕ} (fixed : FixedParameters n r)
    (center : TrainableParameters n r) {target : ℝ → ℝ}
    (htarget : Continuous target) (radius E J Hf delta : ℝ)
    (hE : 0 ≤ E) (hJ : 0 ≤ J) (hHf : 0 ≤ Hf)
    (hregularity : NetworkRegularityOnTrainableBall fixed center radius J Hf)
    (hkernel : ∀ p,
      trainableEuclideanDistance center p ≤ radius →
      populationLoss fixed p target ≤ 2 * E →
      ‖normalizedL2TangentOperator fixed p -
        normalizedL2TangentOperator fixed center‖ ≤ delta) :
    ReadableShellSpatialBounds fixed center target radius E J
      (populationLossDirectionalRegularityBound E J Hf) Hf delta := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp _
    exact (hregularity p hp).1
  · intro p hp hloss direction
    have hreg := hregularity p hp
    have hfirstEnergy :
        ∫ x, networkFirstVariationAlong fixed p direction 0 x ^ 2
          ∂normalizedIntervalMeasure ≤ J ^ 2 * trainableNormSq direction := by
      simpa only [networkFirstVariationAlong_zero, populationNormSq] using
        hreg.1 direction
    have hsecond : ∀ x,
        |networkSecondVariationAlong fixed p direction 0 x| ≤
          Hf * trainableNormSq direction := hreg.2 direction
    simpa only [populationLossDirectionalRegularityBound, parameterPerturb_zero] using
      abs_populationLossLineSecondVariationAlong_le_of_jacobianEnergy_networkHessian
        fixed p direction htarget 0 E J Hf hE hJ hHf
        (by simpa only [parameterPerturb_zero] using hloss)
        hfirstEnergy hsecond
  · intro p hp _
    exact (hregularity p hp).2
  · exact hkernel

/-- The scheduled matrix-field event supplies the tangent-kernel component of
the readable-shell package.  Its only additional scalar input is the paper's
kernel-motion budget at the explicit ball envelope.  The Jacobian and
network-Hessian certificate can be instantiated from the existing scheduled
regularity-ball theorem, so callers need not assume a free kernel movement
estimate. -/
theorem readableShellSpatialBounds_of_scheduledKernelTransport
    (target : RealTrigPolynomial) {n d L netN : ℕ} (rankScale D : ℝ)
    (B A W H coreRadius step epsilonNet scoreRadius residualFloor sourceRadius
      etaKick etaInfinity ballRadius E J Hf delta : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH0 : 0 ≤ H)
    (hetaKick : 0 ≤ etaKick) (hballRadius : 0 ≤ ballRadius)
    (hn : 40 ≤ n)
    (hBcap : B ≤ 2) (hAcap : A ≤ 2) (hWcap : W ≤ 2)
    (hHcap : H ≤ 2)
    (hrank : (logarithmicHiddenRank rankScale n : ℝ) ≤ 2 * (n : ℝ))
    (htargetCoeff : target.coefficientSum ≤ (n : ℝ))
    (hetaKickCap : etaKick ≤ 1) (hballRadiusCap : ballRadius ≤ (n : ℝ))
    (hE : 0 ≤ E) (hJ : 0 ≤ J) (hHf : 0 ≤ Hf)
    (sample : InitializationCoordinate n (logarithmicHiddenRank rankScale n) → ℝ)
    (hcore : sample ∈ target.initializationPostKickAnalyticCurveNetCoreGoodEvent
      n (logarithmicHiddenRank rankScale n) d L netN B A W H coreRadius step
      epsilonNet scoreRadius residualFloor sourceRadius)
    (hgood : sample ∈ initializationPostKickRegularityBallScheduledGoodEvent
      rankScale D n)
    (hregularity : NetworkRegularityOnTrainableBall
      (decodeInitialization sample).1
      ((initializedPopulationGradientRun target etaKick etaInfinity sample).postEntryTrajectory 0)
      ballRadius J Hf)
    (hmoveBudget :
      let r := logarithmicHiddenRank rankScale n
      let kickRadius := etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W)
      let rowCap := 2 * (n : ℝ) / (r : ℝ)
      let amplitudeCap := initializedPostEntryBallAmplitudeEnergy kickRadius ballRadius
      let amplitudeKickCap := Real.sqrt ((2 * (n : ℝ) / (r : ℝ) ^ 2) *
        (2 * kickRadius ^ 2))
      let Tfirst := postKickFirstFieldGaussianGridThreshold n D
      let Tmatrix := postKickMatrixFieldGaussianGridThreshold n r D
      let Hfield := 1 / (n : ℝ)
      let dρ := 2 * Real.sqrt ((n : ℝ) / (r : ℝ)) * ballRadius
      let Lρ := Real.sqrt (2 * ((Tfirst + Hfield) ^ 2 + rowCap * amplitudeCap))
      let Uρ := Real.sqrt rowCap * ballRadius +
        (Tmatrix + Hfield + amplitudeKickCap) *
          Real.sqrt (2 * ((n : ℝ) + 1) * ballRadius ^ 2)
      8 * dρ + 4 * Uρ * (2 * Lρ + Uρ) ≤ delta) :
    ReadableShellSpatialBounds (decodeInitialization sample).1
      ((initializedPopulationGradientRun target etaKick etaInfinity sample).postEntryTrajectory 0)
      target.eval ballRadius E J (populationLossDirectionalRegularityBound E J Hf) Hf delta := by
  let r := logarithmicHiddenRank rankScale n
  let fixed := (decodeInitialization sample).1
  let center := (initializedPopulationGradientRun target etaKick etaInfinity sample).postEntryTrajectory 0
  let kickRadius := etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W)
  let rowCap := 2 * (n : ℝ) / (r : ℝ)
  let amplitudeCap := initializedPostEntryBallAmplitudeEnergy kickRadius ballRadius
  let amplitudeKickCap := Real.sqrt ((2 * (n : ℝ) / (r : ℝ) ^ 2) * (2 * kickRadius ^ 2))
  let Tfirst := postKickFirstFieldGaussianGridThreshold n D
  let Tmatrix := postKickMatrixFieldGaussianGridThreshold n r D
  let Hfield := 1 / (n : ℝ)
  let dρ := 2 * Real.sqrt ((n : ℝ) / (r : ℝ)) * ballRadius
  let Lρ := Real.sqrt (2 * ((Tfirst + Hfield) ^ 2 + rowCap * amplitudeCap))
  let Uρ := Real.sqrt rowCap * ballRadius +
    (Tmatrix + Hfield + amplitudeKickCap) * Real.sqrt (2 * ((n : ℝ) + 1) * ballRadius ^ 2)
  let uρ := fun parameters : TrainableParameters n r ↦
    Real.sqrt rowCap * Real.sqrt (∑ k,
      (parameters.outputAmplitude k - center.outputAmplitude k) ^ 2) +
      (Tmatrix + Hfield + amplitudeKickCap) *
        Real.sqrt (2 * ((n : ℝ) + 1) * ballRadius ^ 2)
  have hnReal : 0 < (n : ℝ) := by
    exact_mod_cast (show 0 < n by omega)
  have hr : 0 < r := by
    have hnreal40 : (40 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    unfold r logarithmicHiddenRank
    exact Nat.ceil_pos.2 (Real.rpow_pos_of_pos hlog rankScale)
  have hrReal : 0 < (r : ℝ) := by exact_mod_cast hr
  have hrowCap : 0 ≤ rowCap := by dsimp [rowCap]; positivity
  have hTmatrix : 0 ≤ Tmatrix := by
    dsimp [Tmatrix]
    exact postKickMatrixFieldGaussianGridThreshold_nonneg n r D
  have hHfield : 0 ≤ Hfield := by dsimp [Hfield]; positivity
  have hAmplitudeKick : 0 ≤ amplitudeKickCap := by
    dsimp [amplitudeKickCap]
    positivity
  have hU : 0 ≤ Uρ := by
    dsimp [Uρ]
    apply add_nonneg
    · exact mul_nonneg (Real.sqrt_nonneg _) hballRadius
    · exact mul_nonneg (add_nonneg (add_nonneg hTmatrix hHfield) hAmplitudeKick)
        (Real.sqrt_nonneg _)
  have hL : 0 ≤ Lρ := by dsimp [Lρ]; positivity
  change 8 * dρ + 4 * Uρ * (2 * Lρ + Uρ) ≤ delta at hmoveBudget
  have hregularity' :
      NetworkRegularityOnTrainableBall fixed center ballRadius J Hf := hregularity
  have hkernel : ∀ p,
      trainableEuclideanDistance center p ≤ ballRadius →
      populationLoss fixed p target.eval ≤ 2 * E →
      ‖normalizedL2TangentOperator fixed p -
        normalizedL2TangentOperator fixed center‖ ≤ delta := by
    intro p hp _
    have hmove := initializedPostEntry_kernelMovement_le_of_scheduledRegularityBallEvent
      target rankScale D B A W H coreRadius step epsilonNet scoreRadius residualFloor
      sourceRadius etaKick etaInfinity ballRadius hB hA hW hH0 hetaKick hballRadius hn
      hBcap hAcap hWcap hHcap hrank htargetCoeff hetaKickCap hballRadiusCap
      sample hcore hgood p hp
    have hAmpSq :
        (∑ k, (p.outputAmplitude k - center.outputAmplitude k) ^ 2) ≤
          trainableDistanceSq center p := by
      unfold trainableDistanceSq
      have hBias : 0 ≤ (p.outputBias - center.outputBias) ^ 2 := sq_nonneg _
      have hHiddenBias : 0 ≤ ∑ i,
          (p.hiddenBias i - center.hiddenBias i) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hHiddenWeight : 0 ≤ ∑ i, ∑ j,
          (p.hiddenWeight i j - center.hiddenWeight i j) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
    have hdistSqrt : Real.sqrt (trainableDistanceSq center p) ≤ ballRadius := by
      rw [← trainableEuclideanDistance_eq_sqrt_trainableDistanceSq]
      exact hp
    have hAmpNorm :
        Real.sqrt (∑ k, (p.outputAmplitude k - center.outputAmplitude k) ^ 2) ≤
          ballRadius := by
      calc
        _ ≤ Real.sqrt (trainableDistanceSq center p) := Real.sqrt_le_sqrt hAmpSq
        _ ≤ ballRadius := hdistSqrt
    have hu : uρ p ≤ Uρ := by
      dsimp [uρ]
      exact add_le_add
        (mul_le_mul_of_nonneg_left hAmpNorm (Real.sqrt_nonneg _)) le_rfl
    have hu0 : 0 ≤ uρ p := by
      dsimp [uρ]
      positivity
    have hfactor : 0 ≤ 2 * Lρ + Uρ + uρ p := by positivity
    have hproduct : uρ p * (2 * Lρ + uρ p) ≤ Uρ * (2 * Lρ + Uρ) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hu) hfactor]
    have hmove' :
        ‖normalizedL2TangentOperator fixed p -
          normalizedL2TangentOperator fixed center‖ ≤
            8 * dρ + 4 * uρ p * (2 * Lρ + uρ p) := by
      simpa only [dρ, Lρ, rowCap, amplitudeCap, kickRadius, Tfirst, Tmatrix,
        Hfield, amplitudeKickCap, uρ] using hmove
    exact hmove'.trans (by nlinarith [hproduct, hmoveBudget])
  exact readableShellSpatialBounds_of_regularityBall_and_kernelMovement
    fixed center target.continuous_eval ballRadius E J Hf delta hE hJ hHf
    hregularity' hkernel

/-- The scheduled Jacobian envelope supplied by the regularity-ball event. -/
def scheduledPostEntryJacobianEnvelope (target : RealTrigPolynomial) (n r : ℕ)
    (D B A W etaKick ballRadius : ℝ) : ℝ :=
  Real.sqrt (1 + (n : ℝ) + ((n : ℝ) + 1) *
    (2 * ((postKickFirstFieldGaussianGridThreshold n D + 1 / (n : ℝ)) ^ 2 +
      (n : ℝ) * initializedPostEntryBallAmplitudeEnergy
        (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W)) ballRadius)))

/-- The scheduled pointwise-network-Hessian envelope supplied by the
regularity-ball event. -/
def scheduledPostEntryNetworkHessianEnvelope (target : RealTrigPolynomial) (n r : ℕ)
    (D B A W etaKick ballRadius : ℝ) : ℝ :=
  2 * Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) + ((n : ℝ) + 1) *
    (postKickMatrixFieldGaussianGridThreshold n r D + 1 / (n : ℝ) +
      Real.sqrt ((2 * (n : ℝ) / (r : ℝ) ^ 2) *
        initializedPostEntryBallAmplitudeEnergy
          (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W)) ballRadius))

/-- The uniform ball envelope for the scheduled normalized tangent-kernel
motion estimate.  The amplitude-block displacement is charged by the ball
radius, rather than by a coordinatewise `√n` loss. -/
def scheduledPostEntryKernelMotionEnvelope (target : RealTrigPolynomial) (n r : ℕ)
    (D B A W etaKick ballRadius : ℝ) : ℝ := by
  let kickRadius := etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W)
  let rowCap := 2 * (n : ℝ) / (r : ℝ)
  let amplitudeCap := initializedPostEntryBallAmplitudeEnergy kickRadius ballRadius
  let amplitudeKickCap := Real.sqrt ((2 * (n : ℝ) / (r : ℝ) ^ 2) * (2 * kickRadius ^ 2))
  let Tfirst := postKickFirstFieldGaussianGridThreshold n D
  let Tmatrix := postKickMatrixFieldGaussianGridThreshold n r D
  let Hfield := 1 / (n : ℝ)
  let dρ := 2 * Real.sqrt ((n : ℝ) / (r : ℝ)) * ballRadius
  let Lρ := Real.sqrt (2 * ((Tfirst + Hfield) ^ 2 + rowCap * amplitudeCap))
  let Uρ := Real.sqrt rowCap * ballRadius +
    (Tmatrix + Hfield + amplitudeKickCap) *
      Real.sqrt (2 * ((n : ℝ) + 1) * ballRadius ^ 2)
  exact 8 * dρ + 4 * Uρ * (2 * Lρ + Uρ)

/-- Residual cap carried by the common `T A₁` event. -/
def scheduledTA1ResidualCap (target : RealTrigPolynomial) (n r : ℕ) (D : ℝ) : ℝ :=
  fullEntryGaussianTrainableThreshold n r (logarithmicTailTolerance n D) +
    ‖target.evalL2‖ + Real.sqrt (2 * (D + 2) * Real.log (Real.log (n : ℝ)))

/-- The exact first-step output-amplitude energy following from the residual
cap in `lem: T A₁`; unlike the polynomial full-gradient cap, it decays at
the selected logarithmic-rank schedule. -/
def scheduledTA1CenterAmplitudeEnergy (target : RealTrigPolynomial) (n r : ℕ)
    (D etaKick : ℝ) : ℝ :=
  (|etaKick| * Real.sqrt (n : ℝ) * scheduledTA1ResidualCap target n r D) ^ 2

private theorem sum_sq_eq_euclideanAmplitudeNorm_sq {n : ℕ} (a : Fin n → ℝ) :
    (∑ k, a k ^ 2) = ‖(EuclideanSpace.equiv (Fin n) ℝ).symm a‖ ^ 2 := by
  let E := EuclideanSpace.equiv (Fin n) ℝ
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 a
  have hx : x = E.symm a := by
    apply E.injective
    ext k
    rfl
  rw [← hx, EuclideanSpace.real_norm_sq_eq]

/-- `lem: T A₁`'s exact residual event improves the center amplitude energy
used by both regularity and kernel-transport bounds. -/
theorem initializationPostKickTA1Event_centerAmplitudeEnergy_le
    {n : ℕ} {rankScale D etaKick etaInfinity : ℝ} (hn : n ≠ 0)
    (target : RealTrigPolynomial)
    (sample : InitializationCoordinate n (logarithmicHiddenRank rankScale n) → ℝ)
    (hgood : sample ∈ initializationPostKickTA1InputGoodEvent rankScale D target n) :
    (∑ k, (((initializedPopulationGradientRun target etaKick etaInfinity sample).postEntryTrajectory
      0).outputAmplitude k -
      initializationOutputAmplitudeVector n (logarithmicHiddenRank rankScale n) sample k) ^ 2) ≤
      scheduledTA1CenterAmplitudeEnergy target n (logarithmicHiddenRank rankScale n) D etaKick := by
  let r := logarithmicHiddenRank rankScale n
  let cap := scheduledTA1ResidualCap target n r D
  let center :=
    (initializedPopulationGradientRun target etaKick etaInfinity sample).postEntryTrajectory 0
  have hresidual := (initializationPostKickTA1InputGoodEvent_elim hgood).1
  have hresidual' :
      ‖residualL2 (decodeInitialization sample).1 (decodeInitialization sample).2
        target.continuous_eval‖ ≤ cap := by
    simpa only [cap, scheduledTA1ResidualCap, r] using hresidual
  have hstep : center = simultaneousStep (decodeInitialization sample).2
      (populationGradient (decodeInitialization sample).1 (decodeInitialization sample).2
        target.eval) etaKick := by
    change (exactPopulationGradientRun (decodeInitialization sample).1 target etaKick etaInfinity
      (decodeInitialization sample).2).trajectory 1 = _
    rw [exactPopulationGradientRun_first_update]
  have hinitialAmplitude :
      initializationOutputAmplitudeVector n r sample =
        (decodeInitialization sample).2.outputAmplitude := by
    ext k
    rfl
  have hmovement :=
    initializationFirstKick_outputAmplitude_displacement_norm_le_of_residualCap
      hn sample target etaKick cap hresidual'
  have hmovement' :
      ‖(EuclideanSpace.equiv (Fin n) ℝ).symm
          (center.outputAmplitude - initializationOutputAmplitudeVector n r sample)‖ ≤
        |etaKick| * Real.sqrt (n : ℝ) * cap := by
    rw [hstep, hinitialAmplitude]
    exact hmovement
  have hcapNonneg : 0 ≤ cap := by
    unfold cap scheduledTA1ResidualCap fullEntryGaussianTrainableThreshold
    positivity
  have hboundNonneg : 0 ≤ |etaKick| * Real.sqrt (n : ℝ) * cap :=
    mul_nonneg (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) hcapNonneg
  calc
    _ = ‖(EuclideanSpace.equiv (Fin n) ℝ).symm
        (center.outputAmplitude - initializationOutputAmplitudeVector n r sample)‖ ^ 2 :=
      sum_sq_eq_euclideanAmplitudeNorm_sq _
    _ ≤ (|etaKick| * Real.sqrt (n : ℝ) * cap) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) hboundNonneg).2 hmovement'
    _ = scheduledTA1CenterAmplitudeEnergy target n r D etaKick := rfl

/-- Jacobian envelope after charging the actual center-amplitude energy from
the `T A₁` residual event. -/
def scheduledTA1JacobianEnvelope (target : RealTrigPolynomial) (n r : ℕ)
    (D etaKick ballRadius : ℝ) : ℝ :=
  let centerEnergy := scheduledTA1CenterAmplitudeEnergy target n r D etaKick
  Real.sqrt (1 + (n : ℝ) + ((n : ℝ) + 1) *
    (2 * ((postKickFirstFieldGaussianGridThreshold n D + 1 / (n : ℝ)) ^ 2 +
      (2 * (n : ℝ) / (r : ℝ) * (2 * ballRadius ^ 2 + 2 * centerEnergy)))))

/-- Network-Hessian envelope using the residual-event center energy. -/
def scheduledTA1NetworkHessianEnvelope (target : RealTrigPolynomial) (n r : ℕ)
    (D etaKick ballRadius : ℝ) : ℝ :=
  let centerEnergy := scheduledTA1CenterAmplitudeEnergy target n r D etaKick
  2 * Real.sqrt ((2 * (n : ℝ) / (r : ℝ)) * ((n : ℝ) + 1)) + ((n : ℝ) + 1) *
    (postKickMatrixFieldGaussianGridThreshold n r D + 1 / (n : ℝ) +
      Real.sqrt ((2 * (n : ℝ) / (r : ℝ) ^ 2) *
        (2 * ballRadius ^ 2 + 2 * centerEnergy)))

/-- Uniform normalized tangent-kernel motion envelope using the actual
first-kick amplitude energy supplied by `lem: T A₁`. -/
def scheduledTA1KernelMotionEnvelope (target : RealTrigPolynomial) (n r : ℕ)
    (D etaKick ballRadius : ℝ) : ℝ := by
  let centerEnergy := scheduledTA1CenterAmplitudeEnergy target n r D etaKick
  let rowCap := 2 * (n : ℝ) / (r : ℝ)
  let fourthCap := 2 * (n : ℝ) / (r : ℝ) ^ 2
  let amplitudeCap := 2 * ballRadius ^ 2 + 2 * centerEnergy
  let amplitudeKickCap := Real.sqrt (fourthCap * centerEnergy)
  let Tfirst := postKickFirstFieldGaussianGridThreshold n D
  let Tmatrix := postKickMatrixFieldGaussianGridThreshold n r D
  let Hfield := 1 / (n : ℝ)
  let dρ := 2 * Real.sqrt ((n : ℝ) / (r : ℝ)) * ballRadius
  let Lρ := Real.sqrt (2 * ((Tfirst + Hfield) ^ 2 + rowCap * amplitudeCap))
  let Uρ := Real.sqrt rowCap * ballRadius +
    (Tmatrix + Hfield + amplitudeKickCap) *
      Real.sqrt (2 * ((n : ℝ) + 1) * ballRadius ^ 2)
  exact 8 * dρ + 4 * Uρ * (2 * Lρ + Uρ)

/-- On the scheduled regularity-ball event, the selected first/matrix-field
and row-moment events give the complete spatial package required by
`lem: decay iii`.  The remaining numerical premise is exactly the paper-scale
kernel-motion envelope fitting below `delta`. -/
theorem readableShellSpatialBounds_of_scheduledEvents
    (target : RealTrigPolynomial) {n d L netN : ℕ} (rankScale D : ℝ)
    (B A W H coreRadius step epsilonNet scoreRadius residualFloor sourceRadius
      etaKick etaInfinity ballRadius E delta : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH0 : 0 ≤ H)
    (hetaKick : 0 ≤ etaKick) (hballRadius : 0 ≤ ballRadius)
    (hn : 40 ≤ n)
    (hBcap : B ≤ 2) (hAcap : A ≤ 2) (hWcap : W ≤ 2)
    (hHcap : H ≤ 2)
    (hrank : (logarithmicHiddenRank rankScale n : ℝ) ≤ 2 * (n : ℝ))
    (htargetCoeff : target.coefficientSum ≤ (n : ℝ))
    (hetaKickCap : etaKick ≤ 1) (hballRadiusCap : ballRadius ≤ (n : ℝ))
    (hE : 0 ≤ E)
    (sample : InitializationCoordinate n (logarithmicHiddenRank rankScale n) → ℝ)
    (hcore : sample ∈ target.initializationPostKickAnalyticCurveNetCoreGoodEvent
      n (logarithmicHiddenRank rankScale n) d L netN B A W H coreRadius step
      epsilonNet scoreRadius residualFloor sourceRadius)
    (hgood : sample ∈ initializationPostKickRegularityBallScheduledGoodEvent
      rankScale D n)
    (hmoveBudget : scheduledPostEntryKernelMotionEnvelope target n
      (logarithmicHiddenRank rankScale n) D B A W etaKick ballRadius ≤ delta) :
    let J := scheduledPostEntryJacobianEnvelope target n
      (logarithmicHiddenRank rankScale n) D B A W etaKick ballRadius
    let Hf := scheduledPostEntryNetworkHessianEnvelope target n
      (logarithmicHiddenRank rankScale n) D B A W etaKick ballRadius
    ReadableShellSpatialBounds (decodeInitialization sample).1
      ((initializedPopulationGradientRun target etaKick etaInfinity sample).postEntryTrajectory 0)
      target.eval ballRadius E J (populationLossDirectionalRegularityBound E J Hf) Hf delta := by
  let r := logarithmicHiddenRank rankScale n
  let fixed := (decodeInitialization sample).1
  let center := (initializedPopulationGradientRun target etaKick etaInfinity sample).postEntryTrajectory 0
  let J := scheduledPostEntryJacobianEnvelope target n r D B A W etaKick ballRadius
  let Hf := scheduledPostEntryNetworkHessianEnvelope target n r D B A W etaKick ballRadius
  have hJ : 0 ≤ J := by
    dsimp [J, scheduledPostEntryJacobianEnvelope]
    positivity
  have hHf : 0 ≤ Hf := by
    have hT : 0 ≤ postKickMatrixFieldGaussianGridThreshold n r D :=
      postKickMatrixFieldGaussianGridThreshold_nonneg n r D
    dsimp [Hf, scheduledPostEntryNetworkHessianEnvelope]
    positivity
  have hregularityEvent := initializedPostEntryRegularityBounds_on_trainableBall_of_scheduledEvent
    target rankScale D B A W H coreRadius step epsilonNet scoreRadius residualFloor
    sourceRadius etaKick etaInfinity ballRadius hB hA hW hH0 hetaKick hballRadius hn
    hBcap hAcap hWcap hHcap hrank htargetCoeff hetaKickCap hballRadiusCap
    sample hcore hgood
  have hregularity : NetworkRegularityOnTrainableBall fixed center ballRadius J Hf := by
    intro p hp
    have h := hregularityEvent p hp
    constructor
    · simpa [J, scheduledPostEntryJacobianEnvelope, fixed, center, r] using h.1
    · simpa [Hf, scheduledPostEntryNetworkHessianEnvelope, fixed, center, r] using h.2
  have hmoveBudget' :
      let r := logarithmicHiddenRank rankScale n
      let kickRadius := etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W)
      let rowCap := 2 * (n : ℝ) / (r : ℝ)
      let amplitudeCap := initializedPostEntryBallAmplitudeEnergy kickRadius ballRadius
      let amplitudeKickCap := Real.sqrt ((2 * (n : ℝ) / (r : ℝ) ^ 2) *
        (2 * kickRadius ^ 2))
      let Tfirst := postKickFirstFieldGaussianGridThreshold n D
      let Tmatrix := postKickMatrixFieldGaussianGridThreshold n r D
      let Hfield := 1 / (n : ℝ)
      let dρ := 2 * Real.sqrt ((n : ℝ) / (r : ℝ)) * ballRadius
      let Lρ := Real.sqrt (2 * ((Tfirst + Hfield) ^ 2 + rowCap * amplitudeCap))
      let Uρ := Real.sqrt rowCap * ballRadius +
        (Tmatrix + Hfield + amplitudeKickCap) *
          Real.sqrt (2 * ((n : ℝ) + 1) * ballRadius ^ 2)
      8 * dρ + 4 * Uρ * (2 * Lρ + Uρ) ≤ delta := by
    simpa [scheduledPostEntryKernelMotionEnvelope, r] using hmoveBudget
  change ReadableShellSpatialBounds fixed center target.eval ballRadius E J
    (populationLossDirectionalRegularityBound E J Hf) Hf delta
  exact readableShellSpatialBounds_of_scheduledKernelTransport target rankScale D B A W H
    coreRadius step epsilonNet scoreRadius residualFloor sourceRadius etaKick etaInfinity
    ballRadius E J Hf delta hB hA hW hH0 hetaKick hballRadius hn hBcap hAcap hWcap hHcap
    hrank htargetCoeff hetaKickCap hballRadiusCap hE hJ hHf sample hcore hgood hregularity
    hmoveBudget'

/-- The residual cap in `lem: T A₁` supplies the sharp amplitude energy for
the same spatial assembly. This removes the coarse polynomial full-gradient
cap from the regularity and kernel-motion envelopes; only the resulting
scalar kernel-motion fit remains to be scheduled. -/
theorem readableShellSpatialBounds_of_scheduledTA1NetGoodEvent
    (target : RealTrigPolynomial) {n d L netN : ℕ} (rankScale D : ℝ)
    (B A W H coreRadius step epsilonNet scoreRadius
      etaKick etaInfinity ballRadius E delta : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH0 : 0 ≤ H)
    (hetaKick : 0 ≤ etaKick) (hballRadius : 0 ≤ ballRadius)
    (hn : 40 ≤ n)
    (hBcap : B ≤ 2) (hAcap : A ≤ 2) (hWcap : W ≤ 2)
    (hHcap : H ≤ 2)
    (hrank : (logarithmicHiddenRank rankScale n : ℝ) ≤ 2 * (n : ℝ))
    (htargetCoeff : target.coefficientSum ≤ (n : ℝ))
    (hetaKickCap : etaKick ≤ 1) (hballRadiusCap : ballRadius ≤ (n : ℝ))
    (hE : 0 ≤ E)
    (sample : InitializationCoordinate n (logarithmicHiddenRank rankScale n) → ℝ)
    (hnet : sample ∈ initializationPostKickAnalyticCurveNetGoodEvent
      n (logarithmicHiddenRank rankScale n) d L netN B A W H coreRadius step epsilonNet)
    (hTA1 : sample ∈ initializationPostKickTA1InputGoodEvent rankScale D target n)
    (hmoveBudget : scheduledTA1KernelMotionEnvelope target n
      (logarithmicHiddenRank rankScale n) D etaKick ballRadius ≤ delta) :
    let r := logarithmicHiddenRank rankScale n
    let J := scheduledTA1JacobianEnvelope target n r D etaKick ballRadius
    let Hf := scheduledTA1NetworkHessianEnvelope target n r D etaKick ballRadius
    ReadableShellSpatialBounds (decodeInitialization sample).1
      ((initializedPopulationGradientRun target etaKick etaInfinity sample).postEntryTrajectory 0)
      target.eval ballRadius E J (populationLossDirectionalRegularityBound E J Hf) Hf delta := by
  let r := logarithmicHiddenRank rankScale n
  let fixed := (decodeInitialization sample).1
  let center :=
    (initializedPopulationGradientRun target etaKick etaInfinity sample).postEntryTrajectory 0
  let centerEnergy := scheduledTA1CenterAmplitudeEnergy target n r D etaKick
  let J := scheduledTA1JacobianEnvelope target n r D etaKick ballRadius
  let Hf := scheduledTA1NetworkHessianEnvelope target n r D etaKick ballRadius
  have hJ : 0 ≤ J := by
    dsimp [J, scheduledTA1JacobianEnvelope]
    positivity
  have hHf : 0 ≤ Hf := by
    have hT := postKickMatrixFieldGaussianGridThreshold_nonneg n r D
    dsimp [Hf, scheduledTA1NetworkHessianEnvelope]
    positivity
  have hTA1Parts := initializationPostKickTA1InputGoodEvent_elim hTA1
  have hcenterAmplitude := initializationPostKickTA1Event_centerAmplitudeEnergy_le
    (rankScale := rankScale) (D := D) (etaKick := etaKick) (etaInfinity := etaInfinity)
    (hn := by omega) target sample hTA1
  have hr : 0 < r := by
    have hnreal40 : (40 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    unfold r logarithmicHiddenRank
    exact Nat.ceil_pos.2 (Real.rpow_pos_of_pos hlog rankScale)
  have hregularityEvent :=
    initializedPostEntryRegularityBounds_on_trainableBall_of_scheduledNetGoodEvent_of_centerAmplitudeEnergy_sharpRows
      target rankScale D B A W H coreRadius step epsilonNet scoreRadius
      etaKick etaInfinity ballRadius centerEnergy
      hB hA hW hH0 hetaKick hballRadius hn hBcap hAcap hWcap hHcap hrank htargetCoeff
      hetaKickCap hballRadiusCap sample hnet hTA1Parts.2
      (by simpa only [r] using hr)
      (by simpa [r, centerEnergy] using hcenterAmplitude)
  have hregularity : NetworkRegularityOnTrainableBall fixed center ballRadius J Hf := by
    intro p hp
    have h := hregularityEvent p hp
    constructor
    · simpa [J, scheduledTA1JacobianEnvelope, centerEnergy, fixed, center, r] using h.1
    · simpa [Hf, scheduledTA1NetworkHessianEnvelope, centerEnergy, fixed, center, r] using h.2
  let rowCap := 2 * (n : ℝ) / (r : ℝ)
  let fourthCap := 2 * (n : ℝ) / (r : ℝ) ^ 2
  let amplitudeCap := 2 * ballRadius ^ 2 + 2 * centerEnergy
  let amplitudeKickCap := Real.sqrt (fourthCap * centerEnergy)
  let Tfirst := postKickFirstFieldGaussianGridThreshold n D
  let Tmatrix := postKickMatrixFieldGaussianGridThreshold n r D
  let Hfield := 1 / (n : ℝ)
  let dρ := 2 * Real.sqrt ((n : ℝ) / (r : ℝ)) * ballRadius
  let Lρ := Real.sqrt (2 * ((Tfirst + Hfield) ^ 2 + rowCap * amplitudeCap))
  let Uρ := Real.sqrt rowCap * ballRadius +
    (Tmatrix + Hfield + amplitudeKickCap) *
      Real.sqrt (2 * ((n : ℝ) + 1) * ballRadius ^ 2)
  let uρ := fun parameters : TrainableParameters n r ↦
    Real.sqrt rowCap * Real.sqrt (∑ k,
      (parameters.outputAmplitude k - center.outputAmplitude k) ^ 2) +
      (Tmatrix + Hfield + amplitudeKickCap) *
        Real.sqrt (2 * ((n : ℝ) + 1) * ballRadius ^ 2)
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hrReal : 0 < (r : ℝ) := by exact_mod_cast hr
  have hrowCap : 0 ≤ rowCap := by dsimp [rowCap]; positivity
  have hcenterEnergy : 0 ≤ centerEnergy := by dsimp [centerEnergy, scheduledTA1CenterAmplitudeEnergy]; positivity
  have hTmatrix : 0 ≤ Tmatrix := postKickMatrixFieldGaussianGridThreshold_nonneg n r D
  have hHfield : 0 ≤ Hfield := by dsimp [Hfield]; positivity
  have hAmplitudeKick : 0 ≤ amplitudeKickCap := by dsimp [amplitudeKickCap]; positivity
  have hU : 0 ≤ Uρ := by
    dsimp [Uρ]
    apply add_nonneg
    · exact mul_nonneg (Real.sqrt_nonneg _) hballRadius
    · exact mul_nonneg (add_nonneg (add_nonneg hTmatrix hHfield) hAmplitudeKick)
        (Real.sqrt_nonneg _)
  have hL : 0 ≤ Lρ := by dsimp [Lρ]; positivity
  have hmoveBudget' : 8 * dρ + 4 * Uρ * (2 * Lρ + Uρ) ≤ delta := by
    simpa [scheduledTA1KernelMotionEnvelope, centerEnergy, rowCap, fourthCap,
      amplitudeCap, amplitudeKickCap, Tfirst, Tmatrix, Hfield, dρ, Lρ, Uρ, r] using
      hmoveBudget
  have hkernel : ∀ p,
      trainableEuclideanDistance center p ≤ ballRadius →
      populationLoss fixed p target.eval ≤ 2 * E →
      ‖normalizedL2TangentOperator fixed p - normalizedL2TangentOperator fixed center‖ ≤ delta := by
    intro p hp _
    have hmove :=
      initializedPostEntry_kernelMovement_le_of_scheduledRegularityBallEvent_of_centerAmplitudeEnergy_of_netGoodEvent
        target rankScale D B A W H coreRadius step epsilonNet scoreRadius
        etaKick etaInfinity ballRadius centerEnergy
        hB hA hW hH0 hetaKick hballRadius hn hBcap hAcap hWcap hHcap hrank htargetCoeff
        hetaKickCap hballRadiusCap sample hnet hTA1Parts.2
        (by simpa [r, centerEnergy] using hcenterAmplitude) p hp
    have hAmpSq :
        (∑ k, (p.outputAmplitude k - center.outputAmplitude k) ^ 2) ≤
          trainableDistanceSq center p := by
      unfold trainableDistanceSq
      have hBias : 0 ≤ (p.outputBias - center.outputBias) ^ 2 := sq_nonneg _
      have hHiddenBias : 0 ≤ ∑ i, (p.hiddenBias i - center.hiddenBias i) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hHiddenWeight : 0 ≤ ∑ i, ∑ j,
          (p.hiddenWeight i j - center.hiddenWeight i j) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
    have hdistSqrt : Real.sqrt (trainableDistanceSq center p) ≤ ballRadius := by
      rw [← trainableEuclideanDistance_eq_sqrt_trainableDistanceSq]
      exact hp
    have hAmpNorm :
        Real.sqrt (∑ k, (p.outputAmplitude k - center.outputAmplitude k) ^ 2) ≤ ballRadius := by
      calc
        _ ≤ Real.sqrt (trainableDistanceSq center p) := Real.sqrt_le_sqrt hAmpSq
        _ ≤ ballRadius := hdistSqrt
    have hu : uρ p ≤ Uρ := by
      dsimp [uρ]
      exact add_le_add
        (mul_le_mul_of_nonneg_left hAmpNorm (Real.sqrt_nonneg _)) le_rfl
    have hu0 : 0 ≤ uρ p := by dsimp [uρ]; positivity
    have hfactor : 0 ≤ 2 * Lρ + Uρ + uρ p := by positivity
    have hproduct : uρ p * (2 * Lρ + uρ p) ≤ Uρ * (2 * Lρ + Uρ) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hu) hfactor]
    have hmove' :
        ‖normalizedL2TangentOperator fixed p - normalizedL2TangentOperator fixed center‖ ≤
          8 * dρ + 4 * uρ p * (2 * Lρ + uρ p) := by
      simpa only [dρ, Lρ, rowCap, amplitudeCap, amplitudeKickCap, Tfirst, Tmatrix,
        Hfield, uρ, fourthCap, centerEnergy] using hmove
    exact hmove'.trans (by nlinarith [hproduct, hmoveBudget'])
  exact readableShellSpatialBounds_of_regularityBall_and_kernelMovement
    fixed center target.continuous_eval ballRadius E J Hf delta hE hJ hHf
    hregularity hkernel

/-- Compatibility wrapper for callers supplying the stronger analytic-core
event; the spatial conclusion uses only its net-good component. -/
theorem readableShellSpatialBounds_of_scheduledTA1Event
    (target : RealTrigPolynomial) {n d L netN : ℕ} (rankScale D : ℝ)
    (B A W H coreRadius step epsilonNet scoreRadius residualFloor sourceRadius
      etaKick etaInfinity ballRadius E delta : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH0 : 0 ≤ H)
    (hetaKick : 0 ≤ etaKick) (hballRadius : 0 ≤ ballRadius)
    (hn : 40 ≤ n)
    (hBcap : B ≤ 2) (hAcap : A ≤ 2) (hWcap : W ≤ 2)
    (hHcap : H ≤ 2)
    (hrank : (logarithmicHiddenRank rankScale n : ℝ) ≤ 2 * (n : ℝ))
    (htargetCoeff : target.coefficientSum ≤ (n : ℝ))
    (hetaKickCap : etaKick ≤ 1) (hballRadiusCap : ballRadius ≤ (n : ℝ))
    (hE : 0 ≤ E)
    (sample : InitializationCoordinate n (logarithmicHiddenRank rankScale n) → ℝ)
    (hcore : sample ∈ target.initializationPostKickAnalyticCurveNetCoreGoodEvent
      n (logarithmicHiddenRank rankScale n) d L netN B A W H coreRadius step
      epsilonNet scoreRadius residualFloor sourceRadius)
    (hTA1 : sample ∈ initializationPostKickTA1InputGoodEvent rankScale D target n)
    (hmoveBudget : scheduledTA1KernelMotionEnvelope target n
      (logarithmicHiddenRank rankScale n) D etaKick ballRadius ≤ delta) :
    let r := logarithmicHiddenRank rankScale n
    let J := scheduledTA1JacobianEnvelope target n r D etaKick ballRadius
    let Hf := scheduledTA1NetworkHessianEnvelope target n r D etaKick ballRadius
    ReadableShellSpatialBounds (decodeInitialization sample).1
      ((initializedPopulationGradientRun target etaKick etaInfinity sample).postEntryTrajectory 0)
      target.eval ballRadius E J (populationLossDirectionalRegularityBound E J Hf) Hf delta := by
  exact readableShellSpatialBounds_of_scheduledTA1NetGoodEvent target rankScale D B A W H
    coreRadius step epsilonNet scoreRadius etaKick etaInfinity ballRadius E delta
    hB hA hW hH0 hetaKick hballRadius hn hBcap hAcap hWcap hHcap hrank htargetCoeff
    hetaKickCap hballRadiusCap hE sample hcore.1.1 hTA1 hmoveBudget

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

/-- The manuscript's selected kernel-motion test absorbs the ceiling term in
the paper horizon and supplies the finite-prefix drift budget for the
low-filter residual recurrence. -/
theorem readableShell_driftBudget_of_selectedKernelMotionTest
    {n : ℕ} (hn : n ≠ 0) {mu eps E eta delta : ℝ}
    (hmu : 0 < mu) (heps : 0 < eps) (hthreshold : eps < E)
    (heta : 0 < eta) (hsmall : eta * ((n : ℝ) * mu) ≤ 1 / 4)
    (hdelta : 0 ≤ delta)
    (hdeltaTest : delta ≤ mu * Real.sqrt eps /
      (1024 * Real.sqrt (2 * E) * Real.log (2 * E / eps))) :
    4 * ((n : ℝ) * delta) *
        (paperHorizon E eps (eta * ((n : ℝ) * mu) / 2) : ℝ) *
          eta * Real.sqrt (2 * E) ≤ Real.sqrt eps / 32 := by
  let L : ℝ := Real.log (2 * E / eps)
  let nmu : ℝ := (n : ℝ) * mu
  let N : ℕ := paperHorizon E eps (eta * nmu / 2)
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hnmu : 0 < nmu := by dsimp [nmu]; positivity
  have hrate : 0 < eta * nmu := mul_pos heta hnmu
  have hE : 0 < E := lt_trans heps hthreshold
  have hlogTwo : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_two_gt_d9
    norm_num at h ⊢
    linarith
  have hratio : 2 ≤ 2 * E / eps := by
    apply (le_div_iff₀ heps).2
    nlinarith
  have hlog : (1 / 2 : ℝ) ≤ L := by
    dsimp [L]
    exact hlogTwo.trans (Real.log_le_log (by norm_num) hratio)
  have hceil : (N : ℝ) < 4 / (eta * nmu) * L + 1 := by
    have hsource : 0 ≤ (4 / (eta * nmu)) * L := by positivity
    have hceil := Nat.ceil_lt_add_one hsource
    have hrewrite : (2 / (eta * nmu / 2)) * L =
        (4 / (eta * nmu)) * L := by
      field_simp [ne_of_gt hrate]
      ring
    dsimp [N, paperHorizon]
    rw [hrewrite]
    exact hceil
  have hrateLeLog : eta * nmu ≤ L := by
    dsimp [L]
    nlinarith [hsmall]
  have hNrate : (N : ℝ) * (eta * nmu) ≤ 5 * L := by
    have hNceil : (N : ℝ) ≤ 4 / (eta * nmu) * L + 1 := hceil.le
    have hmul := mul_le_mul_of_nonneg_right hNceil hrate.le
    have hrewrite : (4 / (eta * nmu) * L + 1) * (eta * nmu) =
        4 * L + eta * nmu := by
      field_simp [ne_of_gt hrate]
    have hNrate' : (N : ℝ) * (eta * nmu) ≤ 4 * L + eta * nmu :=
      hmul.trans_eq hrewrite
    nlinarith [hrateLeLog]
  have hdriftCeiling :
      4 * ((n : ℝ) * delta) * (N : ℝ) * eta * Real.sqrt (2 * E) ≤
        20 * delta / mu * L * Real.sqrt (2 * E) := by
    have hrewrite :
        4 * ((n : ℝ) * delta) * (N : ℝ) * eta =
          (4 * delta / mu) * ((N : ℝ) * (eta * nmu)) := by
      dsimp [nmu]
      field_simp [ne_of_gt hmu]
    have hcoef : 0 ≤ 4 * delta / mu := by positivity
    calc
      _ = ((4 * delta / mu) * ((N : ℝ) * (eta * nmu))) *
          Real.sqrt (2 * E) := by rw [← hrewrite]
      _ ≤ ((4 * delta / mu) * (5 * L)) * Real.sqrt (2 * E) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hNrate hcoef) (by positivity)
      _ = 20 * delta / mu * L * Real.sqrt (2 * E) := by ring
  have hscale : 20 * delta / mu * L * Real.sqrt (2 * E) ≤ Real.sqrt eps / 32 := by
    have hfactor : 0 ≤ (20 / mu) * L * Real.sqrt (2 * E) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hdeltaTest hfactor
    calc
      _ = delta * ((20 / mu) * L * Real.sqrt (2 * E)) := by ring
      _ ≤ (mu * Real.sqrt eps /
          (1024 * Real.sqrt (2 * E) * L)) *
            ((20 / mu) * L * Real.sqrt (2 * E)) := hmul
      _ = (20 / 1024) * Real.sqrt eps := by
        dsimp [L]
        field_simp [ne_of_gt hmu, ne_of_gt heps, ne_of_gt hE,
          ne_of_gt (Real.sqrt_pos.2 (by positivity : 0 < 2 * E)),
          ne_of_gt (Real.log_pos
            (show (1 : ℝ) < 2 * E / eps by linarith [hratio]))]
      _ ≤ Real.sqrt eps / 32 := by
        nlinarith [Real.sqrt_nonneg eps]
  calc
    _ = 4 * ((n : ℝ) * delta) * (N : ℝ) * eta * Real.sqrt (2 * E) := by
      dsimp [N, nmu]
    _ ≤ 20 * delta / mu * L * Real.sqrt (2 * E) := hdriftCeiling
    _ ≤ Real.sqrt eps / 32 := hscale

/-- The readable-shell stopped proof also certifies actual half-descent on
the full paper prefix, including the complete candidate updates. This export
shares the original proof and permits geometric decay up to the first hit. -/
theorem ScheduledMMNNRun.captureOrPL_halfDescent_and_captureBy_paperHorizon_of_readableShell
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
    (hentryFilter :
      ‖normalizedTangentSmoothSpectralLowFilter run.fixed
          (run.postEntryTrajectory 0) chi mu
          (residualL2 run.fixed (run.postEntryTrajectory 0)
            run.target.continuous_eval)‖ ≤ Real.sqrt eps / 16)
    (hdriftBudget :
      4 * ((n : ℝ) * delta) *
        (paperHorizon E eps (run.etaInfinity * ((n : ℝ) * mu) / 2) : ℝ) *
          run.etaInfinity * Real.sqrt (2 * E) ≤ Real.sqrt eps / 32)
    (hTaylorBudget :
      2 * Hf * run.etaInfinity * E ≤ Real.sqrt eps / 32)
    (hspatial : ReadableShellSpatialBounds run.fixed
      (run.postEntryTrajectory 0) run.target.eval
      (paperStoppedRadius E eps ((n : ℝ) * mu)) E J HL Hf delta) :
    ((∀ m ≤ paperHorizon E eps (run.etaInfinity * ((n : ℝ) * mu) / 2),
      run.postEntryLossTrace m ≤ eps ∨
        (n : ℝ) * mu * run.postEntryLossTrace m ≤
          trainableNormSq (run.parameterGradient (run.postEntryTrajectory m))) ∧
      HitsBy run.postEntryLossTrace eps
        (paperHorizon E eps (run.etaInfinity * ((n : ℝ) * mu) / 2))) ∧
      (∀ t < paperHorizon E eps (run.etaInfinity * ((n : ℝ) * mu) / 2),
        run.postEntryLossTrace (t + 1) ≤ run.postEntryLossTrace t -
          learningRate run.etaKick run.etaInfinity (t + 1) / 2 *
            trainableNormSq (run.parameterGradient (run.postEntryTrajectory t))) := by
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
    have hmreal : (m : ℝ) ≤ N := by exact_mod_cast hm
    have hcoeff : 0 ≤ 4 * ((n : ℝ) * delta) * run.etaInfinity *
        Real.sqrt (2 * E) := by positivity
    have hdrift : 4 * ((n : ℝ) * delta) * (m : ℝ) * run.etaInfinity *
        Real.sqrt (2 * E) ≤ Real.sqrt eps / 32 := by
      calc
        4 * ((n : ℝ) * delta) * (m : ℝ) * run.etaInfinity * Real.sqrt (2 * E) =
            (4 * ((n : ℝ) * delta) * run.etaInfinity * Real.sqrt (2 * E)) * m := by ring
        _ ≤ (4 * ((n : ℝ) * delta) * run.etaInfinity * Real.sqrt (2 * E)) * N :=
          mul_le_mul_of_nonneg_left hmreal hcoeff
        _ = 4 * ((n : ℝ) * delta) * (N : ℝ) * run.etaInfinity *
            Real.sqrt (2 * E) := by ring
        _ ≤ Real.sqrt eps / 32 := by
          simpa [N, nmu] using hdriftBudget
    have hbaseBudget :
        ‖normalizedTangentSmoothSpectralLowFilter run.fixed center chi mu
          (residualL2 run.fixed center run.target.continuous_eval)‖ +
        4 * ((n : ℝ) * delta) * (m : ℝ) * run.etaInfinity * Real.sqrt (2 * E) +
          2 * Hf * run.etaInfinity * E ≤ Real.sqrt eps / 8 := by
      calc
        _ ≤ Real.sqrt eps / 16 + Real.sqrt eps / 32 + Real.sqrt eps / 32 :=
          add_le_add (add_le_add hentryFilter hdrift) hTaylorBudget
        _ = Real.sqrt eps / 8 := by ring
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
  have hchoice' :
      ∀ m ≤ paperHorizon E eps (run.etaInfinity * ((n : ℝ) * mu) / 2),
        run.postEntryLossTrace m ≤ eps ∨
          (n : ℝ) * mu * run.postEntryLossTrace m ≤
            trainableNormSq (run.parameterGradient (run.postEntryTrajectory m)) := by
    simpa [N, nmu] using hchoice
  have hhit := run.postEntry_captureBy_paperHorizon_of_captureOrPL
    hn hmu heps hInfinity hKick hrate N hN
    (fun t ht => hlocalDescent t ht
      (hregion t (Nat.le_of_lt ht)).1 (hregion t (Nat.le_of_lt ht)).2)
    hchoice
  have hhit' : HitsBy run.postEntryLossTrace eps
      (paperHorizon E eps (run.etaInfinity * ((n : ℝ) * mu) / 2)) := by
    simpa only [hentry] using hhit
  refine ⟨⟨hchoice', hhit'⟩, ?_⟩
  intro t ht
  exact hlocalDescent t ht
    (hregion t (Nat.le_of_lt ht)).1 (hregion t (Nat.le_of_lt ht)).2

#print axioms ScheduledMMNNRun.captureOrPL_halfDescent_and_captureBy_paperHorizon_of_readableShell

/-- Paper Lemma `lem: decay iii` (`Capture from uniform spatial conditions`),
with its finite-prefix capture-or-PL alternative exposed alongside the
first-hitting conclusion.

The run is the exact scheduled simultaneous-GD run.  The single spatial
certificate is restricted to the manuscript's radius-and-loss tube; the
candidate margin and first-crossing argument below prove that every complete
update segment is eligible before using its Taylor estimate.  The entry
low-filter charge, finite-prefix drift budget, and Taylor budget are exposed
separately, matching the tracked residual recurrence. -/
theorem ScheduledMMNNRun.captureOrPL_and_captureBy_paperHorizon_of_readableShell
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
    (hentryFilter :
      ‖normalizedTangentSmoothSpectralLowFilter run.fixed
          (run.postEntryTrajectory 0) chi mu
          (residualL2 run.fixed (run.postEntryTrajectory 0)
            run.target.continuous_eval)‖ ≤ Real.sqrt eps / 16)
    (hdriftBudget :
      4 * ((n : ℝ) * delta) *
        (paperHorizon E eps (run.etaInfinity * ((n : ℝ) * mu) / 2) : ℝ) *
          run.etaInfinity * Real.sqrt (2 * E) ≤ Real.sqrt eps / 32)
    (hTaylorBudget :
      2 * Hf * run.etaInfinity * E ≤ Real.sqrt eps / 32)
    (hspatial : ReadableShellSpatialBounds run.fixed
      (run.postEntryTrajectory 0) run.target.eval
      (paperStoppedRadius E eps ((n : ℝ) * mu)) E J HL Hf delta) :
    (∀ m ≤ paperHorizon E eps (run.etaInfinity * ((n : ℝ) * mu) / 2),
      run.postEntryLossTrace m ≤ eps ∨
        (n : ℝ) * mu * run.postEntryLossTrace m ≤
          trainableNormSq (run.parameterGradient (run.postEntryTrajectory m))) ∧
      HitsBy run.postEntryLossTrace eps
        (paperHorizon E eps (run.etaInfinity * ((n : ℝ) * mu) / 2)) := by
  exact (run.captureOrPL_halfDescent_and_captureBy_paperHorizon_of_readableShell
    hn hgradient chi hcut hmu heps hthreshold hInfinity hKick hsmall hentry
    hJ hHL hHf hstableLoss hstableJacobian hdelta hmargin hentryFilter
    hdriftBudget hTaylorBudget hspatial).1

/-- The same spatial/entry certificate supplies the least post-entry capture
index and the manuscript exponential bound through that index. Capture-or-PL
is used only before capture; no PL claim is made after the first hit. -/
theorem ScheduledMMNNRun.firstHit_geometric_of_readableShell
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
    (hentryFilter :
      ‖normalizedTangentSmoothSpectralLowFilter run.fixed
          (run.postEntryTrajectory 0) chi mu
          (residualL2 run.fixed (run.postEntryTrajectory 0)
            run.target.continuous_eval)‖ ≤ Real.sqrt eps / 16)
    (hdriftBudget :
      4 * ((n : ℝ) * delta) *
        (paperHorizon E eps (run.etaInfinity * ((n : ℝ) * mu) / 2) : ℝ) *
          run.etaInfinity * Real.sqrt (2 * E) ≤ Real.sqrt eps / 32)
    (hTaylorBudget :
      2 * Hf * run.etaInfinity * E ≤ Real.sqrt eps / 32)
    (hspatial : ReadableShellSpatialBounds run.fixed
      (run.postEntryTrajectory 0) run.target.eval
      (paperStoppedRadius E eps ((n : ℝ) * mu)) E J HL Hf delta) :
    ∃ tau : ℕ,
      tau ≤ paperHorizon E eps (run.etaInfinity * ((n : ℝ) * mu) / 2) ∧
      run.postEntryLossTrace tau ≤ eps ∧
      (∀ t < tau, eps < run.postEntryLossTrace t) ∧
      (∀ t ≤ tau, run.postEntryLossTrace t ≤
        Real.exp (-(run.etaInfinity * ((n : ℝ) * mu) / 2) * (t : ℝ)) * E) := by
  have h := run.captureOrPL_halfDescent_and_captureBy_paperHorizon_of_readableShell
    hn hgradient chi hcut hmu heps hthreshold hInfinity hKick hsmall hentry
    hJ hHL hHf hstableLoss hstableJacobian hdelta hmargin hentryFilter
    hdriftBudget hTaylorBudget hspatial
  have hgeo := run.firstHit_geometric_of_halfDescent_captureOrPL
    (paperHorizon E eps (run.etaInfinity * ((n : ℝ) * mu) / 2))
    ((n : ℝ) * mu) eps hInfinity hKick
    (mul_nonneg (Nat.cast_nonneg _) hmu.le) (by nlinarith [hsmall])
    h.2 h.1.1 h.1.2
  simpa only [hentry] using hgeo

#print axioms ScheduledMMNNRun.firstHit_geometric_of_readableShell


/-- The original hitting-only interface is a projection of the reusable
capture-or-PL plus hitting result. -/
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
    (hentryFilter :
      ‖normalizedTangentSmoothSpectralLowFilter run.fixed
          (run.postEntryTrajectory 0) chi mu
          (residualL2 run.fixed (run.postEntryTrajectory 0)
            run.target.continuous_eval)‖ ≤ Real.sqrt eps / 16)
    (hdriftBudget :
      4 * ((n : ℝ) * delta) *
        (paperHorizon E eps (run.etaInfinity * ((n : ℝ) * mu) / 2) : ℝ) *
          run.etaInfinity * Real.sqrt (2 * E) ≤ Real.sqrt eps / 32)
    (hTaylorBudget :
      2 * Hf * run.etaInfinity * E ≤ Real.sqrt eps / 32)
    (hspatial : ReadableShellSpatialBounds run.fixed
      (run.postEntryTrajectory 0) run.target.eval
      (paperStoppedRadius E eps ((n : ℝ) * mu)) E J HL Hf delta) :
    HitsBy run.postEntryLossTrace eps
      (paperHorizon E eps (run.etaInfinity * ((n : ℝ) * mu) / 2)) := by
  exact (run.captureOrPL_and_captureBy_paperHorizon_of_readableShell
    hn hgradient chi hcut hmu heps hthreshold hInfinity hKick hsmall hentry
    hJ hHL hHf hstableLoss hstableJacobian hdelta hmargin hentryFilter
    hdriftBudget hTaylorBudget hspatial).2

#print axioms ScheduledMMNNRun.captureOrPL_and_captureBy_paperHorizon_of_readableShell
#print axioms ScheduledMMNNRun.postEntry_captureBy_paperHorizon_of_readableShell
