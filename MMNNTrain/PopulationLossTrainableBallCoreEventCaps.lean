import MMNNTrain.PopulationLossTrainableBallInitializedStepMargin
import MMNNTrain.InitializationFullEntryPostEntryBallBridge
import MMNNTrain.InitializationFullEntryQuadraticCurvature
import MMNNTrain.InitializationFullEntryStoppedBallCaps
import MMNNTrain.InitializationFullEntryHiddenPointEnergy
import MMNNTrain.InitializationPostKickAnalyticCurveNetCoreGoodEvent
import MMNNTrain.InitializationPostKickRefinedPhysicalShellTailReduction
import MMNNTrain.Paper.RegularityBall

/-!
# Full-entry caps on the analytic safe-core event

The analytic curve-net core event contains literal full entry. The first kick
moves the trainable parameter by a controlled Euclidean distance, giving the
post-entry center amplitude cap needed for Jacobian regularity. Fixed outer
weights retain their full-entry row-energy cap.
-/

namespace MMNNTrain

open Set MeasureTheory

noncomputable section

/-- On the actual analytic curve-net core event, the first post-entry center
has a coordinatewise output-amplitude cap and the fixed outer rows obey their
literal full-entry squared-energy cap. -/
theorem RealTrigPolynomial.coreEvent_postEntryCenterAmplitude_and_rowEnergy_caps
    (target : RealTrigPolynomial) {n r d L netN : ℕ}
    (B A W H R step epsilonNet scoreRadius residualFloor sourceRadius
      etaKick etaInfinity : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hetaKick : 0 ≤ etaKick)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ target.initializationPostKickAnalyticCurveNetCoreGoodEvent
      n r d L netN B A W H R step epsilonNet scoreRadius residualFloor sourceRadius) :
    (∀ k,
      |((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory 0).outputAmplitude k| ≤
        A + etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W)) ∧
      (∀ k, (∑ i, (decodeInitialization z).1.outerWeight k i ^ 2) ≤
        (r : ℝ) * W ^ 2) := by
  have hzGood : z ∈ initializationPostKickAnalyticCurveNetGoodEvent
      n r d L netN B A W H R step epsilonNet := hz.1.1
  have hzFull : z ∈ fullEntryEvent n r B A W H :=
    (mem_initializationPostKickAnalyticCurveNetGoodEvent hzGood).1
  have hkick := fullEntryEvent_trainableEuclideanDistance_initial_to_postEntry_zero_le
    target B A W H etaKick etaInfinity hB hA hW hetaKick z hzFull
  constructor
  · intro k
    exact fullEntryEvent_abs_outputAmplitude_le_of_trainableEuclideanDistance_le
      B A W H (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W))
      z hzFull _ hkick k
  · intro k
    exact fullEntryEvent_decoded_outerWeight_rowEnergy_le B A W H hW z hzFull k

/-- The analytic core event gives the uniform hidden-site cap at the first
post-entry center used in `prop: regularity ball`. Its radius is the exact
full-entry point-energy bound combined with the first-kick displacement. -/
theorem RealTrigPolynomial.coreEvent_postEntryCenterHiddenSiteBound
    (target : RealTrigPolynomial) {n r d L netN : ℕ}
    (B A W H R step epsilonNet scoreRadius residualFloor sourceRadius
      etaKick etaInfinity : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hetaKick : 0 ≤ etaKick)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ target.initializationPostKickAnalyticCurveNetCoreGoodEvent
      n r d L netN B A W H R step epsilonNet scoreRadius residualFloor sourceRadius) :
    ∀ x : ℝ,
      (∑ i, hiddenCurve (decodeInitialization z).1
        ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory 0)
        x i ^ 2) ≤
        initializedPostEntryCenterHiddenSiteRadius n r H
          (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W)) ^ 2 := by
  let fixed := (decodeInitialization z).1
  let initial := (decodeInitialization z).2
  let center :=
    (initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory 0
  let kickRadius := etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W)
  have hzGood : z ∈ initializationPostKickAnalyticCurveNetGoodEvent
      n r d L netN B A W H R step epsilonNet := hz.1.1
  have hzFull : z ∈ fullEntryEvent n r B A W H :=
    (mem_initializationPostKickAnalyticCurveNetGoodEvent hzGood).1
  have hkicked := fullEntryEvent_trainableEuclideanDistance_initial_to_postEntry_zero_le
    target B A W H etaKick etaInfinity hB hA hW hetaKick z hzFull
  have hkicked' : trainableEuclideanDistance initial center ≤ kickRadius := by
    simpa only [fixed, initial, center, kickRadius] using hkicked
  have hkickedNonneg : 0 ≤ kickRadius := mul_nonneg hetaKick (Real.sqrt_nonneg _)
  have hcenterSq : 0 ≤ 2 * (r : ℝ) * (((n : ℝ) + 1) * H) ^ 2 +
      4 * ((n : ℝ) + 1) * kickRadius ^ 2 := by
    positivity
  intro x
  have hinitial := fullEntryEvent_sum_sq_decoded_hiddenCoordinate_le
    B A W H z hzFull x
  have hinitial' :
      (∑ i, hiddenCurve fixed initial x i ^ 2) ≤
        (r : ℝ) * (((n : ℝ) + 1) * H) ^ 2 := by
    simpa only [hiddenCurve, fixed, initial] using hinitial
  have hmove := hiddenCurve_trainableBall_increment_sq_le
    fixed initial center kickRadius x hkickedNonneg hkicked'
  have hpoint (i : Fin r) :
      hiddenCurve fixed center x i = hiddenCurve fixed initial x i +
        (hiddenCurve fixed center x i - hiddenCurve fixed initial x i) := by
    ring
  have hsum :
      (∑ i, hiddenCurve fixed center x i ^ 2) ≤
        2 * (∑ i, hiddenCurve fixed initial x i ^ 2) +
          2 * (∑ i, (hiddenCurve fixed center x i -
            hiddenCurve fixed initial x i) ^ 2) := by
    calc
      _ ≤ ∑ i, (2 * hiddenCurve fixed initial x i ^ 2 +
          2 * (hiddenCurve fixed center x i - hiddenCurve fixed initial x i) ^ 2) := by
        apply Finset.sum_le_sum
        intro i _
        rw [hpoint i]
        nlinarith [sq_nonneg (hiddenCurve fixed initial x i -
          (hiddenCurve fixed center x i - hiddenCurve fixed initial x i))]
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  calc
    _ ≤ 2 * (∑ i, hiddenCurve fixed initial x i ^ 2) +
        2 * (∑ i, (hiddenCurve fixed center x i -
          hiddenCurve fixed initial x i) ^ 2) := hsum
    _ ≤ 2 * ((r : ℝ) * (((n : ℝ) + 1) * H) ^ 2) +
        2 * (2 * ((n : ℝ) + 1) * kickRadius ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_left hinitial' (by norm_num))
        (mul_le_mul_of_nonneg_left hmove (by norm_num))
    _ = initializedPostEntryCenterHiddenSiteRadius n r H kickRadius ^ 2 := by
      rw [initializedPostEntryCenterHiddenSiteRadius, Real.sq_sqrt hcenterSq]
      ring
    _ = _ := by rfl

/-- Any good event contained in the analytic curve-net core inherits the
explicit post-kick center and fixed-row caps. In particular this applies to
the refined safe-core intersection used by the directional headline. -/
theorem RealTrigPolynomial.goodEvent_postEntryCenterAmplitude_and_rowEnergy_caps_of_subset_core
    (target : RealTrigPolynomial) {n r d L netN : ℕ}
    (good : Set (InitializationCoordinate n r → ℝ))
    (B A W H R step epsilonNet scoreRadius residualFloor sourceRadius
      etaKick etaInfinity : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hetaKick : 0 ≤ etaKick)
    (hgood : good ⊆ target.initializationPostKickAnalyticCurveNetCoreGoodEvent
      n r d L netN B A W H R step epsilonNet scoreRadius residualFloor sourceRadius) :
    (∀ z ∈ good, ∀ k,
      |((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory 0).outputAmplitude k| ≤
        A + etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W)) ∧
      (∀ z ∈ good, ∀ k,
        (∑ i, (decodeInitialization z).1.outerWeight k i ^ 2) ≤
          (r : ℝ) * W ^ 2) := by
  constructor
  · intro z hz k
    exact (target.coreEvent_postEntryCenterAmplitude_and_rowEnergy_caps
      B A W H R step epsilonNet scoreRadius residualFloor sourceRadius
      etaKick etaInfinity hB hA hW hetaKick z (hgood hz)).1 k
  · intro z hz k
    exact (target.coreEvent_postEntryCenterAmplitude_and_rowEnergy_caps
      B A W H R step epsilonNet scoreRadius residualFloor sourceRadius
      etaKick etaInfinity hB hA hW hetaKick z (hgood hz)).2 k

/-- The refined safe-core intersection used by the directional headline
inherits the same literal full-entry caps. -/
theorem RealTrigPolynomial.refinedSafeCore_postEntryCenterAmplitude_and_rowEnergy_caps
    (target : RealTrigPolynomial) {n r d L netN derivativeN : ℕ}
    (B A W H R step epsilonNet scoreRadius residualFloor sourceRadius
      expansion nodeBound energyBound kickBound etaKick etaInfinity : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hetaKick : 0 ≤ etaKick)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈
      target.initializationPostKickAnalyticCurveNetCoreGoodEvent
          n r d L netN B A W H R step epsilonNet scoreRadius residualFloor sourceRadius ∩
        initializationPostFirstKickRefinedSecondDerivativeGoodEvent
          n r derivativeN target expansion nodeBound energyBound kickBound) :
    (∀ k,
      |((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory 0).outputAmplitude k| ≤
        A + etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W)) ∧
      (∀ k, (∑ i, (decodeInitialization z).1.outerWeight k i ^ 2) ≤
        (r : ℝ) * W ^ 2) :=
  target.coreEvent_postEntryCenterAmplitude_and_rowEnergy_caps
    B A W H R step epsilonNet scoreRadius residualFloor sourceRadius
    etaKick etaInfinity hB hA hW hetaKick z hz.1

/-- The analytic core event supplies the full-entry inputs for the
first-exit candidate-line regularity theorem. The refined safe-core good
event is obtained by taking the intersection with its derivative event. -/
theorem RealTrigPolynomial.goodEvent_directionalRegularity_of_subset_core_and_scalarMargins
    (target : RealTrigPolynomial) {n r d L netN : ℕ}
    (good : Set (InitializationCoordinate n r → ℝ))
    (B A W H R step epsilonNet scoreRadius residualFloor sourceRadius
      etaKick etaInfinity nmu epsilon E acceptedRadius stepRadius radius : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hInfinity : 0 < etaInfinity) (hKick : etaInfinity < etaKick)
    (hE : 0 < E) (hstepRadius : 0 ≤ stepRadius)
    (hgood : good ⊆ target.initializationPostKickAnalyticCurveNetCoreGoodEvent
      n r d L netN B A W H R step epsilonNet scoreRadius residualFloor sourceRadius)
    (hmargin : acceptedRadius + stepRadius ≤ radius)
    (hscalar : 4 * etaInfinity ^ 2 *
      (2 * trainableBallJacobianCap n
        (A + etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + radius)
        ((r : ℝ) * W ^ 2) ^ 2 * E) ≤ stepRadius ^ 2)
    (hstable : 2 * etaInfinity * populationLossDirectionalRegularityBound E
      (trainableBallJacobianCap n
        (A + etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + radius)
        ((r : ℝ) * W ^ 2))
      (trainableBallHessianCap n
        (A + etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + radius)
        ((r : ℝ) * W ^ 2)) ≤ 1) :
    ∀ z ∈ good,
      ∀ t < initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z,
        initializedMMNNPostEntryDistance target etaKick etaInfinity z t ≤ acceptedRadius →
        initializedMMNNPostEntryLoss target etaKick etaInfinity z t ≤ E →
        ∀ u ∈ Icc (-learningRate etaKick etaInfinity (t + 1)) 0,
          populationLossLineSecondVariationAlong (decodeInitialization z).1
            ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory t)
            (populationGradient (decodeInitialization z).1
              ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory t)
              target.eval) target.eval u ≤
            populationLossDirectionalRegularityBound E
              (trainableBallJacobianCap n
                (A + etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + radius)
                ((r : ℝ) * W ^ 2))
              (trainableBallHessianCap n
                (A + etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + radius)
                ((r : ℝ) * W ^ 2)) *
              trainableNormSq (populationGradient (decodeInitialization z).1
                ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory t)
                target.eval) := by
  have hetaKick : 0 ≤ etaKick := (hInfinity.trans hKick).le
  have hcaps := target.goodEvent_postEntryCenterAmplitude_and_rowEnergy_caps_of_subset_core
    good B A W H R step epsilonNet scoreRadius residualFloor sourceRadius
      etaKick etaInfinity hB hA hW hetaKick hgood
  have hcenterCap : 0 ≤ A + etaKick *
      Real.sqrt (fullEntryGradientNormSqCap target n r B A W) := by
    positivity
  exact initializedPopulationGradientRun_goodEvent_directionalRegularity_of_ballCaps_and_scalarMargin
    target good etaKick etaInfinity nmu epsilon E acceptedRadius stepRadius radius
      (A + etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W))
      ((r : ℝ) * W ^ 2) hInfinity hKick hE hcenterCap hstepRadius
      hcaps.1 hcaps.2 hmargin hscalar hstable

#print axioms RealTrigPolynomial.coreEvent_postEntryCenterHiddenSiteBound

end

end MMNNTrain
