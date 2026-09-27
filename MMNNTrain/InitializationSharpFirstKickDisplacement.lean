import MMNNTrain.Paper.RegularityBall
import MMNNTrain.Paper.InitializedResidual
import MMNNTrain.PopulationLossTrainableBallInitializedStepMargin
import MMNNTrain.InitializationFullEntryHiddenPointEnergy
import MMNNTrain.InitializationPostKickCombinedFieldGoodEvent
import MMNNTrain.ScheduleParameters
import MMNNTrain.LogarithmicHiddenRankTailRate
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Sharp first-kick displacement from the initialized Jacobian

This is the deterministic bridge at the end of the proof of TeX
`lem: decay iii` (around line 5266).  It uses the *actual* initial residual
cap and the whole-hidden-ball first-field event.  The latter is converted to
the initialized Jacobian-energy bound by specializing the existing
regularity-ball theorem at radius zero; no new Jacobian hypothesis is added.
-/

namespace MMNNTrain

open Filter MeasureTheory Set Topology
open scoped ENNReal

noncomputable section

/-- The scheduled run's literal first post-entry state, kept opaque in public
types so elaboration does not unfold the recursive run merely to inspect its
trajectory field. -/
noncomputable def initializedFirstPostEntryPoint {n r : ℕ}
    (target : RealTrigPolynomial) (etaKick etaInfinity : ℝ)
    (sample : InitializationCoordinate n r → ℝ) : TrainableParameters n r :=
  let run := initializedPopulationGradientRun target etaKick etaInfinity sample
  run.postEntryTrajectory 0

set_option maxHeartbeats 500000 in
/-- The actual first GD kick is small when the initialized residual has its
paper cap and the initialized first-field event holds.  Full entry is used
only to place the literal initial hidden curve in the `2 n^5` field ball;
the Jacobian and projected-row estimates are imported from the regularity
event.  The scalar field envelope is the one supplied by
`eventually_initializedGaussianFieldThresholds_le_paperEnvelope`, and the
residual bound is the output of
`eventually_initializationPaperInitialResidualLemma`.
-/
theorem initializedFirstKick_trainableDistance_le_of_paperCaps
    {R D : ℝ} {n : ℕ}
    (hD : 0 < D) (hn : 2 ≤ n)
    (hr : 0 < logarithmicHiddenRank R n)
    (hrank : logarithmicHiddenRank R n ≤ n)
    (sample : InitializationCoordinate n (logarithmicHiddenRank R n) → ℝ)
    (target : RealTrigPolynomial) (expansion etaInfinity B A W H : ℝ)
    (hExpansion : 0 ≤ expansion) (hH : 0 ≤ H) (hHtwo : H ≤ 2)
    (hfull : sample ∈ fullEntryEvent n (logarithmicHiddenRank R n) B A W H)
    (hfield : sample ∈ initializationPostKickRegularityBallScheduledGoodEvent
      R (D + 4) n)
    (hresidual : ‖residualL2 (decodeInitialization sample).1
      (decodeInitialization sample).2 target.continuous_eval‖ ≤
        100 * (D + 20) * Real.sqrt (Real.log (Real.log (n : ℝ))))
    (hlog : 1 ≤ Real.log (n : ℝ))
    (hloglog : 1 ≤ Real.log (Real.log (n : ℝ)))
    (hfieldEnvelope :
      postKickFirstFieldGaussianGridThreshold n (D + 4) + 1 / (n : ℝ) ≤
        100 * (D + 24) * Real.log (n : ℝ) /
          Real.sqrt (Real.log (Real.log (n : ℝ)))) :
    trainableEuclideanDistance (decodeInitialization sample).2
      (initializedFirstPostEntryPoint target
        (etaKick n (logarithmicHiddenRank R n) expansion) etaInfinity sample) ≤
      (4 * (100 * (D + 24)) * (100 * (D + 20))) *
        Real.sqrt (logarithmicHiddenRank R n) * expansion /
          Real.sqrt (n : ℝ) *
        (1 + Real.log (n : ℝ)) *
          Real.sqrt (Real.log (Real.log (n : ℝ))) := by
  let r := logarithmicHiddenRank R n
  let fixed := (decodeInitialization sample).1
  let initial := (decodeInitialization sample).2
  let center := initial
  let siteRadius := 2 * (n : ℝ) ^ 5
  let fieldRemainder := 1 / (n : ℝ)
  let T := postKickFirstFieldGaussianGridThreshold n (D + 4)
  let rowEnergy := 2 * (n : ℝ) / (r : ℝ)
  let Cres := 100 * (D + 20)
  let Cfield := 100 * (D + 24)
  let J := Real.sqrt (1 + (n : ℝ) + ((n : ℝ) + 1) *
    (2 * ((T + fieldRemainder) ^ 2 + rowEnergy * 0)))
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnreal2 : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hrankCast : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hrank
  have hrankReal : 0 < (r : ℝ) := by exact_mod_cast hr
  have hq : 0 < Real.log (Real.log (n : ℝ)) :=
    lt_of_lt_of_le zero_lt_one hloglog
  have hell : 0 < Real.log (n : ℝ) :=
    lt_of_lt_of_le zero_lt_one hlog
  have hCfield : 1 ≤ Cfield := by dsimp [Cfield]; nlinarith [hD]
  have hfieldNonneg : 0 ≤ T + fieldRemainder := by
    dsimp [T, fieldRemainder]
    exact add_nonneg (postKickFirstFieldGaussianGridThreshold_nonneg n (D + 4))
      (by positivity)
  have hfieldBound : T + fieldRemainder ≤ Cfield * Real.log (n : ℝ) := by
    have hsqrt : 1 ≤ Real.sqrt (Real.log (Real.log (n : ℝ))) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hloglog
    have hA : 0 ≤ Cfield * Real.log (n : ℝ) :=
      mul_nonneg (by positivity) hell.le
    have hquot : Cfield * Real.log (n : ℝ) /
        Real.sqrt (Real.log (Real.log (n : ℝ))) ≤ Cfield * Real.log (n : ℝ) := by
      apply (div_le_iff₀ (Real.sqrt_pos.2 hq)).2
      have hprod := mul_nonneg hA (sub_nonneg.mpr hsqrt)
      nlinarith
    exact hfieldEnvelope.trans hquot

  rcases initializationPostKickRegularityBallScheduledGoodEvent_elim hfield with
    ⟨hcombined, _houterRow⟩
  have hfirst : sample ∉ initializationPostKickFirstFieldBallBadEvent n r
      siteRadius T fieldRemainder := by
    change sample ∈ initializationPostKickCombinedFieldGoodEvent n r
      siteRadius T (postKickMatrixFieldGaussianGridThreshold n r (D + 4))
      fieldRemainder at hcombined
    change sample ∉ initializationPostKickFirstFieldBallBadEvent n r
        siteRadius T fieldRemainder ∧ _ at hcombined
    exact hcombined.1
  have hrow : ∀ u : Fin r → ℝ,
      (∑ k, (∑ i, u i * fixed.outerWeight k i) ^ 2) ≤
        rowEnergy * ∑ i, u i ^ 2 := by
    simpa only [r, fixed, rowEnergy] using
      initializationPostKickRegularityBallScheduledGoodEvent_projectedRowEnergy
        hfield hr

  have hsiteCenter : ∀ x : ℝ,
      (∑ i, hiddenCurve fixed center x i ^ 2) ≤ siteRadius ^ 2 := by
    intro x
    have hraw := fullEntryEvent_sum_sq_decoded_hiddenCoordinate_le
      B A W H sample hfull x
    have hcoord : ((n : ℝ) + 1) * H ≤ 4 * (n : ℝ) := by
      calc
        ((n : ℝ) + 1) * H ≤ ((n : ℝ) + 1) * 2 :=
          mul_le_mul_of_nonneg_left hHtwo (by positivity)
        _ ≤ 4 * (n : ℝ) := by nlinarith
    have hcoordSq : (((n : ℝ) + 1) * H) ^ 2 ≤ (4 * (n : ℝ)) ^ 2 :=
      (sq_le_sq₀ (by positivity) (by positivity)).2 hcoord
    have hsiteSmall : (r : ℝ) * (((n : ℝ) + 1) * H) ^ 2 ≤ siteRadius ^ 2 := by
      calc
        (r : ℝ) * (((n : ℝ) + 1) * H) ^ 2 ≤
            (r : ℝ) * (4 * (n : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left hcoordSq (by positivity)
        _ ≤ (n : ℝ) * (4 * (n : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right hrankCast (by positivity)
        _ = 16 * (n : ℝ) ^ 3 := by ring
        _ ≤ (2 * (n : ℝ) ^ 5) ^ 2 := by
          have hpow : 4 ≤ (n : ℝ) ^ 7 := by
            calc
              4 ≤ (2 : ℝ) ^ 7 := by norm_num
              _ ≤ (n : ℝ) ^ 7 := by gcongr
          calc
            16 * (n : ℝ) ^ 3 = (4 * (n : ℝ) ^ 3) * 4 := by ring
            _ ≤ (4 * (n : ℝ) ^ 3) * (n : ℝ) ^ 7 :=
              mul_le_mul_of_nonneg_left hpow (by positivity)
            _ = (2 * (n : ℝ) ^ 5) ^ 2 := by ring
    simpa only [hiddenCurve, fixed, center, initial, siteRadius] using hraw.trans hsiteSmall

  have hsite : ∀ p, trainableEuclideanDistance center p ≤ 0 →
      ∀ x ∈ Icc (-1 : ℝ) 1,
        (∑ i, hiddenCurve fixed p x i ^ 2) ≤ siteRadius ^ 2 := by
    intro p hball x hx
    have hmove := hiddenCurve_trainableBall_increment_sq_le
      fixed center p 0 x (by norm_num) hball
    have hmoveZero : (∑ i, (hiddenCurve fixed p x i -
        hiddenCurve fixed center x i) ^ 2) ≤ 0 := by
      simpa using hmove
    have hmoveEq : (∑ i, (hiddenCurve fixed p x i -
        hiddenCurve fixed center x i) ^ 2) = 0 := by
      apply le_antisymm hmoveZero
      exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hcurveEq : hiddenCurve fixed p x = hiddenCurve fixed center x := by
      funext i
      have hsingle : (hiddenCurve fixed p x i - hiddenCurve fixed center x i) ^ 2 ≤
          ∑ j, (hiddenCurve fixed p x j - hiddenCurve fixed center x j) ^ 2 :=
        Finset.single_le_sum (f := fun j ↦
          (hiddenCurve fixed p x j - hiddenCurve fixed center x j) ^ 2)
          (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
      rw [hmoveEq] at hsingle
      have hzero : hiddenCurve fixed p x i - hiddenCurve fixed center x i = 0 := by
        exact (sq_eq_zero_iff.mp (le_antisymm hsingle (sq_nonneg _)))
      exact sub_eq_zero.mp hzero
    rw [hcurveEq]
    exact hsiteCenter x

  have hamplitude : ∀ p, trainableEuclideanDistance center p ≤ 0 →
      (∑ k, (p.outputAmplitude k -
        initializationOutputAmplitudeVector n r sample k) ^ 2) ≤ 0 := by
    intro p hball
    have hdist : trainableEuclideanDistance center p = 0 :=
      le_antisymm hball (by unfold trainableEuclideanDistance; exact dist_nonneg)
    have heq (k : Fin n) :
        p.outputAmplitude k = initializationOutputAmplitudeVector n r sample k := by
      have habs := abs_outputAmplitude_sub_le_trainableEuclideanDistance center p k
      rw [hdist] at habs
      have hzero : p.outputAmplitude k - center.outputAmplitude k = 0 := by
        have hzabs : |p.outputAmplitude k - center.outputAmplitude k| = 0 :=
          le_antisymm habs (abs_nonneg _)
        exact abs_eq_zero.mp hzabs
      have hcenterEq : p.outputAmplitude k = center.outputAmplitude k :=
        sub_eq_zero.mp hzero
      simpa only [center, initial, initializationOutputAmplitudeVector,
        decodeInitialization_outputAmplitude] using hcenterEq
    simp [heq]

  have hrowEnergy : 0 ≤ rowEnergy := by dsimp [rowEnergy]; positivity
  have hjacobian : NetworkJacobianEnergyBound fixed center J := by
    have hbound := networkJacobianEnergyBound_on_trainableBall_of_firstFieldEvent
      sample center 0 siteRadius T fieldRemainder rowEnergy 0 hfirst
      hfieldNonneg
      hrowEnergy (by norm_num) hrow hsite hamplitude
    simpa only [fixed, center, J, rowEnergy, siteRadius, T, fieldRemainder]
      using hbound center (by unfold trainableEuclideanDistance; simp)
  have hJpos : 0 < J := by
    dsimp only [J]
    apply Real.sqrt_pos.2
    positivity
  have hJsmall : J ≤ 4 * Cfield * Real.sqrt (n : ℝ) * (1 + Real.log (n : ℝ)) := by
    have hT : T + fieldRemainder ≤ Cfield * Real.log (n : ℝ) := hfieldBound
    have hTnonneg : 0 ≤ T + fieldRemainder := hfieldNonneg
    have hTpow : (T + fieldRemainder) ^ 2 ≤
        (Cfield * Real.log (n : ℝ)) ^ 2 :=
      (sq_le_sq₀ hTnonneg (by positivity)).2 hT
    have hnplus : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    have hJsq : J ^ 2 = 1 + (n : ℝ) + ((n : ℝ) + 1) *
        (2 * ((T + fieldRemainder) ^ 2 + rowEnergy * 0)) := by
      dsimp only [J]
      rw [Real.sq_sqrt (by positivity)]
    rw [hJsq]
    have hkernel :
        1 + (n : ℝ) + ((n : ℝ) + 1) *
          (2 * ((T + fieldRemainder) ^ 2 + rowEnergy * 0)) ≤
        (4 * Cfield * Real.sqrt (n : ℝ) * (1 + Real.log (n : ℝ))) ^ 2 := by
      have hTmul : 2 * ((n : ℝ) + 1) * (T + fieldRemainder) ^ 2 ≤
          4 * (n : ℝ) * Cfield ^ 2 * Real.log (n : ℝ) ^ 2 := by
        calc
          _ ≤ 2 * (2 * (n : ℝ)) * (Cfield * Real.log (n : ℝ)) ^ 2 := by
            gcongr
          _ = 4 * (n : ℝ) * Cfield ^ 2 * Real.log (n : ℝ) ^ 2 := by ring
      have hleft : 1 + (n : ℝ) ≤ 2 * (n : ℝ) := by linarith
      calc
        _ = 1 + (n : ℝ) + 2 * ((n : ℝ) + 1) * (T + fieldRemainder) ^ 2 := by ring
        _ ≤ 2 * (n : ℝ) + 4 * (n : ℝ) * Cfield ^ 2 * Real.log (n : ℝ) ^ 2 :=
          add_le_add hleft hTmul
        _ ≤ (4 * Cfield * Real.sqrt (n : ℝ) * (1 + Real.log (n : ℝ))) ^ 2 := by
          have hC2 : 1 ≤ Cfield ^ 2 := by nlinarith [sq_nonneg (Cfield - 1)]
          have hlog2 : 1 ≤ (1 + Real.log (n : ℝ)) ^ 2 := by
            nlinarith [sq_nonneg (Real.log (n : ℝ) - 1)]
          have hfactor : 1 ≤ Cfield ^ 2 * (1 + Real.log (n : ℝ)) ^ 2 := by
            calc
              1 = 1 * 1 := by ring
              _ ≤ Cfield ^ 2 * 1 := mul_le_mul_of_nonneg_right hC2 (by norm_num)
              _ ≤ Cfield ^ 2 * (1 + Real.log (n : ℝ)) ^ 2 :=
                mul_le_mul_of_nonneg_left hlog2 (sq_nonneg Cfield)
          have hslack : 2 * (n : ℝ) ≤
              12 * (n : ℝ) * Cfield ^ 2 * (1 + Real.log (n : ℝ)) ^ 2 := by
            have hm := mul_le_mul_of_nonneg_left hfactor
              (by positivity : 0 ≤ 12 * (n : ℝ))
            nlinarith [hnreal]
          have hTmul' : 4 * (n : ℝ) * Cfield ^ 2 * Real.log (n : ℝ) ^ 2 ≤
              4 * (n : ℝ) * Cfield ^ 2 * (1 + Real.log (n : ℝ)) ^ 2 := by
            have hlogSq : Real.log (n : ℝ) ^ 2 ≤
                (1 + Real.log (n : ℝ)) ^ 2 := by nlinarith
            exact mul_le_mul_of_nonneg_left hlogSq
              (by positivity : 0 ≤ 4 * (n : ℝ) * Cfield ^ 2)
          have hbig : 2 * (n : ℝ) + 4 * (n : ℝ) * Cfield ^ 2 *
              (1 + Real.log (n : ℝ)) ^ 2 ≤
                16 * (n : ℝ) * Cfield ^ 2 * (1 + Real.log (n : ℝ)) ^ 2 := by
            linarith [hslack]
          calc
            _ ≤ 2 * (n : ℝ) + 4 * (n : ℝ) * Cfield ^ 2 *
                (1 + Real.log (n : ℝ)) ^ 2 := by nlinarith [hTmul']
            _ ≤ 16 * (n : ℝ) * Cfield ^ 2 * (1 + Real.log (n : ℝ)) ^ 2 := hbig
            _ = (4 * Cfield) ^ 2 * (n : ℝ) *
                (1 + Real.log (n : ℝ)) ^ 2 := by ring
            _ = (4 * Cfield) ^ 2 * Real.sqrt (n : ℝ) ^ 2 *
                (1 + Real.log (n : ℝ)) ^ 2 := by rw [Real.sq_sqrt hnreal.le]
            _ = (4 * Cfield * Real.sqrt (n : ℝ) *
                (1 + Real.log (n : ℝ))) ^ 2 := by ring
    exact hkernel

  have hgrad := trainableNormSq_populationGradient_le_two_mul_jacobianEnergyBound_mul_loss
    fixed center target.continuous_eval J hJpos hjacobian
  have hlossSq : 2 * populationLoss fixed center target.eval =
      ‖residualL2 fixed center target.continuous_eval‖ ^ 2 := by
    rw [← residualL2_inner_self_eq_two_populationLoss fixed center target.continuous_eval,
      real_inner_self_eq_norm_sq]
  have hresidualSq :
      ‖residualL2 fixed center target.continuous_eval‖ ^ 2 ≤
        (Cres * Real.sqrt (Real.log (Real.log (n : ℝ)))) ^ 2 := by
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hresidual
  have hgradSmall : trainableNormSq (populationGradient fixed center target.eval) ≤
      J ^ 2 * (Cres * Real.sqrt (Real.log (Real.log (n : ℝ)))) ^ 2 := by
    calc
      _ ≤ 2 * J ^ 2 * populationLoss fixed center target.eval := hgrad
      _ = J ^ 2 * (2 * populationLoss fixed center target.eval) := by ring
      _ ≤ J ^ 2 *
          ‖residualL2 fixed center target.continuous_eval‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (by rw [hlossSq]) (sq_nonneg J)
      _ ≤ J ^ 2 * (Cres * Real.sqrt (Real.log (Real.log (n : ℝ)))) ^ 2 :=
        mul_le_mul_of_nonneg_left hresidualSq (sq_nonneg J)
  have heta : 0 ≤ etaKick n r expansion := by
    change 0 ≤ Real.sqrt (r : ℝ) * expansion / (n : ℝ)
    exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hExpansion) (Nat.cast_nonneg n)
  have hdistSq := trainableDistanceSq_simultaneousStep center
    (populationGradient fixed center target.eval) (etaKick n r expansion)
  have hdistUpper :
      (etaKick n r expansion) ^ 2 *
          trainableNormSq (populationGradient fixed center target.eval) ≤
        ((|etaKick n r expansion| * J *
          (Cres * Real.sqrt (Real.log (Real.log (n : ℝ))))) ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hgradSmall (sq_nonneg (etaKick n r expansion))
    calc
      _ ≤ (etaKick n r expansion) ^ 2 *
          (J ^ 2 * (Cres * Real.sqrt (Real.log (Real.log (n : ℝ)))) ^ 2) := hmul
      _ = (|etaKick n r expansion| * J *
          (Cres * Real.sqrt (Real.log (Real.log (n : ℝ))))) ^ 2 := by
        rw [show (etaKick n r expansion) ^ 2 = |etaKick n r expansion| ^ 2 by
          rw [sq_abs]]
        ring
  have hmove : trainableEuclideanDistance center
      (simultaneousStep center (populationGradient fixed center target.eval)
        (etaKick n r expansion)) ≤
      |etaKick n r expansion| * J *
        (Cres * Real.sqrt (Real.log (Real.log (n : ℝ)))) := by
    rw [trainableEuclideanDistance_eq_sqrt_trainableDistanceSq, hdistSq]
    have hnonneg : 0 ≤ |etaKick n r expansion| * J *
        (Cres * Real.sqrt (Real.log (Real.log (n : ℝ)))) := by positivity
    calc
      Real.sqrt ((etaKick n r expansion) ^ 2 *
          trainableNormSq (populationGradient fixed center target.eval)) ≤
          Real.sqrt ((|etaKick n r expansion| * J *
            (Cres * Real.sqrt (Real.log (Real.log (n : ℝ))))) ^ 2) :=
        Real.sqrt_le_sqrt hdistUpper
      _ = |etaKick n r expansion| * J *
          (Cres * Real.sqrt (Real.log (Real.log (n : ℝ)))) := by
        rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hnonneg]
  have hstep :
      initializedFirstPostEntryPoint target (etaKick n r expansion) etaInfinity sample =
        simultaneousStep center (populationGradient fixed center target.eval)
          (etaKick n r expansion) := by
    unfold initializedFirstPostEntryPoint
    simpa only [initializedPopulationGradientRun, ScheduledMMNNRun.postEntryTrajectory] using
      exactPopulationGradientRun_first_update fixed target
        (etaKick n r expansion) etaInfinity center
  have hmove' : trainableEuclideanDistance center
      (initializedFirstPostEntryPoint target (etaKick n r expansion) etaInfinity sample) ≤
      |etaKick n r expansion| * J *
        (Cres * Real.sqrt (Real.log (Real.log (n : ℝ)))) := by
    rw [hstep]
    exact hmove
  have hrate : etaKick n r expansion * Real.sqrt (n : ℝ) =
      Real.sqrt (r : ℝ) * expansion / Real.sqrt (n : ℝ) := by
    have hsqrtPos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnreal
    have hsquare : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
      Real.mul_self_sqrt hnreal.le
    have hwidth := width_mul_etaKick (n := n) (r := r) expansion
      (by omega : n ≠ 0)
    calc
      etaKick n r expansion * Real.sqrt (n : ℝ) =
          ((n : ℝ) * etaKick n r expansion) / Real.sqrt (n : ℝ) := by
        apply (eq_div_iff hsqrtPos.ne').2
        calc
          (etaKick n r expansion * Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) =
              etaKick n r expansion *
                (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
          _ = etaKick n r expansion * (n : ℝ) := by rw [hsquare]
          _ = (n : ℝ) * etaKick n r expansion := by ring
      _ = Real.sqrt (r : ℝ) * expansion / Real.sqrt (n : ℝ) := by rw [hwidth]
  have hfinal :
      |etaKick n r expansion| * J *
          (Cres * Real.sqrt (Real.log (Real.log (n : ℝ)))) ≤
        (4 * Cfield * Cres) * Real.sqrt (r : ℝ) * expansion /
          Real.sqrt (n : ℝ) * (1 + Real.log (n : ℝ)) *
            Real.sqrt (Real.log (Real.log (n : ℝ))) := by
    rw [abs_of_nonneg heta]
    calc
      etaKick n r expansion * J *
          (Cres * Real.sqrt (Real.log (Real.log (n : ℝ)))) ≤
          etaKick n r expansion *
            (4 * Cfield * Real.sqrt (n : ℝ) * (1 + Real.log (n : ℝ))) *
            (Cres * Real.sqrt (Real.log (Real.log (n : ℝ)))) := by
        gcongr
      _ = (4 * Cfield * Cres) * Real.sqrt (r : ℝ) * expansion /
          Real.sqrt (n : ℝ) * (1 + Real.log (n : ℝ)) *
            Real.sqrt (Real.log (Real.log (n : ℝ))) := by
        calc
          _ = 4 * Cfield * Cres * (etaKick n r expansion * Real.sqrt (n : ℝ)) *
              (1 + Real.log (n : ℝ)) *
                Real.sqrt (Real.log (Real.log (n : ℝ))) := by ring
          _ = _ := by rw [hrate]; ring
  exact le_trans hmove' hfinal

/-- The scalar multiplier in the sharp first-kick estimate tends to zero for
the manuscript logarithmic-rank/power schedule.  This is the formal `o(1)`
step; the finite-sample movement estimate is
`initializedFirstKick_trainableDistance_le_of_paperCaps` above.
-/
theorem tendsto_logarithmicFirstKickDisplacementScale
    {R lambda : ℝ} (hR : 2 ≤ R) :
    Tendsto (fun n : ℕ ↦
      Real.sqrt (logarithmicHiddenRank R n) *
        (Real.log (n : ℝ)) ^ lambda * (1 + Real.log (n : ℝ)) *
          Real.sqrt (Real.log (Real.log (n : ℝ))) /
            Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
  let P : ℝ := R / 2 + lambda + 2
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall := isLittleO_log_rpow_rpow_atTop P
    (by norm_num : (0 : ℝ) < 1 / 2)
  have hpolyR : Tendsto (fun x : ℝ ↦ (Real.log x) ^ P / x ^ (1 / 2 : ℝ))
      atTop (𝓝 0) := hsmall.tendsto_div_nhds_zero
  have hpoly : Tendsto (fun n : ℕ ↦
      (Real.log (n : ℝ)) ^ P / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
    have hpolyCast : Tendsto
        (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ P / (n : ℝ) ^ (1 / 2 : ℝ))
        atTop (𝓝 0) := hpolyR.comp tendsto_natCast_atTop_atTop
    simpa only [Real.sqrt_eq_rpow] using hpolyCast
  have hlarge := hlog.eventually (eventually_ge_atTop (1 : ℝ))
  have hrankPoly : ∀ᶠ n : ℕ in atTop,
      (logarithmicHiddenRank R n : ℝ) ≤ 2 * (Real.log (n : ℝ)) ^ R := by
    filter_upwards [hlog.eventually (eventually_ge_atTop 1)] with n hell
    have hpow : 1 ≤ (Real.log (n : ℝ)) ^ R := by
      exact Real.one_le_rpow hell (by linarith : 0 ≤ R)
    unfold logarithmicHiddenRank
    have hceil : (Nat.ceil ((Real.log (n : ℝ)) ^ R) : ℝ) <
        (Real.log (n : ℝ)) ^ R + 1 :=
      Nat.ceil_lt_add_one (Real.rpow_nonneg (by positivity) _)
    linarith
  have hupperT : Tendsto (fun n : ℕ ↦
      (2 * Real.sqrt 2) *
        ((Real.log (n : ℝ)) ^ P / Real.sqrt (n : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds.mul hpoly : Tendsto (fun n : ℕ ↦
        (2 * Real.sqrt 2) *
          ((Real.log (n : ℝ)) ^ P / Real.sqrt (n : ℝ))) atTop (𝓝 ((2 * Real.sqrt 2) * 0)))
  apply squeeze_zero'
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hnreal : 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hlognonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hnreal
    positivity
  · filter_upwards [hlarge, hrankPoly, eventually_ge_atTop 2] with n hn hrankn hn2
    let ell := Real.log (n : ℝ)
    let q := Real.log ell
    have hnreal : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hell : 1 ≤ ell := by simpa only [ell] using hn
    have hellNonneg : 0 ≤ ell := le_trans (by norm_num) hell
    have hsqrtq : Real.sqrt q ≤ ell := by
      apply Real.sqrt_le_iff.mpr
      constructor
      · exact hellNonneg
      · dsimp [q, ell]
        have hlogle : Real.log ell ≤ ell := Real.log_le_self (by linarith)
        nlinarith
    have honePlus : 1 + ell ≤ 2 * ell := by linarith
    have hellPos : 0 < ell := lt_of_lt_of_le zero_lt_one hell
    have hmulRpow (a b : ℝ) : ell ^ a * ell ^ b = ell ^ (a + b) := by
      rw [← Real.rpow_add hellPos]
    have hmulOne (a : ℝ) : ell ^ a * ell = ell ^ (a + 1) := by
      calc
        ell ^ a * ell = ell ^ a * ell ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = ell ^ (a + 1) := hmulRpow a 1
    have hrankRoot : Real.sqrt (logarithmicHiddenRank R n) ≤
        Real.sqrt 2 * ell ^ (R / 2) := by
      calc
        Real.sqrt (logarithmicHiddenRank R n) ≤
            Real.sqrt (2 * ell ^ R) := Real.sqrt_le_sqrt hrankn
        _ = Real.sqrt 2 * ell ^ (R / 2) := by
          rw [Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ))]
          calc
            Real.sqrt 2 * Real.sqrt (ell ^ R) =
                Real.sqrt 2 * (ell ^ R) ^ (1 / 2 : ℝ) := by
              congr 1
              rw [Real.sqrt_eq_rpow]
            _ = Real.sqrt 2 * ell ^ (R / 2) := by
              congr 1
              rw [← Real.rpow_mul hellNonneg]
              congr 1
              ring
    have hpower : (ell ^ lambda * ell * ell) * ell ^ (R / 2) = ell ^ P := by
      calc
        _ = (ell ^ lambda * ell) * ell * ell ^ (R / 2) := by ring
        _ = (ell ^ (lambda + 1) * ell) * ell ^ (R / 2) := by
          rw [hmulOne lambda]
        _ = ell ^ (lambda + 1 + 1) * ell ^ (R / 2) := by
          rw [hmulOne (lambda + 1)]
        _ = ell ^ (lambda + 1 + 1 + R / 2) := hmulRpow (lambda + 1 + 1) (R / 2)
        _ = ell ^ P := by
          rw [show lambda + 1 + 1 + R / 2 = P by dsimp [P]; ring]
    have hsequence :
        Real.sqrt (logarithmicHiddenRank R n) * ell ^ lambda *
          (1 + ell) * Real.sqrt q / Real.sqrt (n : ℝ) ≤
        (2 * Real.sqrt 2) * (ell ^ P / Real.sqrt (n : ℝ)) := by
      calc
        _ ≤ (Real.sqrt 2 * ell ^ (R / 2)) * ell ^ lambda *
            (2 * ell) * ell / Real.sqrt (n : ℝ) := by
              rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hnreal)
                (Real.sqrt_pos.mpr hnreal)]
              gcongr
        _ = (2 * Real.sqrt 2) * (ell ^ lambda * ell * ell) *
            ell ^ (R / 2) / Real.sqrt (n : ℝ) := by ring
        _ = (2 * Real.sqrt 2) *
            ((ell ^ lambda * ell * ell) * ell ^ (R / 2)) / Real.sqrt (n : ℝ) := by
          ring
        _ = (2 * Real.sqrt 2) * (ell ^ P / Real.sqrt (n : ℝ)) := by
          rw [hpower]
          ring
    simpa only [ell, q] using hsequence
  · exact hupperT

end

end MMNNTrain
