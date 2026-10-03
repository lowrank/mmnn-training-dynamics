import MMNNTrain.Model.Calculus.PopulationLossTrainableBallRegularity
import MMNNTrain.Model.Calculus.PopulationLossSimultaneousStepTaylor
import MMNNTrain.Paper.RegularityBall

/-!
# First-exit closure for a stopped gradient candidate segment

The curvature estimate is available only while the loss is at most twice its
initial budget. A first crossing of that level would contradict the Taylor
bound on the prefix before the crossing.
-/

namespace MMNNTrain

open Set MeasureTheory

noncomputable section

/-- A continuous path cannot first cross `2 * E` if every prefix below that
level ends at or below `E`. -/
private theorem continuous_candidate_loss_le_two_of_prefix_taylor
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
  have hcrossingsCompact : IsCompact crossings :=
    isCompact_Icc.inter_right (isClosed_singleton.preimage hf)
  have hcrossingsNonempty : crossings.Nonempty := by
    have himage := (intermediate_value_Icc hs.1 hf.continuousOn)
      (show 2 * E ∈ Icc (f 0) (f s) by constructor <;> linarith)
    obtain ⟨u, hu, hfu⟩ := himage
    exact ⟨u, hu, hfu⟩
  obtain ⟨first, hfirst, hmin⟩ := hcrossingsCompact.exists_isMinOn
    hcrossingsNonempty continuous_id.continuousOn
  have hfirstIcc : first ∈ Icc 0 s := hfirst.1
  have hfirstValue : f first = 2 * E := hfirst.2
  have hprefixLoss : ∀ u ∈ Icc 0 first, f u ≤ 2 * E := by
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
  have hfirstLow := hprefix first hfirstGlobal hprefixLoss
  linarith

/-- The explicit trainable-ball Jacobian and Hessian bounds close the loss-cap
bootstrap on the whole negative gradient candidate segment and give true
half descent at its endpoint. -/
theorem populationLoss_gradientStep_halfDescent_of_trainableBallCaps_firstExit
    {n r : ℕ} (fixed : FixedParameters n r)
    (center parameters : TrainableParameters n r)
    {target : ℝ → ℝ} (htarget : Continuous target)
    (radius centerOutputCap rowEnergy E eta : ℝ)
    (hradius : 0 ≤ radius) (hcenterCap : 0 ≤ centerOutputCap)
    (houtput : ∀ k, |center.outputAmplitude k| ≤ centerOutputCap)
    (hrow : ∀ k, (∑ i, fixed.outerWeight k i ^ 2) ≤ rowEnergy)
    (hE : 0 < E) (heta : 0 ≤ eta)
    (hstart : populationLoss fixed parameters target ≤ E)
    (hsegment : ∀ u ∈ Icc (-eta) 0,
      trainableEuclideanDistance center
        (parameterPerturb parameters (populationGradient fixed parameters target) u) ≤ radius)
    (hstable : eta * populationLossDirectionalRegularityBound E
      (trainableBallJacobianCap n (centerOutputCap + radius) rowEnergy)
      (trainableBallHessianCap n (centerOutputCap + radius) rowEnergy) ≤ 1) :
    (∀ u ∈ Icc (-eta) 0,
      populationLoss fixed
        (parameterPerturb parameters (populationGradient fixed parameters target) u)
        target ≤ 2 * E) ∧
      populationLoss fixed
        (simultaneousStep parameters (populationGradient fixed parameters target) eta)
        target ≤ populationLoss fixed parameters target - eta / 2 *
          trainableNormSq (populationGradient fixed parameters target) := by
  let gradient := populationGradient fixed parameters target
  let C := populationLossDirectionalRegularityBound E
    (trainableBallJacobianCap n (centerOutputCap + radius) rowEnergy)
    (trainableBallHessianCap n (centerOutputCap + radius) rowEnergy)
  let q := trainableNormSq gradient
  let f : ℝ → ℝ := fun s ↦ populationLoss fixed (parameterPerturb parameters gradient (-s)) target
  have hq : 0 ≤ q := trainableNormSq_nonneg gradient
  have hHf : 0 ≤ trainableBallHessianCap n (centerOutputCap + radius) rowEnergy := by
    dsimp only [trainableBallHessianCap, trainableBallPhaseCap]
    positivity
  have hC : 0 ≤ C := populationLossDirectionalRegularityBound_nonneg _ _ _ hHf
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun s ↦
    (hasDerivAt_populationLoss_parameterPerturb_along_line
      fixed parameters gradient htarget (-s)).continuousAt.comp
        ((hasDerivAt_id' s).neg).continuousAt
  have hfzero : f 0 ≤ E := by simpa only [f, neg_zero, parameterPerturb_zero] using hstart
  have hprefix (s : ℝ) (hs : s ∈ Icc 0 eta)
      (hcap : ∀ v ∈ Icc 0 s, f v ≤ 2 * E) : f s ≤ E := by
    have hcurvature : ∀ u ∈ Icc (-s) 0,
        populationLossLineSecondVariationAlong fixed parameters gradient target u ≤ C * q := by
      intro u hu
      have huGlobal : u ∈ Icc (-eta) 0 := by
        constructor
        · linarith [hs.2, hu.1]
        · exact hu.2
      have hminus : -u ∈ Icc 0 s := by constructor <;> linarith [hu.1, hu.2]
      simpa only [C, q, gradient] using
        populationLossLineSecondVariationAlong_le_of_trainableBallCaps
          fixed center parameters gradient htarget radius centerOutputCap rowEnergy E u
          hradius hcenterCap houtput hrow hE.le (hsegment u huGlobal)
            (by simpa only [f, neg_neg] using hcap (-u) hminus)
    have hTaylor := populationLoss_populationGradientStep_le_of_lineSecondVariation_le
      fixed parameters htarget s (C * q) hs.1 (by simpa only [gradient] using hcurvature)
    have hscale : s * C ≤ 1 :=
      (mul_le_mul_of_nonneg_right hs.2 hC).trans hstable
    have hproduct : 0 ≤ (1 - s * C) * (s * q) :=
      mul_nonneg (by linarith) (mul_nonneg hs.1 hq)
    have hend : f s ≤ populationLoss fixed parameters target - s * q +
        s ^ 2 * (C * q) / 2 := by
      simpa only [f, gradient, ← parameterPerturb_neg_eq_simultaneousStep] using hTaylor
    have hquad : s ^ 2 * (C * q) ≤ s * q := by nlinarith [hproduct]
    have hsq : 0 ≤ s * q := mul_nonneg hs.1 hq
    linarith
  have hcap := continuous_candidate_loss_le_two_of_prefix_taylor
    f eta E hE hf hfzero hprefix
  have hnegative : ∀ u ∈ Icc (-eta) 0,
      populationLoss fixed (parameterPerturb parameters gradient u) target ≤ 2 * E := by
    intro u hu
    have hminus : -u ∈ Icc 0 eta := by constructor <;> linarith [hu.1, hu.2]
    simpa only [f, neg_neg] using hcap (-u) hminus
  have hcurvature : ∀ u ∈ Icc (-eta) 0,
      populationLossLineSecondVariationAlong fixed parameters gradient target u ≤ C * q := by
    intro u hu
    simpa only [C, q, gradient] using
      populationLossLineSecondVariationAlong_le_of_trainableBallCaps
        fixed center parameters gradient htarget radius centerOutputCap rowEnergy E u
        hradius hcenterCap houtput hrow hE.le (hsegment u hu) (hnegative u hu)
  have hTaylor := populationLoss_populationGradientStep_le_of_lineSecondVariation_le
    fixed parameters htarget eta (C * q) heta (by simpa only [gradient] using hcurvature)
  have hproduct : 0 ≤ (1 - eta * C) * (eta * q) :=
    mul_nonneg (by linarith [hstable]) (mul_nonneg heta hq)
  constructor
  · simpa only [gradient] using hnegative
  · have hquad : eta ^ 2 * (C * q) ≤ eta * q := by nlinarith [hproduct]
    simpa only [gradient, q] using (show
      populationLoss fixed (simultaneousStep parameters gradient eta) target ≤
        populationLoss fixed parameters target - eta / 2 * q by linarith)

/-- Generic regularity-ball form of the stopped candidate-line closure and
half-descent estimate. This is the candidate-line step in `thm: post entry
closure`, using the network regularity certificate of `prop: regularity ball`.
-/
theorem populationLoss_gradientStep_halfDescent_of_regularityBall_firstExit
    {n r : ℕ} (fixed : FixedParameters n r)
    (center parameters : TrainableParameters n r)
    {target : ℝ → ℝ} (htarget : Continuous target)
    (radius E eta J Hf : ℝ)
    (hE : 0 < E) (heta : 0 ≤ eta) (hJ : 0 ≤ J) (hHf : 0 ≤ Hf)
    (hregularity : NetworkRegularityOnTrainableBall fixed center radius J Hf)
    (hstart : populationLoss fixed parameters target ≤ E)
    (hsegment : ∀ u ∈ Icc (-eta) 0,
      trainableEuclideanDistance center
        (parameterPerturb parameters (populationGradient fixed parameters target) u) ≤ radius)
    (hstable : eta * populationLossDirectionalRegularityBound E J Hf ≤ 1) :
    (∀ u ∈ Icc (-eta) 0,
      populationLoss fixed
        (parameterPerturb parameters (populationGradient fixed parameters target) u)
        target ≤ 2 * E) ∧
      populationLoss fixed
        (simultaneousStep parameters (populationGradient fixed parameters target) eta)
        target ≤ populationLoss fixed parameters target - eta / 2 *
          trainableNormSq (populationGradient fixed parameters target) := by
  let gradient := populationGradient fixed parameters target
  let C := populationLossDirectionalRegularityBound E J Hf
  let q := trainableNormSq gradient
  let f : ℝ → ℝ := fun s ↦ populationLoss fixed
    (parameterPerturb parameters gradient (-s)) target
  have hq : 0 ≤ q := trainableNormSq_nonneg gradient
  have hC : 0 ≤ C := populationLossDirectionalRegularityBound_nonneg E J Hf hHf
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun s ↦
    (hasDerivAt_populationLoss_parameterPerturb_along_line
      fixed parameters gradient htarget (-s)).continuousAt.comp
        ((hasDerivAt_id' s).neg).continuousAt
  have hfzero : f 0 ≤ E := by
    simpa only [f, neg_zero, parameterPerturb_zero] using hstart
  have hprefix (s : ℝ) (hs : s ∈ Icc 0 eta)
      (hcap : ∀ v ∈ Icc 0 s, f v ≤ 2 * E) : f s ≤ E := by
    have hcurvature : ∀ u ∈ Icc (-s) 0,
        populationLossLineSecondVariationAlong fixed parameters gradient target u ≤ C * q := by
      intro u hu
      have huGlobal : u ∈ Icc (-eta) 0 := by
        constructor
        · linarith [hs.2, hu.1]
        · exact hu.2
      have hminus : -u ∈ Icc 0 s := by constructor <;> linarith [hu.1, hu.2]
      simpa only [C, q, gradient, populationLossDirectionalRegularityBound] using
        populationLossLineSecondVariationAlong_le_of_mem_regularityBall
          fixed center parameters gradient htarget radius E J Hf u hE.le hJ hHf
          hregularity (hsegment u huGlobal)
          (by simpa only [f, neg_neg] using hcap (-u) hminus)
    have hTaylor := populationLoss_populationGradientStep_le_of_lineSecondVariation_le
      fixed parameters htarget s (C * q) hs.1 (by simpa only [gradient] using hcurvature)
    have hscale : s * C ≤ 1 :=
      (mul_le_mul_of_nonneg_right hs.2 hC).trans hstable
    have hproduct : 0 ≤ (1 - s * C) * (s * q) :=
      mul_nonneg (by linarith) (mul_nonneg hs.1 hq)
    have hend : f s ≤ populationLoss fixed parameters target - s * q +
        s ^ 2 * (C * q) / 2 := by
      simpa only [f, gradient, ← parameterPerturb_neg_eq_simultaneousStep] using hTaylor
    have hquad : s ^ 2 * (C * q) ≤ s * q := by nlinarith [hproduct]
    have hsq : 0 ≤ s * q := mul_nonneg hs.1 hq
    linarith
  have hcap := continuous_candidate_loss_le_two_of_prefix_taylor
    f eta E hE hf hfzero hprefix
  have hnegative : ∀ u ∈ Icc (-eta) 0,
      populationLoss fixed (parameterPerturb parameters gradient u) target ≤ 2 * E := by
    intro u hu
    have hminus : -u ∈ Icc 0 eta := by constructor <;> linarith [hu.1, hu.2]
    simpa only [f, neg_neg] using hcap (-u) hminus
  have hcurvature : ∀ u ∈ Icc (-eta) 0,
      populationLossLineSecondVariationAlong fixed parameters gradient target u ≤ C * q := by
    intro u hu
    simpa only [C, q, gradient, populationLossDirectionalRegularityBound] using
      populationLossLineSecondVariationAlong_le_of_mem_regularityBall
        fixed center parameters gradient htarget radius E J Hf u hE.le hJ hHf
        hregularity (hsegment u hu) (hnegative u hu)
  have hTaylor := populationLoss_populationGradientStep_le_of_lineSecondVariation_le
    fixed parameters htarget eta (C * q) heta (by simpa only [gradient] using hcurvature)
  have hproduct : 0 ≤ (1 - eta * C) * (eta * q) :=
    mul_nonneg (by linarith [hstable]) (mul_nonneg heta hq)
  constructor
  · simpa only [gradient] using hnegative
  · have hquad : eta ^ 2 * (C * q) ≤ eta * q := by nlinarith [hproduct]
    simpa only [gradient, q] using (show
      populationLoss fixed (simultaneousStep parameters gradient eta) target ≤
        populationLoss fixed parameters target - eta / 2 * q by linarith)

#print axioms populationLoss_gradientStep_halfDescent_of_regularityBall_firstExit

end

end MMNNTrain
