import MMNNTrain.Initialization.EntryKick.Fields.InitializationPostKickMixedAnalyticCurveNetSchedule
import MMNNTrain.Initialization.EntryKick.Fields.InitializationPostKickAnalyticCurveNetGoodEvent
import MMNNTrain.Initialization.EntryKick.Covariance.InitializationPostKickAnalyticCurveNetParametrixRidge
import MMNNTrain.Initialization.EntryKick.Schedules.InitializationPostKickRefinedPhysicalShellSafeBudget

/-!
# The mixed renewal net controls its single-curve diagonal

Every single-curve covariance test is the diagonal case of the already
calibrated mixed old/new product net.  This transfers its inverse-power
Hoeffding schedule directly to the analytic-kernel shell.
-/

namespace MMNNTrain

open Filter MeasureTheory Topology

noncomputable section

private theorem postKickMixedCurveCovarianceKernelDeviation_same
    {n r : ℕ} (Theta : ℝ → Fin r → ℝ)
    (rows : Fin n → ℝ × (Fin r → ℝ)) (x y : ℝ) :
    postKickMixedCurveCovarianceKernelDeviation Theta Theta rows x y =
      postKickFixedCurveCovarianceKernelDeviation Theta rows x y := by
  simp [postKickMixedCurveCovarianceKernelDeviation,
    postKickMixedCurveEmpiricalCovarianceKernel,
    postKickFixedCurveCovarianceKernelDeviation,
    postKickFixedCurveEmpiricalCovarianceKernel,
    postKickFixedCurveCovarianceRow,
    postKickMixedCurvePopulationGaussianKernel,
    postKickPopulationGaussianCovarianceKernel,
    postKickHiddenCurveChordSq]

/-- A one-curve Taylor-grid failure is contained in the mixed event by
choosing the same grid index for the new and old curve. -/
theorem measureReal_initializationPostKickFiniteCurveNetEndpointGridBadEvent_le_mixedFailureBudget
    {n r d L N : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N)
    (radius step epsilon : ℝ) (hepsilon : 0 ≤ epsilon) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (initializationPostKickFiniteCurveNetEndpointGridBadEvent
        (n := n) (N := N)
        (postKickAnalyticTaylorCoefficientGrid r d L radius step) epsilon) ≤
      postKickMixedAnalyticCurveNetFailureBudget n r d L N epsilon := by
  let net := postKickAnalyticTaylorCoefficientGrid r d L radius step
  let single := initializationPostKickFiniteCurveNetEndpointGridBadEvent
    (n := n) (N := N) net epsilon
  let mixed := initializationPostKickMixedAnalyticCurveNetBadEvent
    n r d L N radius radius step epsilon
  have hsubset : single ⊆ mixed := by
    intro z hz
    change initializationOuterFeatureMatrix n r z ∈
      postKickFiniteCurveNetEndpointGridBadEvent net epsilon at hz
    change initializationOuterFeatureMatrix n r z ∈
      ⋃ ijq :
          (analyticCoefficientGridIndex (r * (d + 1)) L ×
            analyticCoefficientGridIndex (r * (d + 1)) L) ×
              ↑(compactifiedChordEndpointGrid N),
        {rows | epsilon <
          |postKickMixedCurveCovarianceKernelDeviation
            (postKickAnalyticTaylorCoefficientGrid r d L radius step ijq.1.1)
            (postKickAnalyticTaylorCoefficientGrid r d L radius step ijq.1.2)
            rows ijq.2.1.1 ijq.2.1.2|}
    rcases Set.mem_iUnion.mp hz with ⟨⟨i, q⟩, hiq⟩
    refine Set.mem_iUnion.mpr ⟨((i, i), q), ?_⟩
    simpa only [postKickMixedCurveCovarianceKernelDeviation_same] using hiq
  have htail :=
    measureReal_initializationPostKickMixedAnalyticCurveNetBadEvent_le
      (d := d) (L := L) hn hr hN radius radius step hepsilon
  calc
    (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real single ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real mixed :=
      measureReal_mono hsubset (measure_ne_top _ _)
    _ ≤ postKickMixedAnalyticCurveNetFailureBudget n r d L N epsilon := by
      simpa only [mixed] using htail

/-- At logarithmic hidden rank, the selected polynomial Taylor grid and
`n^25` source mesh inherit the explicit mixed-net inverse-power failure
charge on their single-curve diagonal. -/
theorem eventually_measureReal_initializationPostKickFiniteCurveNetEndpointGridBadEvent_le_renewalSchedule
    (K M N₀ D : ℕ) {R : ℝ} (hR : 0 < R) (radius step : ℕ → ℝ) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let d := analyticCurveNetTaylorDegree (K + M + N₀ + D + 2) n
      let L := analyticCurveNetPolynomialGridParameter (K + M + 2) n
      let N := n ^ 25 - 1
      let epsilon := postKickMixedRenewalHoeffdingAccuracy n
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostKickFiniteCurveNetEndpointGridBadEvent
          (n := n) (N := N)
          (postKickAnalyticTaylorCoefficientGrid r d L (radius n) (step n))
          epsilon) ≤ Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 5) / 4)) := by
  have hbudget :=
    eventually_postKickMixedAnalyticCurveNetFailureBudget_renewalSchedule_le
      K M N₀ D hR.le
  have hrank : ∀ᶠ n : ℕ in atTop, 1 ≤ logarithmicHiddenRank R n :=
    (tendsto_logarithmicHiddenRank_atTop hR).eventually
      (eventually_ge_atTop 1)
  filter_upwards [eventually_ge_atTop 2, hrank, hbudget] with n hn hrank hbudget
  dsimp only at hbudget ⊢
  let r := logarithmicHiddenRank R n
  let d := analyticCurveNetTaylorDegree (K + M + N₀ + D + 2) n
  let L := analyticCurveNetPolynomialGridParameter (K + M + 2) n
  let N := n ^ 25 - 1
  let epsilon := postKickMixedRenewalHoeffdingAccuracy n
  have hr : r ≠ 0 := by dsimp only [r]; omega
  have hN : 0 < N := by
    dsimp only [N]
    have : 1 < n ^ 25 := Nat.one_lt_pow (by omega) (by omega)
    omega
  have hepsilon : 0 ≤ epsilon := by
    dsimp only [epsilon, postKickMixedRenewalHoeffdingAccuracy]
    positivity
  have hsingle :=
    measureReal_initializationPostKickFiniteCurveNetEndpointGridBadEvent_le_mixedFailureBudget
      (d := d) (L := L) (show n ≠ 0 by omega) hr hN
      (radius n) (step n) epsilon hepsilon
  simpa only [r, d, L, N, epsilon] using hsingle.trans hbudget

/-- The single-curve operator error is bounded by the mixed renewal passoff.
The latter takes maxima over both old and new Taylor curves. -/
theorem initializationPostKickAnalyticCurveNetOperatorError_le_mixedPassoff
    {n r d L N : ℕ} (target : RealTrigPolynomial)
    {B A W H step epsilon expansion : ℝ}
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hstep : 0 ≤ step) :
    initializationPostKickAnalyticCurveNetOperatorError
        n r d L N B A W H step epsilon target expansion ≤
      epsilon +
        ((r : ℝ) * W + postKickMixedAnalyticCurveCommonEnvelope
            target n r d L B A W H step expansion / 3) *
          (2 * postKickMixedAnalyticCurveCommonApproximationError
              target n r d B A W H step expansion +
            postKickMixedAnalyticCurveCommonLipschitz
              target n r d L B A W H step expansion * (4 / N)) := by
  let P := postFirstKickHiddenWeightCoordinateUpper
    n r B A W H target expansion
  let Rnew := initializationPostFirstKickAnalyticTaylorCoefficientRadius
    n r B A W H target expansion
  let C := postKickAnalyticCurveCommonEnvelope n r d L P Rnew step
  let Cm := postKickMixedAnalyticCurveCommonEnvelope
    target n r d L B A W H step expansion
  let K := postKickAnalyticCurveGridLipschitz r d L Rnew step
  let Km := postKickMixedAnalyticCurveCommonLipschitz
    target n r d L B A W H step expansion
  let E := postKickAnalyticCurveGridApproximationError n r d P step
  let Em := postKickMixedAnalyticCurveCommonApproximationError
    target n r d B A W H step expansion
  have hP : 0 ≤ P := postFirstKickHiddenWeightCoordinateUpper_nonneg
    n r B A W H target expansion hB hA hW hH
  have hRnew : 0 ≤ Rnew := by
    dsimp only [Rnew, initializationPostFirstKickAnalyticTaylorCoefficientRadius]
    exact (show 0 ≤ ((n : ℝ) + 1) * P by positivity).trans (le_max_left _ _)
  have hC0 : 0 ≤ C := by
    dsimp only [C, postKickAnalyticCurveCommonEnvelope]
    exact (show 0 ≤ ((n : ℝ) + 1) * P by positivity).trans (le_max_left _ _)
  have hK0 : 0 ≤ K := by
    dsimp only [K, postKickAnalyticCurveGridLipschitz]
    positivity
  have hE0 : 0 ≤ E := by
    dsimp only [E, postKickAnalyticCurveGridApproximationError]
    positivity
  have hC : C ≤ Cm := by
    dsimp only [C, Cm, postKickAnalyticCurveCommonEnvelope,
      postKickMixedAnalyticCurveCommonEnvelope]
    apply max_le
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))
  have hK : K ≤ Km := by
    dsimp only [K, Km, postKickMixedAnalyticCurveCommonLipschitz]
    exact le_max_left _ _
  have hE : E ≤ Em := by
    dsimp only [E, Em, postKickMixedAnalyticCurveCommonApproximationError]
    exact le_max_left _ _
  have hfactor0 : 0 ≤ (r : ℝ) * W + C / 3 := by positivity
  have hfactor : (r : ℝ) * W + C / 3 ≤ (r : ℝ) * W + Cm / 3 := by
    linarith
  have hfactorM0 : 0 ≤ (r : ℝ) * W + Cm / 3 := by linarith
  have hterm0 : 0 ≤ 2 * E + K * (4 / (N : ℝ)) := by positivity
  have hterm : 2 * E + K * (4 / (N : ℝ)) ≤
      2 * Em + Km * (4 / (N : ℝ)) := by
    have hKterm := mul_le_mul_of_nonneg_right hK
      (by positivity : 0 ≤ (4 : ℝ) / N)
    linarith
  have hmul := mul_le_mul hfactor hterm hterm0 hfactorM0
  change epsilon + ((r : ℝ) * W + C / 3) *
      (2 * E + K * (4 / (N : ℝ))) ≤
    epsilon + ((r : ℝ) * W + Cm / 3) *
      (2 * Em + Km * (4 / (N : ℝ)))
  simpa only [add_comm] using add_le_add_left hmul epsilon

/-- Keep the inverse-power accuracy supplied by the mixed renewal passoff,
rather than replacing it by a fixed localized-shell threshold. -/
theorem eventually_initializationPostKickAnalyticCurveNetOperatorError_le_twiceRenewalAccuracy
    (target : RealTrigPolynomial) (Dnet : ℕ) {R Dtail : ℝ}
    (hDtail : 0 ≤ Dtail) (expansion : ℕ → ℝ)
    (hexpansion : ∀ᶠ n : ℕ in atTop, |expansion n| ≤ (n : ℝ)) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let δ := logarithmicTailTolerance n Dtail
      let B := fullEntryGaussianTrainableThreshold n r δ
      let W := fullEntryGaussianOuterThreshold n r δ
      let d := analyticCurveNetTaylorDegree (41 + Dnet) n
      let L := analyticCurveNetPolynomialGridParameter 40 n
      let step := postKickMixedAnalyticCurveCanonicalStep
        target n r L B B W B (expansion n)
      initializationPostKickAnalyticCurveNetOperatorError
        n r d L (n ^ 25 - 1) B B W B step
          (postKickMixedRenewalHoeffdingAccuracy n) target (expansion n) ≤
        2 * postKickMixedRenewalHoeffdingAccuracy n := by
  have hpass := eventually_postKickMixedAnalyticCurvePassoff_le_renewalAccuracy
    target Dnet (R := R) hDtail expansion hexpansion
  filter_upwards [eventually_ge_atTop 2, hpass] with n hn hpass
  dsimp only at hpass ⊢
  let r := logarithmicHiddenRank R n
  let δ := logarithmicTailTolerance n Dtail
  let B := fullEntryGaussianTrainableThreshold n r δ
  let W := fullEntryGaussianOuterThreshold n r δ
  let d := analyticCurveNetTaylorDegree (41 + Dnet) n
  let L := analyticCurveNetPolynomialGridParameter 40 n
  let step := postKickMixedAnalyticCurveCanonicalStep
    target n r L B B W B (expansion n)
  let epsilon := postKickMixedRenewalHoeffdingAccuracy n
  have hB0 : 0 ≤ B := by
    dsimp only [B, fullEntryGaussianTrainableThreshold]
    positivity
  have hW0 : 0 ≤ W := by
    dsimp only [W, fullEntryGaussianOuterThreshold]
    positivity
  have hL : 0 < L := analyticCurveNetPolynomialGridParameter_pos
    (by norm_num) hn
  have hstep : 0 ≤ step := (postKickMixedAnalyticCurveCanonicalStep_pos
    target hB0 hB0 hW0 hB0 hL).le
  have hsingle := initializationPostKickAnalyticCurveNetOperatorError_le_mixedPassoff
    target (n := n) (r := r) (d := d) (L := L) (N := n ^ 25 - 1)
      (B := B) (A := B) (W := W) (H := B) (step := step)
      (epsilon := epsilon) (expansion := expansion n)
      hB0 hB0 hW0 hB0 hstep
  dsimp only [r, d, L, B, W, step, epsilon] at hpass hsingle ⊢
  linarith

/-- At the manuscript logarithmic-rank schedule, the empirical covariance
comparison error meets the `1/128` localized-shell threshold. -/
theorem eventually_initializationPostKickAnalyticCurveNetOperatorError_le_one_div_128
    (target : RealTrigPolynomial) (Dnet : ℕ) {R Dtail : ℝ}
    (hDtail : 0 ≤ Dtail) (expansion : ℕ → ℝ)
    (hexpansion : ∀ᶠ n : ℕ in atTop, |expansion n| ≤ (n : ℝ)) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let δ := logarithmicTailTolerance n Dtail
      let B := fullEntryGaussianTrainableThreshold n r δ
      let W := fullEntryGaussianOuterThreshold n r δ
      let d := analyticCurveNetTaylorDegree (41 + Dnet) n
      let L := analyticCurveNetPolynomialGridParameter 40 n
      let step := postKickMixedAnalyticCurveCanonicalStep
        target n r L B B W B (expansion n)
      initializationPostKickAnalyticCurveNetOperatorError
        n r d L (n ^ 25 - 1) B B W B step
          (postKickMixedRenewalHoeffdingAccuracy n) target (expansion n) ≤ 1 / 128 := by
  have hbase := eventually_initializationPostKickAnalyticCurveNetOperatorError_le_twiceRenewalAccuracy
    target Dnet (R := R) hDtail expansion hexpansion
  have htend : Tendsto postKickMixedRenewalHoeffdingAccuracy atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(2 : ℝ) / 5)) atTop (𝓝 0)
    simpa only [Function.comp_def, neg_div] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 5)).comp
        tendsto_natCast_atTop_atTop
  filter_upwards [hbase, htend.eventually (Iio_mem_nhds
    (by norm_num : (0 : ℝ) < 1 / 256))] with n hn hsmall
  dsimp only at hn ⊢
  linarith

/-- The selected Taylor grid has both the required inverse-power failure
charge and the localized-shell operator accuracy on one common schedule. -/
theorem eventually_postKickAnalyticCurveNet_diagonalFailure_and_operatorError
    (target : RealTrigPolynomial) (Dnet : ℕ) {R Dtail : ℝ}
    (hR : 0 < R) (hDtail : 0 ≤ Dtail) (expansion : ℕ → ℝ)
    (hexpansion : ∀ᶠ n : ℕ in atTop, |expansion n| ≤ (n : ℝ)) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let δ := logarithmicTailTolerance n Dtail
      let B := fullEntryGaussianTrainableThreshold n r δ
      let W := fullEntryGaussianOuterThreshold n r δ
      let d := analyticCurveNetTaylorDegree (41 + Dnet) n
      let L := analyticCurveNetPolynomialGridParameter 40 n
      let N := n ^ 25 - 1
      let radius := initializationPostFirstKickAnalyticTaylorCoefficientRadius
        n r B B W B target (expansion n)
      let step := postKickMixedAnalyticCurveCanonicalStep
        target n r L B B W B (expansion n)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
          (initializationPostKickFiniteCurveNetEndpointGridBadEvent
            (n := n) (N := N)
            (postKickAnalyticTaylorCoefficientGrid r d L radius step)
            (postKickMixedRenewalHoeffdingAccuracy n)) ≤
        Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 5) / 4)) ∧
      initializationPostKickAnalyticCurveNetOperatorError
        n r d L N B B W B step
          (postKickMixedRenewalHoeffdingAccuracy n) target (expansion n) ≤ 1 / 128 := by
  let radius : ℕ → ℝ := fun n ↦
    let r := logarithmicHiddenRank R n
    let δ := logarithmicTailTolerance n Dtail
    let B := fullEntryGaussianTrainableThreshold n r δ
    let W := fullEntryGaussianOuterThreshold n r δ
    initializationPostFirstKickAnalyticTaylorCoefficientRadius
      n r B B W B target (expansion n)
  let step : ℕ → ℝ := fun n ↦
    let r := logarithmicHiddenRank R n
    let δ := logarithmicTailTolerance n Dtail
    let B := fullEntryGaussianTrainableThreshold n r δ
    let W := fullEntryGaussianOuterThreshold n r δ
    let L := analyticCurveNetPolynomialGridParameter 40 n
    postKickMixedAnalyticCurveCanonicalStep
      target n r L B B W B (expansion n)
  have hnet :=
    eventually_measureReal_initializationPostKickFiniteCurveNetEndpointGridBadEvent_le_renewalSchedule
      38 0 1 Dnet hR radius step
  have herror := eventually_initializationPostKickAnalyticCurveNetOperatorError_le_one_div_128
    target Dnet (R := R) hDtail expansion hexpansion
  filter_upwards [hnet, herror] with n hnet herror
  dsimp only at hnet herror ⊢
  constructor
  · rw [show 39 + Dnet + 2 = 41 + Dnet by omega] at hnet
    simpa only [radius, step, Nat.add_zero, Nat.reduceAdd] using hnet
  · exact herror

/-- The calibrated actual operator error retains every fixed inverse-log
rate after multiplication by the normalized safe parametrix radius. -/
theorem eventually_normalizedShell_weightedAnalyticCurveNetOperatorError_le_logRate
    (target : RealTrigPolynomial) (Dnet : ℕ) {R Dtail K lambda rate tolerance : ℝ}
    (hR : 0 < R) (hDtail : 0 ≤ Dtail) (hK : 0 ≤ K) (hlambda : 0 ≤ lambda)
    (hrate : 0 ≤ rate) (htolerance : 0 < tolerance) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let ell := Real.log (n : ℝ)
      let scale := ell ^ lambda
      let upper := 3 * Real.sqrt (r : ℝ) * scale * ell ^ (2 * K)
      let δ := logarithmicTailTolerance n Dtail
      let B := fullEntryGaussianTrainableThreshold n r δ
      let W := fullEntryGaussianOuterThreshold n r δ
      let d := analyticCurveNetTaylorDegree (41 + Dnet) n
      let L := analyticCurveNetPolynomialGridParameter 40 n
      let step := postKickMixedAnalyticCurveCanonicalStep target n r L B B W B scale
      initializationPostKickAnalyticCurveNetOperatorError
        n r d L (n ^ 25 - 1) B B W B step
          (postKickMixedRenewalHoeffdingAccuracy n) target scale *
        (1 + target.initializationPostFirstKickTargetHardCutoffParametrixNormRadius r upper) ≤
        tolerance * ell ^ (-rate) := by
  have hexpansion : ∀ᶠ n : ℕ in atTop,
      |(Real.log (n : ℝ)) ^ lambda| ≤ (n : ℝ) := by
    have hsmall :=
      (isLittleO_log_rpow_rpow_atTop lambda (by norm_num : (0 : ℝ) < 1)).comp_tendsto
        tendsto_natCast_atTop_atTop
    filter_upwards [hsmall.eventuallyLE] with n hn
    simpa only [Function.comp_def, Real.rpow_one, Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ (n : ℝ) from Nat.cast_nonneg n)] using hn
  have herror := eventually_initializationPostKickAnalyticCurveNetOperatorError_le_twiceRenewalAccuracy
    target Dnet (R := R) hDtail (fun n ↦ (Real.log (n : ℝ)) ^ lambda) hexpansion
  have htolerance := target.eventually_normalizedShell_weightedWidthAccuracy_le_logRate
    hK hlambda (by norm_num : (0 : ℝ) < 2 / 5) hrate htolerance
  have hrank := (tendsto_logarithmicHiddenRank_atTop hR).eventually
    (eventually_ge_atTop (1 : ℕ))
  filter_upwards [herror, htolerance, hrank] with n he ht hr
  have hrne : logarithmicHiddenRank R n ≠ 0 := by omega
  dsimp only at he ⊢
  apply (mul_le_mul_of_nonneg_right he ?_).trans (by
    simpa only [postKickMixedRenewalHoeffdingAccuracy, neg_div] using
      ht (logarithmicHiddenRank R n) hrne)
  have hcoeff := target.coefficientSum_nonneg
  have hell := Real.log_natCast_nonneg n
  dsimp only [RealTrigPolynomial.initializationPostFirstKickTargetHardCutoffParametrixNormRadius]
  positivity

/-- The reused diagonal net meets the literal normalized-shell safe operator
tolerance at a logarithmic kick scale. All scalar calibration, including
the kick-versus-width condition, is discharged eventually. -/
theorem eventually_normalizedShell_analyticCurveNetOperatorError_le_safeTolerance
    (target : RealTrigPolynomial) (Dnet : ℕ) {R Dtail K lambda : ℝ}
    (hR : 0 < R) (hDtail : 0 ≤ Dtail) (hK : 0 ≤ K) (hlambda : 0 ≤ lambda) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let ell := Real.log (n : ℝ)
      let scale := ell ^ lambda
      let upper := 3 * Real.sqrt (r : ℝ) * scale * ell ^ (2 * K)
      let δ := logarithmicTailTolerance n Dtail
      let B := fullEntryGaussianTrainableThreshold n r δ
      let W := fullEntryGaussianOuterThreshold n r δ
      let d := analyticCurveNetTaylorDegree (41 + Dnet) n
      let L := analyticCurveNetPolynomialGridParameter 40 n
      let step := postKickMixedAnalyticCurveCanonicalStep target n r L B B W B scale
      initializationPostKickAnalyticCurveNetOperatorError
        n r d L (n ^ 25 - 1) B B W B step
          (postKickMixedRenewalHoeffdingAccuracy n) target scale ≤
        target.initializationPostKickSafeAnalyticNetOperatorTolerance r upper := by
  have hbound := eventually_normalizedShell_weightedAnalyticCurveNetOperatorError_le_logRate
    target Dnet (rate := 0) (tolerance := 1 / 4) hR hDtail hK hlambda
      (by norm_num) (by norm_num)
  filter_upwards [hbound] with n hn
  dsimp only at hn ⊢
  simp only [neg_zero, Real.rpow_zero, mul_one] at hn
  unfold RealTrigPolynomial.initializationPostKickSafeAnalyticNetOperatorTolerance
  apply (le_div_iff₀ (show 0 < 4 * (1 +
    target.initializationPostFirstKickTargetHardCutoffParametrixNormRadius
      (logarithmicHiddenRank R n)
      (3 * Real.sqrt (logarithmicHiddenRank R n : ℝ) * (Real.log (n : ℝ)) ^ lambda *
        (Real.log (n : ℝ)) ^ (2 * K))) by
    have hcoeff := target.coefficientSum_nonneg
    have hell := Real.log_natCast_nonneg n
    dsimp only [RealTrigPolynomial.initializationPostFirstKickTargetHardCutoffParametrixNormRadius]
    positivity)).mpr
  nlinarith

/-- Full entry and the single-curve diagonal tests have the same supplied
inverse-power failure charge as the reused mixed net. -/
theorem eventually_measureReal_analyticCurveNetGoodEvent_renewalSchedule_lower
    (target : RealTrigPolynomial) (Dnet : ℕ) {R Dtail : ℝ}
    (hR : 0 < R) (hDtail : 0 < Dtail) (expansion : ℕ → ℝ) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let δ := logarithmicTailTolerance n Dtail
      let B := fullEntryGaussianTrainableThreshold n r δ
      let W := fullEntryGaussianOuterThreshold n r δ
      let d := analyticCurveNetTaylorDegree (41 + Dnet) n
      let L := analyticCurveNetPolynomialGridParameter 40 n
      let radius := initializationPostFirstKickAnalyticTaylorCoefficientRadius
        n r B B W B target (expansion n)
      let step := postKickMixedAnalyticCurveCanonicalStep target n r L B B W B (expansion n)
      1 - (δ + Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 5) / 4))) ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          (initializationPostKickAnalyticCurveNetGoodEvent n r d L (n ^ 25 - 1)
            B B W B radius step (postKickMixedRenewalHoeffdingAccuracy n)) := by
  let radius : ℕ → ℝ := fun n ↦
    let r := logarithmicHiddenRank R n
    let δ := logarithmicTailTolerance n Dtail
    let B := fullEntryGaussianTrainableThreshold n r δ
    let W := fullEntryGaussianOuterThreshold n r δ
    initializationPostFirstKickAnalyticTaylorCoefficientRadius n r B B W B target (expansion n)
  let step : ℕ → ℝ := fun n ↦
    let r := logarithmicHiddenRank R n
    let δ := logarithmicTailTolerance n Dtail
    let B := fullEntryGaussianTrainableThreshold n r δ
    let W := fullEntryGaussianOuterThreshold n r δ
    let L := analyticCurveNetPolynomialGridParameter 40 n
    postKickMixedAnalyticCurveCanonicalStep target n r L B B W B (expansion n)
  have hnet :=
    eventually_measureReal_initializationPostKickFiniteCurveNetEndpointGridBadEvent_le_renewalSchedule
      38 0 1 Dnet hR radius step
  have hfull := eventually_fullEntryGaussianFailureBudget_sharedQuantile_logarithmicRank_le
    hR hDtail
  filter_upwards [hnet, hfull] with n hnet hfull
  rw [show 38 + 0 + 1 + Dnet + 2 = 41 + Dnet by omega] at hnet
  let r := logarithmicHiddenRank R n
  let δ := logarithmicTailTolerance n Dtail
  let B := fullEntryGaussianTrainableThreshold n r δ
  let W := fullEntryGaussianOuterThreshold n r δ
  let d := analyticCurveNetTaylorDegree (41 + Dnet) n
  let L := analyticCurveNetPolynomialGridParameter 40 n
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let bad := initializationPostKickFiniteCurveNetEndpointGridBadEvent
    (n := n) (N := n ^ 25 - 1)
    (postKickAnalyticTaylorCoefficientGrid r d L (radius n) (step n))
    (postKickMixedRenewalHoeffdingAccuracy n)
  have hB : 0 ≤ B := by dsimp only [B, fullEntryGaussianTrainableThreshold]; positivity
  have hW : 0 ≤ W := by dsimp only [W, fullEntryGaussianOuterThreshold]; positivity
  have hentry : 1 - δ ≤ μ.real (fullEntryEvent n r B B W B) := by
    have hbase := initialization_fullEntry_measure_lower_bound_calibrated n r hB hB hW hB
    dsimp only at hfull
    change fullEntryGaussianFailureBudget n r B B W B ≤ δ at hfull
    change 1 - fullEntryGaussianFailureBudget n r B B W B ≤
      μ.real (fullEntryEvent n r B B W B) at hbase
    linarith
  have hbad : μ.real bad ≤ Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 5) / 4)) := by
    simpa only [r, d, L, μ, bad, Nat.add_zero] using hnet
  have hinter := measureReal_inter_compl_lower_of_measure_le μ
    (fullEntryEvent n r B B W B) bad hentry hbad
  dsimp only
  change 1 - (δ + Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 5) / 4))) ≤
    μ.real (fullEntryEvent n r B B W B ∩ badᶜ)
  linarith

end

#print axioms eventually_measureReal_analyticCurveNetGoodEvent_renewalSchedule_lower
#print axioms eventually_normalizedShell_analyticCurveNetOperatorError_le_safeTolerance
#print axioms eventually_normalizedShell_weightedAnalyticCurveNetOperatorError_le_logRate
#print axioms eventually_initializationPostKickAnalyticCurveNetOperatorError_le_twiceRenewalAccuracy
#print axioms eventually_initializationPostKickAnalyticCurveNetOperatorError_le_one_div_128

end MMNNTrain
