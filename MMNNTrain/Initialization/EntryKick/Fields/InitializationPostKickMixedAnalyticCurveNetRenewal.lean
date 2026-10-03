import MMNNTrain.Initialization.Fields.Score.InitializationInitialDeterministicAnalyticCurveGridCover
import MMNNTrain.Initialization.EntryKick.Fields.InitializationPostKickAnalyticCurveNetFailureCalibration
import MMNNTrain.Initialization.EntryKick.Fields.InitializationPostKickAnalyticCurveNetOperatorBound
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickMixedCurveUniformKernel
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickMixedCurveRenewalDecay
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickOuterRowL1Bound
import MMNNTrain.Scaffold.Probability.Conditioning.MeasureRealIntersectionTailLowerBound

/-!
# Literal mixed analytic-net renewal event

The old and post-kick hidden curves are covered by separate deterministic
Taylor grids.  Hoeffding is union-bounded over their product before either
sample-adaptive curve is selected.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

def initializationPostKickMixedAnalyticCurveNetBadEvent
    (n r d L N : ℕ) (newRadius oldRadius step epsilon : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  initializationOuterFeatureMatrix n r ⁻¹' (
    ⋃ ijq :
        (analyticCoefficientGridIndex (r * (d + 1)) L ×
          analyticCoefficientGridIndex (r * (d + 1)) L) ×
            ↑(compactifiedChordEndpointGrid N),
      {rows | epsilon < |postKickMixedCurveCovarianceKernelDeviation
        (postKickAnalyticTaylorCoefficientGrid r d L newRadius step ijq.1.1)
        (postKickAnalyticTaylorCoefficientGrid r d L oldRadius step ijq.1.2)
        rows ijq.2.1.1 ijq.2.1.2|})

theorem measurableSet_initializationPostKickMixedAnalyticCurveNetBadEvent
    (n r d L N : ℕ) (newRadius oldRadius step epsilon : ℝ) :
    MeasurableSet (initializationPostKickMixedAnalyticCurveNetBadEvent
      n r d L N newRadius oldRadius step epsilon) := by
  apply MeasurableSet.preimage
  · apply MeasurableSet.iUnion
    intro ijq
    apply measurableSet_lt measurable_const
    have hdev : Measurable (fun rows : Fin n → ℝ × (Fin r → ℝ) ↦
        postKickMixedCurveCovarianceKernelDeviation
          (postKickAnalyticTaylorCoefficientGrid r d L newRadius step ijq.1.1)
          (postKickAnalyticTaylorCoefficientGrid r d L oldRadius step ijq.1.2)
          rows ijq.2.1.1 ijq.2.1.2) := by
      unfold postKickMixedCurveCovarianceKernelDeviation
        postKickMixedCurveEmpiricalCovarianceKernel
      fun_prop
    simpa only [Real.norm_eq_abs] using hdev.norm
  · exact measurable_initializationOuterFeatureMatrix n r

def postKickMixedAnalyticCurveNetFailureBudget
    (n r d L N : ℕ) (epsilon : ℝ) : ℝ :=
  (((L + 1) ^ (r * (d + 1)) : ℕ) : ℝ) ^ 2 *
    (((N + 1) ^ 2 : ℕ) : ℝ) *
      (2 * Real.exp (-(epsilon ^ 2 * (n : ℝ) / 2)))

theorem measureReal_initializationPostKickMixedAnalyticCurveNetBadEvent_le
    {n r d L N : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N)
    (newRadius oldRadius step : ℝ) {epsilon : ℝ} (hepsilon : 0 ≤ epsilon) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (initializationPostKickMixedAnalyticCurveNetBadEvent
        n r d L N newRadius oldRadius step epsilon) ≤
      postKickMixedAnalyticCurveNetFailureBudget n r d L N epsilon := by
  let I := analyticCoefficientGridIndex (r * (d + 1)) L
  let K := (I × I) × ↑(compactifiedChordEndpointGrid N)
  let newCurve : K → ℝ → Fin r → ℝ := fun ijq ↦
    postKickAnalyticTaylorCoefficientGrid r d L newRadius step ijq.1.1
  let oldCurve : K → ℝ → Fin r → ℝ := fun ijq ↦
    postKickAnalyticTaylorCoefficientGrid r d L oldRadius step ijq.1.2
  let point : K → ℝ × ℝ := fun ijq ↦ ijq.2.1
  unfold initializationPostKickMixedAnalyticCurveNetBadEvent
  rw [← map_measureReal_apply]
  · rw [initialization_outerFeatureMatrix_map_eq_pi_rowPair]
    have htail :=
      measureReal_iUnion_postKickMixedCurveCovarianceKernelDeviation_absTail_le_explicit
        hn hr newCurve oldCurve point hepsilon
    calc
      (outerFeatureMatrixFiberRowMeasure n r).real
          (⋃ ijq : K, {rows | epsilon <
            |postKickMixedCurveCovarianceKernelDeviation
              (postKickAnalyticTaylorCoefficientGrid r d L newRadius step ijq.1.1)
              (postKickAnalyticTaylorCoefficientGrid r d L oldRadius step ijq.1.2)
              rows ijq.2.1.1 ijq.2.1.2|}) ≤
        Fintype.card K *
          (2 * Real.exp (-(epsilon ^ 2 * (n : ℝ) / 2))) := by
            simpa only [newCurve, oldCurve, point] using htail
      _ = postKickMixedAnalyticCurveNetFailureBudget n r d L N epsilon := by
        rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_coe,
          card_compactifiedChordEndpointGrid hN,
          card_analyticCoefficientGridIndex]
        unfold postKickMixedAnalyticCurveNetFailureBudget
        push_cast
        ring
  · exact measurable_initializationOuterFeatureMatrix n r
  · apply MeasurableSet.iUnion
    intro ijq
    apply measurableSet_lt measurable_const
    have hdev : Measurable (fun rows : Fin n → ℝ × (Fin r → ℝ) ↦
        postKickMixedCurveCovarianceKernelDeviation
          (postKickAnalyticTaylorCoefficientGrid r d L newRadius step ijq.1.1)
          (postKickAnalyticTaylorCoefficientGrid r d L oldRadius step ijq.1.2)
          rows ijq.2.1.1 ijq.2.1.2) := by
      unfold postKickMixedCurveCovarianceKernelDeviation
        postKickMixedCurveEmpiricalCovarianceKernel
      fun_prop
    simpa only [Real.norm_eq_abs] using hdev.norm

def initializationPostKickMixedAnalyticCurveNetGoodEvent
    (target : RealTrigPolynomial) (n r d L N : ℕ)
    (B A W H step epsilon expansion : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  fullEntryEvent n r B A W H ∩
    (initializationPostKickMixedAnalyticCurveNetBadEvent n r d L N
      (initializationPostFirstKickAnalyticTaylorCoefficientRadius
        n r B A W H target expansion)
      (initializationInitialAnalyticTaylorCoefficientRadius n r H)
      step epsilon)ᶜ

theorem measureReal_initializationPostKickMixedAnalyticCurveNetGoodEvent_lower
    (target : RealTrigPolynomial) {n r d L N : ℕ}
    (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N)
    {B A W H step epsilon expansion : ℝ}
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hepsilon : 0 ≤ epsilon) :
    1 - (fullEntryGaussianFailureBudget n r B A W H +
        postKickMixedAnalyticCurveNetFailureBudget n r d L N epsilon) ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostKickMixedAnalyticCurveNetGoodEvent
          target n r d L N B A W H step epsilon expansion) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) :=
    initializationProbabilitySpace n r
  let bad := initializationPostKickMixedAnalyticCurveNetBadEvent n r d L N
    (initializationPostFirstKickAnalyticTaylorCoefficientRadius
      n r B A W H target expansion)
    (initializationInitialAnalyticTaylorCoefficientRadius n r H) step epsilon
  have hentry : 1 - fullEntryGaussianFailureBudget n r B A W H ≤
      μ.real (fullEntryEvent n r B A W H) := by
    simpa only [μ] using initialization_fullEntry_measure_lower_bound_calibrated
      n r hB hA hW hH
  have hbad : μ.real bad ≤
      postKickMixedAnalyticCurveNetFailureBudget n r d L N epsilon := by
    simpa only [μ, bad] using
      measureReal_initializationPostKickMixedAnalyticCurveNetBadEvent_le
        hn hr hN
          (initializationPostFirstKickAnalyticTaylorCoefficientRadius
            n r B A W H target expansion)
          (initializationInitialAnalyticTaylorCoefficientRadius n r H)
          step hepsilon
  have hinter := measureReal_inter_compl_lower_of_measure_le
    μ (fullEntryEvent n r B A W H) bad hentry hbad
  calc
    1 - (fullEntryGaussianFailureBudget n r B A W H +
        postKickMixedAnalyticCurveNetFailureBudget n r d L N epsilon) =
      (1 - fullEntryGaussianFailureBudget n r B A W H) -
        postKickMixedAnalyticCurveNetFailureBudget n r d L N epsilon := by ring
    _ ≤ μ.real (fullEntryEvent n r B A W H ∩ badᶜ) := hinter
    _ = _ := by rfl

/-- Squaring the Taylor-net cardinality is exactly the existing single-net
budget at doubled rank.  This lets the established entropy calibration be
reused without duplicating its logarithmic calculation. -/
theorem postKickMixedAnalyticCurveNetFailureBudget_eq_doubledRank
    (n r d L N : ℕ) (epsilon : ℝ) :
    postKickMixedAnalyticCurveNetFailureBudget n r d L N epsilon =
      postKickAnalyticCurveNetFailureBudget n (2 * r) d L N epsilon := by
  unfold postKickMixedAnalyticCurveNetFailureBudget
    postKickAnalyticCurveNetFailureBudget
  push_cast
  rw [← pow_mul]
  congr 3
  ring

/-- The manuscript degree, polynomial coefficient grid, and source mesh give
an exponentially small mixed-net charge under the already established
rank-weighted entropy condition, evaluated at doubled hidden rank. -/
theorem postKickMixedAnalyticCurveNetFailureBudget_manuscriptSchedule_le_atRank
    (K M N₀ D r n : ℕ) (hn : 2 ≤ n)
    (hell : 0 < Real.log (Real.log n))
    (hready : AnalyticCurveNetHoeffdingCalibrationReadyAtRank
      K M N₀ D (2 * r) n) :
    postKickMixedAnalyticCurveNetFailureBudget n r
        (analyticCurveNetTaylorDegree (K + M + N₀ + D + 2) n)
        (analyticCurveNetPolynomialGridParameter (K + M + 2) n)
        (n - 1) 1 ≤ Real.exp (-(n : ℝ) / 4) := by
  rw [postKickMixedAnalyticCurveNetFailureBudget_eq_doubledRank]
  exact postKickAnalyticCurveNetFailureBudget_manuscriptSchedule_le_atRank
    K M N₀ D (2 * r) n hn hell hready

/-- Probability form of the mixed-net manuscript schedule. -/
theorem measureReal_initializationPostKickMixedAnalyticCurveNetGoodEvent_manuscriptSchedule_lower
    (target : RealTrigPolynomial) (K M N₀ D r n : ℕ)
    (hn : 2 ≤ n) (hr : r ≠ 0)
    (hell : 0 < Real.log (Real.log n))
    (hready : AnalyticCurveNetHoeffdingCalibrationReadyAtRank
      K M N₀ D (2 * r) n)
    {B A W H step expansion : ℝ}
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H) :
    1 - (fullEntryGaussianFailureBudget n r B A W H +
        Real.exp (-(n : ℝ) / 4)) ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostKickMixedAnalyticCurveNetGoodEvent target n r
          (analyticCurveNetTaylorDegree (K + M + N₀ + D + 2) n)
          (analyticCurveNetPolynomialGridParameter (K + M + 2) n)
          (n - 1) B A W H step 1 expansion) := by
  have hn0 : n ≠ 0 := by omega
  have hN : 0 < n - 1 := by omega
  have hbase :=
    measureReal_initializationPostKickMixedAnalyticCurveNetGoodEvent_lower
      target hn0 hr hN hB hA hW hH (by norm_num : (0 : ℝ) ≤ 1)
      (d := analyticCurveNetTaylorDegree (K + M + N₀ + D + 2) n)
      (L := analyticCurveNetPolynomialGridParameter (K + M + 2) n)
      (step := step) (expansion := expansion)
  have hnet :=
    postKickMixedAnalyticCurveNetFailureBudget_manuscriptSchedule_le_atRank
      K M N₀ D r n hn hell hready
  calc
    1 - (fullEntryGaussianFailureBudget n r B A W H +
        Real.exp (-(n : ℝ) / 4)) ≤
      1 - (fullEntryGaussianFailureBudget n r B A W H +
        postKickMixedAnalyticCurveNetFailureBudget n r
          (analyticCurveNetTaylorDegree (K + M + N₀ + D + 2) n)
          (analyticCurveNetPolynomialGridParameter (K + M + 2) n)
          (n - 1) 1) := by linarith
    _ ≤ _ := hbase

def postKickMixedAnalyticCurveCommonEnvelope
    (target : RealTrigPolynomial) (n r d L : ℕ)
    (B A W H step expansion : ℝ) : ℝ :=
  let P := postFirstKickHiddenWeightCoordinateUpper
    n r B A W H target expansion
  let Rnew := initializationPostFirstKickAnalyticTaylorCoefficientRadius
    n r B A W H target expansion
  let Rold := initializationInitialAnalyticTaylorCoefficientRadius n r H
  max (((n : ℝ) + 1) * P) (max (((n : ℝ) + 1) * H)
    (max (postKickAnalyticCurveGridEnvelope r d L Rnew step)
      (postKickAnalyticCurveGridEnvelope r d L Rold step)))

def postKickMixedAnalyticCurveCommonLipschitz
    (target : RealTrigPolynomial) (n r d L : ℕ)
    (B A W H step expansion : ℝ) : ℝ :=
  max
    (postKickAnalyticCurveGridLipschitz r d L
      (initializationPostFirstKickAnalyticTaylorCoefficientRadius
        n r B A W H target expansion) step)
    (postKickAnalyticCurveGridLipschitz r d L
      (initializationInitialAnalyticTaylorCoefficientRadius n r H) step)

def postKickMixedAnalyticCurveCommonApproximationError
    (target : RealTrigPolynomial) (n r d : ℕ)
    (B A W H step expansion : ℝ) : ℝ :=
  max
    (postKickAnalyticCurveGridApproximationError n r d
      (postFirstKickHiddenWeightCoordinateUpper
        n r B A W H target expansion) step)
    (postKickAnalyticCurveGridApproximationError n r d H step)

/-- The deterministic coefficient-grid step uses the larger of the old and
post-kick Taylor radii.  The extra unit gives strict positivity and avoids a
degenerate zero-radius case. -/
def postKickMixedAnalyticCurveCanonicalStep
    (target : RealTrigPolynomial) (n r L : ℕ)
    (B A W H expansion : ℝ) : ℝ :=
  (2 * max
      (initializationPostFirstKickAnalyticTaylorCoefficientRadius
        n r B A W H target expansion)
      (initializationInitialAnalyticTaylorCoefficientRadius n r H) + 1) / L

theorem postKickMixedAnalyticCurveCanonicalStep_pos
    (target : RealTrigPolynomial) {n r L : ℕ}
    {B A W H expansion : ℝ}
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hL : 0 < L) :
    0 < postKickMixedAnalyticCurveCanonicalStep
      target n r L B A W H expansion := by
  have hP : 0 ≤ postFirstKickHiddenWeightCoordinateUpper
      n r B A W H target expansion :=
    postFirstKickHiddenWeightCoordinateUpper_nonneg
      n r B A W H target expansion hB hA hW hH
  have hnew : 0 ≤ initializationPostFirstKickAnalyticTaylorCoefficientRadius
      n r B A W H target expansion := by
    unfold initializationPostFirstKickAnalyticTaylorCoefficientRadius
    exact (mul_nonneg (by positivity) hP).trans (le_max_left _ _)
  have hold : 0 ≤ initializationInitialAnalyticTaylorCoefficientRadius n r H := by
    unfold initializationInitialAnalyticTaylorCoefficientRadius
    exact (mul_nonneg (by positivity) hH).trans (le_max_left _ _)
  unfold postKickMixedAnalyticCurveCanonicalStep
  positivity

/-- The canonical step reaches the whole post-kick coefficient box. -/
theorem postKickMixedAnalyticCurve_newRadius_le_canonicalStep_mul
    (target : RealTrigPolynomial) {n r L : ℕ}
    {B A W H expansion : ℝ} (hL : 0 < L) :
    2 * initializationPostFirstKickAnalyticTaylorCoefficientRadius
        n r B A W H target expansion ≤
      postKickMixedAnalyticCurveCanonicalStep
        target n r L B A W H expansion * L := by
  have hLreal : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  unfold postKickMixedAnalyticCurveCanonicalStep
  rw [div_mul_cancel₀ _ hLreal]
  linarith [le_max_left
    (initializationPostFirstKickAnalyticTaylorCoefficientRadius
      n r B A W H target expansion)
    (initializationInitialAnalyticTaylorCoefficientRadius n r H)]

/-- The same canonical step simultaneously reaches the initial coefficient
box, so no second grid calibration is needed. -/
theorem postKickMixedAnalyticCurve_oldRadius_le_canonicalStep_mul
    (target : RealTrigPolynomial) {n r L : ℕ}
    {B A W H expansion : ℝ} (hL : 0 < L) :
    2 * initializationInitialAnalyticTaylorCoefficientRadius n r H ≤
      postKickMixedAnalyticCurveCanonicalStep
        target n r L B A W H expansion * L := by
  have hLreal : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  unfold postKickMixedAnalyticCurveCanonicalStep
  rw [div_mul_cancel₀ _ hLreal]
  linarith [le_max_right
    (initializationPostFirstKickAnalyticTaylorCoefficientRadius
      n r B A W H target expansion)
    (initializationInitialAnalyticTaylorCoefficientRadius n r H)]

theorem analyticCurveNetPolynomialGridParameter_pos
    {P n : ℕ} (hP : 0 < P) (hn : 2 ≤ n) :
    0 < analyticCurveNetPolynomialGridParameter P n := by
  unfold analyticCurveNetPolynomialGridParameter
  have hpow : 1 < n ^ P := Nat.one_lt_pow hP.ne' (by omega)
  omega

/-- For the manuscript polynomial grid, the canonical step is positive and
both old/new coefficient-grid reach conditions are automatic. -/
theorem postKickMixedAnalyticCurve_manuscriptCanonicalStep_calibration
    (target : RealTrigPolynomial) (K M n r : ℕ)
    (hn : 2 ≤ n) {B A W H expansion : ℝ}
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H) :
    let L := analyticCurveNetPolynomialGridParameter (K + M + 2) n
    let step := postKickMixedAnalyticCurveCanonicalStep
      target n r L B A W H expansion
    0 < step ∧
      2 * initializationPostFirstKickAnalyticTaylorCoefficientRadius
          n r B A W H target expansion ≤ step * L ∧
      2 * initializationInitialAnalyticTaylorCoefficientRadius n r H ≤ step * L := by
  dsimp only
  have hL : 0 < analyticCurveNetPolynomialGridParameter (K + M + 2) n :=
    analyticCurveNetPolynomialGridParameter_pos (by omega) hn
  exact ⟨postKickMixedAnalyticCurveCanonicalStep_pos
      target hB hA hW hH hL,
    postKickMixedAnalyticCurve_newRadius_le_canonicalStep_mul target hL,
    postKickMixedAnalyticCurve_oldRadius_le_canonicalStep_mul target hL⟩

theorem initializationPostKickMixedAnalyticCurveNetGoodEvent_deviation_le
    (target : RealTrigPolynomial) {n r d L N : ℕ}
    (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N)
    {B A W H step epsilon expansion : ℝ}
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hstep : 0 < step)
    (hnewReach :
      2 * initializationPostFirstKickAnalyticTaylorCoefficientRadius
        n r B A W H target expansion ≤ step * L)
    (holdReach :
      2 * initializationInitialAnalyticTaylorCoefficientRadius n r H ≤ step * L)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostKickMixedAnalyticCurveNetGoodEvent
      target n r d L N B A W H step epsilon expansion)
    {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1) :
    |postKickMixedCurveCovarianceKernelDeviation
      (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)
      (initializationInitialHiddenCurveContinuousMap z)
      (initializationOuterFeatureMatrix n r z) x y| ≤
    epsilon + ((r : ℝ) * W +
      postKickMixedAnalyticCurveCommonEnvelope
        target n r d L B A W H step expansion / 3) *
      (2 * postKickMixedAnalyticCurveCommonApproximationError
          target n r d B A W H step expansion +
        postKickMixedAnalyticCurveCommonLipschitz
          target n r d L B A W H step expansion * (4 / N)) := by
  let P := postFirstKickHiddenWeightCoordinateUpper
    n r B A W H target expansion
  let Rnew := initializationPostFirstKickAnalyticTaylorCoefficientRadius
    n r B A W H target expansion
  let Rold := initializationInitialAnalyticTaylorCoefficientRadius n r H
  let newNet := postKickAnalyticTaylorCoefficientGrid r d L Rnew step
  let oldNet := postKickAnalyticTaylorCoefficientGrid r d L Rold step
  let C := postKickMixedAnalyticCurveCommonEnvelope
    target n r d L B A W H step expansion
  let K := postKickMixedAnalyticCurveCommonLipschitz
    target n r d L B A W H step expansion
  let D := postKickMixedAnalyticCurveCommonApproximationError
    target n r d B A W H step expansion
  have hfull : z ∈ fullEntryEvent n r B A W H := hz.1
  have hP : 0 ≤ P := postFirstKickHiddenWeightCoordinateUpper_nonneg
    n r B A W H target expansion hB hA hW hH
  have hRnew : 0 ≤ Rnew := by
    dsimp only [Rnew, initializationPostFirstKickAnalyticTaylorCoefficientRadius]
    exact (mul_nonneg (by positivity) hP).trans (le_max_left _ _)
  have hRold : 0 ≤ Rold := by
    dsimp only [Rold, initializationInitialAnalyticTaylorCoefficientRadius]
    exact (mul_nonneg (by positivity) hH).trans (le_max_left _ _)
  have hC : 0 ≤ C := by
    dsimp only [C, postKickMixedAnalyticCurveCommonEnvelope]
    exact (mul_nonneg (by positivity) hP).trans (le_max_left _ _)
  have hK : 0 ≤ K := by
    dsimp only [K, postKickMixedAnalyticCurveCommonLipschitz,
      postKickAnalyticCurveGridLipschitz]
    positivity
  have hD : 0 ≤ D := by
    dsimp only [D, postKickMixedAnalyticCurveCommonApproximationError,
      postKickAnalyticCurveGridApproximationError]
    positivity
  have hrow : postKickFixedCurveRowL1Bound
      (initializationOuterFeatureMatrix n r z) ((r : ℝ) * W) := by
    apply basicEntryEvent_initializationOuterFeatureMatrix_rowL1Bound
    exact (fullEntryEvent_mem_basicEntryUniformSupportEvent B A W H z hfull).1
  have hnewCover : ∃ i, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ k,
      |initializationPostFirstKickHiddenCurveContinuousMap target expansion z t k -
        newNet i t k| ≤ D := by
    obtain ⟨i, hi⟩ := fullEntryEvent_exists_analyticTaylorCoefficientGridCurve_close
      d L B A W H hB hA hW hH z hfull target expansion hstep hnewReach
    refine ⟨i, ?_⟩
    intro t ht k
    exact (hi t ht k).trans ((by
      dsimp only [D, postKickMixedAnalyticCurveCommonApproximationError]
      apply le_max_of_le_left
      dsimp only [postKickAnalyticCurveGridApproximationError]
      gcongr
      exact fullEntryEvent_initializationPostFirstKickAnalyticColumn_frobenius_le
        B A W H hB hA hW hH z hfull target expansion) : _)
  have holdCover : ∃ j, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ k,
      |initializationInitialHiddenCurveContinuousMap z t k - oldNet j t k| ≤ D := by
    obtain ⟨j, hj⟩ :=
      fullEntryEvent_exists_initialAnalyticTaylorCoefficientGridCurve_close
        d L B A W H hH z hfull hstep holdReach
    refine ⟨j, ?_⟩
    intro t ht k
    exact (hj t ht k).trans ((by
      dsimp only [D, postKickMixedAnalyticCurveCommonApproximationError]
      apply le_max_of_le_right
      dsimp only [postKickAnalyticCurveGridApproximationError]
      gcongr
      exact fullEntryEvent_initializationInitialAnalyticColumn_frobenius_le
        B A W H hH z hfull) : _)
  have hgrid : ∀ i j, ∀ q ∈ compactifiedChordEndpointGrid N,
      |postKickMixedCurveCovarianceKernelDeviation
        (newNet i) (oldNet j) (initializationOuterFeatureMatrix n r z) q.1 q.2| ≤
        epsilon := by
    intro i j q hq
    apply le_of_not_gt
    intro hbad
    apply hz.2
    exact Set.mem_iUnion.2 ⟨((i, j), ⟨q, hq⟩), hbad⟩
  apply abs_postKickMixedCurveCovarianceKernelDeviation_le_of_productNet_grid
    hn hr hN newNet oldNet
      {(initializationPostFirstKickHiddenCurveContinuousMap target expansion z :
        ℝ → Fin r → ℝ)}
      {(initializationInitialHiddenCurveContinuousMap z : ℝ → Fin r → ℝ)}
      (initializationOuterFeatureMatrix n r z) hrow hC hK hD
  · intro Theta hTheta t ht k
    rw [Set.mem_singleton_iff.mp hTheta]
    exact (fullEntryEvent_initializationPostFirstKickHiddenCurve_apply_abs_le
      B A W H hB hA hW hH z hfull target expansion t k).trans (le_max_left _ _)
  · intro Psi hPsi t ht k
    rw [Set.mem_singleton_iff.mp hPsi]
    exact (fullEntryEvent_initializationInitialHiddenCurve_apply_abs_le
      B A W H hH z hfull t k).trans ((le_max_left _ _).trans (le_max_right _ _))
  · intro i t ht k
    exact (abs_analyticTaylorCoefficientGridCurve_apply_le
      r d L hRnew hstep.le i ht k).trans
        (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  · intro j t ht k
    exact (abs_analyticTaylorCoefficientGridCurve_apply_le
      r d L hRold hstep.le j ht k).trans
        (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  · intro i s hs t ht k
    exact (abs_analyticTaylorCoefficientGridCurve_sub_le
      r d L hRnew hstep.le i hs ht k).trans (mul_le_mul_of_nonneg_right
        (le_max_left _ _) (abs_nonneg _))
  · intro j s hs t ht k
    exact (abs_analyticTaylorCoefficientGridCurve_sub_le
      r d L hRold hstep.le j hs ht k).trans (mul_le_mul_of_nonneg_right
        (le_max_right _ _) (abs_nonneg _))
  · intro Theta hTheta
    rw [Set.mem_singleton_iff.mp hTheta]
    exact hnewCover
  · intro Psi hPsi
    rw [Set.mem_singleton_iff.mp hPsi]
    exact holdCover
  · exact hgrid
  · exact Set.mem_singleton _
  · exact Set.mem_singleton _
  · exact hx
  · exact hy

/-- Shared deterministic estimate for the mixed analytic-net event, with the
population-kernel bound passed in explicitly. -/
theorem norm_initializationPostFirstKickOutputAmplitudeCorrection_le_of_mixedAnalyticCurveNet_and_population
    (target : RealTrigPolynomial) {n r d L N : ℕ}
    (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N)
    {B A W H step epsilon expansion Lambda s : ℝ}
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hstep : 0 < step) (hepsilon : 0 ≤ epsilon)
    (hnewReach :
      2 * initializationPostFirstKickAnalyticTaylorCoefficientRadius
        n r B A W H target expansion ≤ step * L)
    (holdReach :
      2 * initializationInitialAnalyticTaylorCoefficientRadius n r H ≤ step * L)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostKickMixedAnalyticCurveNetGoodEvent
      target n r d L N B A W H step epsilon expansion)
    (hpopulation : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
      postKickMixedCurvePopulationGaussianKernel r
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)
        (initializationInitialHiddenCurveContinuousMap z) x y ≤
          Real.exp (-((Lambda / (2 * s ^ 2)) ^ 2 / 6)) / 2) :
    ‖initializationPostFirstKickOutputAmplitudeCorrection target
        (etaKick n r expansion) z‖ ≤
      |etaKick n r expansion| * (n : ℝ) *
        (Real.exp (-((Lambda / (2 * s ^ 2)) ^ 2 / 6)) / 2 +
          (epsilon + ((r : ℝ) * W +
            postKickMixedAnalyticCurveCommonEnvelope
              target n r d L B A W H step expansion / 3) *
          (2 * postKickMixedAnalyticCurveCommonApproximationError
              target n r d B A W H step expansion +
            postKickMixedAnalyticCurveCommonLipschitz
              target n r d L B A W H step expansion * (4 / N)))) *
        ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval‖ := by
  let C := postKickMixedAnalyticCurveCommonEnvelope
    target n r d L B A W H step expansion
  let K := postKickMixedAnalyticCurveCommonLipschitz
    target n r d L B A W H step expansion
  let D := postKickMixedAnalyticCurveCommonApproximationError
    target n r d B A W H step expansion
  let renewal := Real.exp (-((Lambda / (2 * s ^ 2)) ^ 2 / 6)) / 2
  have hfull : z ∈ fullEntryEvent n r B A W H := hz.1
  have hP : 0 ≤ postFirstKickHiddenWeightCoordinateUpper
      n r B A W H target expansion :=
    postFirstKickHiddenWeightCoordinateUpper_nonneg
      n r B A W H target expansion hB hA hW hH
  have hRnew : 0 ≤ initializationPostFirstKickAnalyticTaylorCoefficientRadius
      n r B A W H target expansion := by
    unfold initializationPostFirstKickAnalyticTaylorCoefficientRadius
    exact (mul_nonneg (by positivity) hP).trans (le_max_left _ _)
  have hRold : 0 ≤ initializationInitialAnalyticTaylorCoefficientRadius n r H := by
    unfold initializationInitialAnalyticTaylorCoefficientRadius
    exact (mul_nonneg (by positivity) hH).trans (le_max_left _ _)
  have hC : 0 ≤ C := by
    dsimp only [C, postKickMixedAnalyticCurveCommonEnvelope]
    exact (mul_nonneg (by positivity) hP).trans (le_max_left _ _)
  have hK : 0 ≤ K := by
    dsimp only [K, postKickMixedAnalyticCurveCommonLipschitz,
      postKickAnalyticCurveGridLipschitz]
    apply le_max_of_le_left
    positivity
  have hD : 0 ≤ D := by
    dsimp only [D, postKickMixedAnalyticCurveCommonApproximationError,
      postKickAnalyticCurveGridApproximationError]
    positivity
  have htotal : 0 ≤ epsilon + ((r : ℝ) * W + C / 3) *
      (2 * D + K * (4 / N)) := by
    have hNreal : 0 < (N : ℝ) := by exact_mod_cast hN
    positivity
  have hrow : postKickFixedCurveRowL1Bound
      (initializationOuterFeatureMatrix n r z) ((r : ℝ) * W) := by
    apply basicEntryEvent_initializationOuterFeatureMatrix_rowL1Bound
    exact (fullEntryEvent_mem_basicEntryUniformSupportEvent B A W H z hfull).1
  have hgood : initializationOuterFeatureMatrix n r z ∈
      postKickMixedCurveUniformKernelGoodEvent (N := N)
        {(initializationPostFirstKickHiddenCurveContinuousMap target expansion z :
          ℝ → Fin r → ℝ)}
        {(initializationInitialHiddenCurveContinuousMap z : ℝ → Fin r → ℝ)}
        ((r : ℝ) * W) C K D epsilon := by
    intro _hrow Theta hTheta Psi hPsi x hx y hy
    rw [Set.mem_singleton_iff.mp hTheta, Set.mem_singleton_iff.mp hPsi]
    exact initializationPostKickMixedAnalyticCurveNetGoodEvent_deviation_le
      target hn hr hN hB hA hW hH hstep hnewReach holdReach hz hx hy
  apply norm_initializationPostFirstKickOutputAmplitudeCorrection_le_of_mixed_uniform_event
    hn target expansion z
      {(initializationPostFirstKickHiddenCurveContinuousMap target expansion z :
        ℝ → Fin r → ℝ)}
      {(initializationInitialHiddenCurveContinuousMap z : ℝ → Fin r → ℝ)}
      (R := (r : ℝ) * W) (H := C) (L := K) (delta := D)
      (epsilon := epsilon) (populationBound := renewal)
  · dsimp only [renewal]
    positivity
  · exact htotal
  · exact hrow
  · exact Set.mem_singleton _
  · exact Set.mem_singleton _
  · exact hgood
  · simpa only [renewal] using hpopulation

/-- On the literal mixed analytic-net event, the manuscript old--new
separation estimate and the product-net deviation bound control the exact
first amplitude correction. -/
theorem norm_initializationPostFirstKickOutputAmplitudeCorrection_le_of_mixedAnalyticCurveNet
    (target : RealTrigPolynomial) {n r d L N : ℕ}
    (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N)
    {B A W H step epsilon expansion q Lambda s : ℝ}
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hstep : 0 < step) (hepsilon : 0 ≤ epsilon) (hq : 0 ≤ q)
    (hnewReach :
      2 * initializationPostFirstKickAnalyticTaylorCoefficientRadius
        n r B A W H target expansion ≤ step * L)
    (holdReach :
      2 * initializationInitialAnalyticTaylorCoefficientRadius n r H ≤ step * L)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostKickMixedAnalyticCurveNetGoodEvent
      target n r d L N B A W H step epsilon expansion)
    (hscore : ∀ x ∈ Icc (-1 : ℝ) 1,
      initialHiddenKickPointScoreEnergyAtLeast
        (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x q)
    (hs : 2 ≤ s) (hLambda : 8 * s ^ 2 ≤ Lambda)
    (hkick : Lambda / s ≤
      Real.sqrt ((r : ℝ) * expansion ^ 2 * q) / Real.sqrt (r : ℝ))
    (hold : Real.sqrt ((r : ℝ) * (((n : ℝ) + 1) * H) ^ 2) /
      Real.sqrt (r : ℝ) ≤ s) :
    ‖initializationPostFirstKickOutputAmplitudeCorrection target
        (etaKick n r expansion) z‖ ≤
      |etaKick n r expansion| * (n : ℝ) *
        (Real.exp (-((Lambda / (2 * s ^ 2)) ^ 2 / 6)) / 2 +
          (epsilon + ((r : ℝ) * W +
            postKickMixedAnalyticCurveCommonEnvelope
              target n r d L B A W H step expansion / 3) *
            (2 * postKickMixedAnalyticCurveCommonApproximationError
                target n r d B A W H step expansion +
              postKickMixedAnalyticCurveCommonLipschitz
                target n r d L B A W H step expansion * (4 / N)))) *
        ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval‖ := by
  let renewal := Real.exp (-((Lambda / (2 * s ^ 2)) ^ 2 / 6)) / 2
  have hfull : z ∈ fullEntryEvent n r B A W H := hz.1
  have hpopulation : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
      postKickMixedCurvePopulationGaussianKernel r
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)
        (initializationInitialHiddenCurveContinuousMap z) x y ≤ renewal := by
    have hp := fullEntryEvent_postFirstKickMixedPopulationKernel_le_renewal
      B A W H z hfull target hn hr expansion q Lambda s hq hscore hs hLambda hkick hold
    intro x hx y hy
    change postKickMixedCurvePopulationGaussianKernel r
      (hiddenCurve (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1
            (decodeInitialization z).2 target.eval)
          (etaKick n r expansion)))
      (hiddenCurve (decodeInitialization z).1 (decodeInitialization z).2) x y ≤ renewal
    exact hp x hx y hy
  exact norm_initializationPostFirstKickOutputAmplitudeCorrection_le_of_mixedAnalyticCurveNet_and_population
    target hn hr hN hB hA hW hH hstep hepsilon hnewReach holdReach hz
    (by simpa only [renewal] using hpopulation)

/-- The scheduled initial-curve envelope supplies the old-curve scale for
population renewal, avoiding the incompatible full-entry Gaussian-cap scale. -/
theorem norm_initializationPostFirstKickOutputAmplitudeCorrection_le_of_mixedAnalyticCurveNet_and_envelope
    (target : RealTrigPolynomial) {n r d L N : ℕ}
    (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N)
    {B A W H step epsilon expansion q Lambda s : ℝ}
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hstep : 0 < step) (hepsilon : 0 ≤ epsilon) (hq : 0 ≤ q)
    (hnewReach :
      2 * initializationPostFirstKickAnalyticTaylorCoefficientRadius
        n r B A W H target expansion ≤ step * L)
    (holdReach :
      2 * initializationInitialAnalyticTaylorCoefficientRadius n r H ≤ step * L)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostKickMixedAnalyticCurveNetGoodEvent
      target n r d L N B A W H step epsilon expansion)
    {Nenv : ℕ} {nodeBound energyBound anchorBound : ℝ}
    (hNenv : 0 < Nenv) (hτ : 0 ≤ energyBound)
    (hanchor : 0 ≤ anchorBound) (hnode : 0 ≤ nodeBound)
    (hzEnvelope : z ∈ initializationInitialCurveEnvelopeGoodEvent
      n r Nenv nodeBound energyBound anchorBound)
    (hEnvelopeScale : anchorBound + nodeBound +
      (Real.sqrt energyBound * Real.sqrt ((n : ℝ) * (4 : ℝ) ^ 11)) *
        (1 / Nenv) ≤ s)
    (hscore : ∀ x ∈ Icc (-1 : ℝ) 1,
      initialHiddenKickPointScoreEnergyAtLeast
        (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x q)
    (hs : 2 ≤ s) (hLambda : 8 * s ^ 2 ≤ Lambda)
    (hkick : Lambda / s ≤
      Real.sqrt ((r : ℝ) * expansion ^ 2 * q) / Real.sqrt (r : ℝ)) :
    ‖initializationPostFirstKickOutputAmplitudeCorrection target
        (etaKick n r expansion) z‖ ≤
      |etaKick n r expansion| * (n : ℝ) *
        (Real.exp (-((Lambda / (2 * s ^ 2)) ^ 2 / 6)) / 2 +
          (epsilon + ((r : ℝ) * W +
            postKickMixedAnalyticCurveCommonEnvelope
              target n r d L B A W H step expansion / 3) *
          (2 * postKickMixedAnalyticCurveCommonApproximationError
              target n r d B A W H step expansion +
            postKickMixedAnalyticCurveCommonLipschitz
              target n r d L B A W H step expansion * (4 / N)))) *
        ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval‖ := by
  let renewal := Real.exp (-((Lambda / (2 * s ^ 2)) ^ 2 / 6)) / 2
  have hseparation :=
    initializationInitialCurveEnvelopeGoodEvent_uniformPointScoreEnergy_lower_oldNewSeparation_shellScale
      hNenv hr hτ hanchor hnode hzEnvelope target.continuous_eval hn
      expansion q Lambda s hq hscore hs hLambda hkick hEnvelopeScale
  have hpopulation : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
      postKickMixedCurvePopulationGaussianKernel r
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)
        (initializationInitialHiddenCurveContinuousMap z) x y ≤ renewal := by
    intro x hx y hy
    have hsep := hseparation x hx y hy
    change postKickMixedCurvePopulationGaussianKernel r
      (hiddenCurve (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1
            (decodeInitialization z).2 target.eval) (etaKick n r expansion)))
      (hiddenCurve (decodeInitialization z).1 (decodeInitialization z).2) x y ≤ renewal
    apply postKickMixedCurvePopulationGaussianKernel_le_exp_sq_of_norm_separation
      hr _ _ x y (Lambda / (2 * s ^ 2))
    · have hLambdaNonneg : 0 ≤ Lambda := by
        exact (by positivity : 0 ≤ 8 * s ^ 2).trans hLambda
      exact div_nonneg hLambdaNonneg (by positivity)
    · change Lambda / (2 * s ^ 2) ≤
        ‖hiddenCurvePointEuclideanVector (decodeInitialization z).1
            (simultaneousStep (decodeInitialization z).2
              (populationGradient (decodeInitialization z).1
                (decodeInitialization z).2 target.eval) (etaKick n r expansion)) x -
          hiddenCurvePointEuclideanVector (decodeInitialization z).1
            (decodeInitialization z).2 y‖ / Real.sqrt (r : ℝ)
      exact hsep
  exact norm_initializationPostFirstKickOutputAmplitudeCorrection_le_of_mixedAnalyticCurveNet_and_population
    target hn hr hN hB hA hW hH hstep hepsilon hnewReach holdReach hz
    (by simpa only [renewal] using hpopulation)

/-- Manuscript-grid specialization of mixed renewal.  The deterministic
canonical step removes both coefficient-box reach hypotheses; the point-score
separation event remains explicit because its probability is supplied by the
independent anti-concentration module. -/
theorem norm_initializationPostFirstKickOutputAmplitudeCorrection_le_of_mixedAnalyticCurveNet_schedule
    (target : RealTrigPolynomial) (K M N₀ D : ℕ) {n r : ℕ}
    (hn : 2 ≤ n) (hr : r ≠ 0)
    {B A W H epsilon expansion q Lambda s : ℝ}
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hepsilon : 0 ≤ epsilon) (hq : 0 ≤ q)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostKickMixedAnalyticCurveNetGoodEvent target n r
      (analyticCurveNetTaylorDegree (K + M + N₀ + D + 2) n)
      (analyticCurveNetPolynomialGridParameter (K + M + 2) n)
      (n - 1) B A W H
      (postKickMixedAnalyticCurveCanonicalStep target n r
        (analyticCurveNetPolynomialGridParameter (K + M + 2) n)
        B A W H expansion)
      epsilon expansion)
    (hscore : ∀ x ∈ Icc (-1 : ℝ) 1,
      initialHiddenKickPointScoreEnergyAtLeast
        (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x q)
    (hs : 2 ≤ s) (hLambda : 8 * s ^ 2 ≤ Lambda)
    (hkick : Lambda / s ≤
      Real.sqrt ((r : ℝ) * expansion ^ 2 * q) / Real.sqrt (r : ℝ))
    (hold : Real.sqrt ((r : ℝ) * (((n : ℝ) + 1) * H) ^ 2) /
      Real.sqrt (r : ℝ) ≤ s) :
    let d := analyticCurveNetTaylorDegree (K + M + N₀ + D + 2) n
    let L := analyticCurveNetPolynomialGridParameter (K + M + 2) n
    let step := postKickMixedAnalyticCurveCanonicalStep
      target n r L B A W H expansion
    ‖initializationPostFirstKickOutputAmplitudeCorrection target
        (etaKick n r expansion) z‖ ≤
      |etaKick n r expansion| * (n : ℝ) *
        (Real.exp (-((Lambda / (2 * s ^ 2)) ^ 2 / 6)) / 2 +
          (epsilon + ((r : ℝ) * W +
            postKickMixedAnalyticCurveCommonEnvelope
              target n r d L B A W H step expansion / 3) *
            (2 * postKickMixedAnalyticCurveCommonApproximationError
                target n r d B A W H step expansion +
              postKickMixedAnalyticCurveCommonLipschitz
                target n r d L B A W H step expansion *
                  (4 / ((n - 1 : ℕ) : ℝ))))) *
        ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval‖ := by
  dsimp only
  have hN : 0 < n - 1 := by omega
  obtain ⟨hstep, hnewReach, holdReach⟩ :=
    postKickMixedAnalyticCurve_manuscriptCanonicalStep_calibration
      target K M n r hn hB hA hW hH (expansion := expansion)
  exact norm_initializationPostFirstKickOutputAmplitudeCorrection_le_of_mixedAnalyticCurveNet
    target (by omega) hr hN hB hA hW hH hstep hepsilon hq hnewReach holdReach
      hz hscore hs hLambda hkick hold

#print axioms
  norm_initializationPostFirstKickOutputAmplitudeCorrection_le_of_mixedAnalyticCurveNet_and_population
#print axioms
  norm_initializationPostFirstKickOutputAmplitudeCorrection_le_of_mixedAnalyticCurveNet_and_envelope

end

end MMNNTrain
