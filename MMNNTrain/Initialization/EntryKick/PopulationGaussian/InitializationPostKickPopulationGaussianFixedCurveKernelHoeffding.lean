import MMNNTrain.Scaffold.Probability.Concentration.FiniteEmpiricalMeanHoeffding
import MMNNTrain.Model.MathematicalAdapters.CompactifiedChordFiniteGrid
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberFiveCentered
import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianCovarianceParametrix
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Fixed-curve empirical Gaussian-kernel concentration

This is the rowwise concentration input used before passing to a deterministic
net of admissible post-kick curves.  The hidden curve is fixed throughout this
file, so the complete outer phase/weight rows remain independent.  The final
adaptive curve may only be substituted after a uniform finite-net event has
been constructed.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable section

/-- One outer phase/weight row evaluated at two points of a deterministic
hidden curve. -/
def postKickFixedCurveCovarianceRow {r : ℕ} (Theta : ℝ → Fin r → ℝ)
    (x y : ℝ) (p : ℝ × (Fin r → ℝ)) : ℝ :=
  Real.sin (p.1 + ∑ i, p.2 i * Theta x i) *
    Real.sin (p.1 + ∑ i, p.2 i * Theta y i)

/-- The normalized empirical covariance kernel of a deterministic hidden
curve on a complete outer-row array. -/
def postKickFixedCurveEmpiricalCovarianceKernel {n r : ℕ}
    (Theta : ℝ → Fin r → ℝ) (rows : Fin n → ℝ × (Fin r → ℝ))
    (x y : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ k, postKickFixedCurveCovarianceRow Theta x y (rows k)

/-- Empirical minus population kernel discrepancy at one deterministic curve
and one deterministic source pair. -/
def postKickFixedCurveCovarianceKernelDeviation {n r : ℕ}
    (Theta : ℝ → Fin r → ℝ) (rows : Fin n → ℝ × (Fin r → ℝ))
    (x y : ℝ) : ℝ :=
  postKickFixedCurveEmpiricalCovarianceKernel Theta rows x y -
    postKickPopulationGaussianCovarianceKernel r Theta x y

theorem measurable_postKickFixedCurveCovarianceRow {r : ℕ}
    (Theta : ℝ → Fin r → ℝ) (x y : ℝ) :
    Measurable (postKickFixedCurveCovarianceRow Theta x y) := by
  unfold postKickFixedCurveCovarianceRow
  fun_prop

theorem postKickFixedCurveCovarianceRow_mem_Icc {r : ℕ}
    (Theta : ℝ → Fin r → ℝ) (x y : ℝ) (p : ℝ × (Fin r → ℝ)) :
    postKickFixedCurveCovarianceRow Theta x y p ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [Set.mem_Icc]
  apply abs_le.mp
  unfold postKickFixedCurveCovarianceRow
  rw [abs_mul]
  exact mul_le_one₀ (Real.abs_sin_le_one _) (abs_nonneg _) (Real.abs_sin_le_one _)

/-- The width-normalized row contributions are independent under the exact
complete-row product law. -/
theorem iIndepFun_postKickFixedCurveCovarianceRow {n r : ℕ}
    (Theta : ℝ → Fin r → ℝ) (x y : ℝ) :
    iIndepFun
      (fun k rows ↦ (n : ℝ)⁻¹ *
        postKickFixedCurveCovarianceRow Theta x y (rows k))
      (outerFeatureMatrixFiberRowMeasure n r) := by
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  exact iIndepFun_pi
    (X := fun _ p ↦ (n : ℝ)⁻¹ * postKickFixedCurveCovarianceRow Theta x y p)
    (fun _ ↦
      (measurable_const.mul
        (measurable_postKickFixedCurveCovarianceRow Theta x y)).aemeasurable)

/-- Each normalized row contribution lies in the exact Hoeffding interval. -/
theorem normalized_postKickFixedCurveCovarianceRow_mem_Icc
    {n r : ℕ} (Theta : ℝ → Fin r → ℝ) (x y : ℝ)
    (k : Fin n) (rows : Fin n → ℝ × (Fin r → ℝ)) :
    (n : ℝ)⁻¹ * postKickFixedCurveCovarianceRow Theta x y (rows k) ∈
      Set.Icc (-(n : ℝ)⁻¹) (n : ℝ)⁻¹ := by
  have hn : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hrow := postKickFixedCurveCovarianceRow_mem_Icc Theta x y (rows k)
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hrow.1 hn]
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left hrow.2 hn

/-- The summed Hoeffding variance proxy for width-normalized sine products is
exactly `1 / n`. -/
theorem sum_postKickFixedCurveCovariance_subgaussianVariance_eq
    {n : ℕ} (hn : n ≠ 0) :
    ((∑ _k : Fin n,
      boundedIntervalSubgaussianVariance (-(n : ℝ)⁻¹) ((n : ℝ)⁻¹) : ℝ≥0) : ℝ) =
      1 / (n : ℝ) := by
  have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  simp only [boundedIntervalSubgaussianVariance, Finset.sum_const, nsmul_eq_mul]
  push_cast
  rw [Finset.card_univ, Fintype.card_fin]
  rw [show (n : ℝ)⁻¹ - -(n : ℝ)⁻¹ = 2 * (n : ℝ)⁻¹ by ring]
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos (by norm_num) (inv_pos.mpr hnpos))]
  field_simp

/-- Centering the independent row sum by its individual expectations gives
exactly empirical kernel minus the Gaussian population kernel. -/
theorem sum_centered_postKickFixedCurveCovarianceRow_eq_deviation
    {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0)
    (Theta : ℝ → Fin r → ℝ) (x y : ℝ)
    (rows : Fin n → ℝ × (Fin r → ℝ)) :
    ∑ k, ((n : ℝ)⁻¹ * postKickFixedCurveCovarianceRow Theta x y (rows k) -
      (outerFeatureMatrixFiberRowMeasure n r)[fun rows ↦
        (n : ℝ)⁻¹ * postKickFixedCurveCovarianceRow Theta x y (rows k)]) =
      postKickFixedCurveCovarianceKernelDeviation Theta rows x y := by
  let μ : Fin n → Measure (ℝ × (Fin r → ℝ)) := fun k ↦
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r k)
  let _ : ∀ k, IsProbabilityMeasure (μ k) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  have hmean (k : Fin n) :
      (outerFeatureMatrixFiberRowMeasure n r)[fun rows ↦
        (n : ℝ)⁻¹ * postKickFixedCurveCovarianceRow Theta x y (rows k)] =
        (n : ℝ)⁻¹ * postKickPopulationGaussianCovarianceKernel r Theta x y := by
    rw [show outerFeatureMatrixFiberRowMeasure n r = Measure.pi μ by rfl]
    change (∫ rows, (fun p ↦ (n : ℝ)⁻¹ *
      postKickFixedCurveCovarianceRow Theta x y p) (rows k) ∂Measure.pi μ) = _
    calc
      _ = ∫ p, (n : ℝ)⁻¹ * postKickFixedCurveCovarianceRow Theta x y p ∂μ k :=
        MeasureTheory.integral_comp_eval
          ((measurable_const.mul
            (measurable_postKickFixedCurveCovarianceRow Theta x y)).aestronglyMeasurable)
      _ = _ := by
        rw [integral_const_mul]
        exact congrArg ((n : ℝ)⁻¹ * ·)
          (integral_outerFeatureRowPair_sine_hiddenCurve_eq_postKickPopulationKernel
            hr k Theta x y)
  simp_rw [hmean]
  unfold postKickFixedCurveCovarianceKernelDeviation
    postKickFixedCurveEmpiricalCovarianceKernel
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hnreal : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hnreal]

/-- Fixed-curve, fixed-source-pair upper Hoeffding tail.  This theorem is
valid only before choosing a curve from the sampled outer rows. -/
theorem measureReal_postKickFixedCurveCovarianceKernelDeviation_ge_le
    {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0)
    (Theta : ℝ → Fin r → ℝ) (x y : ℝ) {epsilon : ℝ}
    (hepsilon : 0 ≤ epsilon) :
    (outerFeatureMatrixFiberRowMeasure n r).real
      {rows | epsilon ≤
        postKickFixedCurveCovarianceKernelDeviation Theta rows x y} ≤
      Real.exp (-epsilon ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance
          (-(n : ℝ)⁻¹) (n : ℝ)⁻¹)) := by
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsProbabilityMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  simpa only [sum_centered_postKickFixedCurveCovarianceRow_eq_deviation
    hn hr Theta x y] using
    measureReal_sum_centered_ge_le_of_iIndepFun_mem_Icc
      (outerFeatureMatrixFiberRowMeasure n r)
      (fun k rows ↦ (n : ℝ)⁻¹ *
        postKickFixedCurveCovarianceRow Theta x y (rows k))
      (iIndepFun_postKickFixedCurveCovarianceRow Theta x y)
      (s := Finset.univ)
      (fun _ ↦ ((measurable_const.mul
        (measurable_postKickFixedCurveCovarianceRow Theta x y)).comp
          (measurable_pi_apply _)).aemeasurable)
      (fun k ↦ Filter.Eventually.of_forall fun rows ↦
        normalized_postKickFixedCurveCovarianceRow_mem_Icc Theta x y k rows)
      hepsilon

/-- Matching fixed-curve lower Hoeffding tail. -/
theorem measureReal_postKickFixedCurveCovarianceKernelDeviation_le_neg_le
    {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0)
    (Theta : ℝ → Fin r → ℝ) (x y : ℝ) {epsilon : ℝ}
    (hepsilon : 0 ≤ epsilon) :
    (outerFeatureMatrixFiberRowMeasure n r).real
      {rows | postKickFixedCurveCovarianceKernelDeviation Theta rows x y ≤ -epsilon} ≤
      Real.exp (-epsilon ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance
          (-(n : ℝ)⁻¹) (n : ℝ)⁻¹)) := by
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsProbabilityMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  simpa only [sum_centered_postKickFixedCurveCovarianceRow_eq_deviation
    hn hr Theta x y] using
    measureReal_sum_centered_le_neg_le_of_iIndepFun_mem_Icc
      (outerFeatureMatrixFiberRowMeasure n r)
      (fun k rows ↦ (n : ℝ)⁻¹ *
        postKickFixedCurveCovarianceRow Theta x y (rows k))
      (iIndepFun_postKickFixedCurveCovarianceRow Theta x y)
      (s := Finset.univ)
      (fun _ ↦ ((measurable_const.mul
        (measurable_postKickFixedCurveCovarianceRow Theta x y)).comp
          (measurable_pi_apply _)).aemeasurable)
      (fun k ↦ Filter.Eventually.of_forall fun rows ↦
        normalized_postKickFixedCurveCovarianceRow_mem_Icc Theta x y k rows)
      hepsilon

/-- The two-sided fixed-curve kernel error has twice the one-sided Hoeffding
charge. -/
theorem measureReal_postKickFixedCurveCovarianceKernelDeviation_absTail_le
    {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0)
    (Theta : ℝ → Fin r → ℝ) (x y : ℝ) {epsilon : ℝ}
    (hepsilon : 0 ≤ epsilon) :
    (outerFeatureMatrixFiberRowMeasure n r).real
      {rows | epsilon <
        |postKickFixedCurveCovarianceKernelDeviation Theta rows x y|} ≤
      2 * Real.exp (-epsilon ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance
          (-(n : ℝ)⁻¹) (n : ℝ)⁻¹)) := by
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsProbabilityMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  let upper : Set (Fin n → ℝ × (Fin r → ℝ)) :=
    {rows | epsilon ≤ postKickFixedCurveCovarianceKernelDeviation Theta rows x y}
  let lower : Set (Fin n → ℝ × (Fin r → ℝ)) :=
    {rows | postKickFixedCurveCovarianceKernelDeviation Theta rows x y ≤ -epsilon}
  have hsubset :
      {rows | epsilon < |postKickFixedCurveCovarianceKernelDeviation Theta rows x y|} ⊆
        upper ∪ lower := by
    intro rows hrows
    change epsilon < |postKickFixedCurveCovarianceKernelDeviation Theta rows x y| at hrows
    by_cases hnonneg : 0 ≤ postKickFixedCurveCovarianceKernelDeviation Theta rows x y
    · left
      change epsilon ≤ postKickFixedCurveCovarianceKernelDeviation Theta rows x y
      rw [abs_of_nonneg hnonneg] at hrows
      exact hrows.le
    · right
      change postKickFixedCurveCovarianceKernelDeviation Theta rows x y ≤ -epsilon
      rw [abs_of_neg (lt_of_not_ge hnonneg)] at hrows
      linarith
  have hupper : (outerFeatureMatrixFiberRowMeasure n r).real upper ≤
      Real.exp (-epsilon ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance
          (-(n : ℝ)⁻¹) (n : ℝ)⁻¹)) := by
    simpa only [upper] using
      measureReal_postKickFixedCurveCovarianceKernelDeviation_ge_le
        hn hr Theta x y hepsilon
  have hlower : (outerFeatureMatrixFiberRowMeasure n r).real lower ≤
      Real.exp (-epsilon ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance
          (-(n : ℝ)⁻¹) (n : ℝ)⁻¹)) := by
    simpa only [lower] using
      measureReal_postKickFixedCurveCovarianceKernelDeviation_le_neg_le
        hn hr Theta x y hepsilon
  calc
    (outerFeatureMatrixFiberRowMeasure n r).real
        {rows | epsilon <
          |postKickFixedCurveCovarianceKernelDeviation Theta rows x y|} ≤
        (outerFeatureMatrixFiberRowMeasure n r).real (upper ∪ lower) :=
      measureReal_mono hsubset (measure_ne_top _ _)
    _ ≤ (outerFeatureMatrixFiberRowMeasure n r).real upper +
        (outerFeatureMatrixFiberRowMeasure n r).real lower :=
      measureReal_union_le _ _
    _ ≤ _ := add_le_add hupper hlower
    _ = 2 * Real.exp (-epsilon ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance
          (-(n : ℝ)⁻¹) (n : ℝ)⁻¹)) := by ring

/-- Explicit Bernstein-scale form of the preceding fixed-curve tail. -/
theorem measureReal_postKickFixedCurveCovarianceKernelDeviation_absTail_le_explicit
    {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0)
    (Theta : ℝ → Fin r → ℝ) (x y : ℝ) {epsilon : ℝ}
    (hepsilon : 0 ≤ epsilon) :
    (outerFeatureMatrixFiberRowMeasure n r).real
      {rows | epsilon <
        |postKickFixedCurveCovarianceKernelDeviation Theta rows x y|} ≤
      2 * Real.exp (-(epsilon ^ 2 * (n : ℝ) / 2)) := by
  have htail :=
    measureReal_postKickFixedCurveCovarianceKernelDeviation_absTail_le
      hn hr Theta x y hepsilon
  rw [sum_postKickFixedCurveCovariance_subgaussianVariance_eq hn] at htail
  have hnreal : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hexponent :
      -epsilon ^ 2 / (2 * (1 / (n : ℝ))) =
        -(epsilon ^ 2 * (n : ℝ) / 2) := by
    field_simp [hnreal]
  rwa [hexponent] at htail

/-- A finite deterministic family of curve/source-pair tests may be union
bounded before any data-dependent curve is selected. -/
theorem measureReal_iUnion_postKickFixedCurveCovarianceKernelDeviation_absTail_le
    {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) {I : Type*} [Fintype I]
    (Theta : I → ℝ → Fin r → ℝ) (point : I → ℝ × ℝ)
    {epsilon : ℝ} (hepsilon : 0 ≤ epsilon) :
    (outerFeatureMatrixFiberRowMeasure n r).real
      (⋃ i, {rows | epsilon <
        |postKickFixedCurveCovarianceKernelDeviation
          (Theta i) rows (point i).1 (point i).2|}) ≤
      Fintype.card I *
        (2 * Real.exp (-epsilon ^ 2 /
          (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance
            (-(n : ℝ)⁻¹) (n : ℝ)⁻¹))) := by
  calc
    (outerFeatureMatrixFiberRowMeasure n r).real
        (⋃ i, {rows | epsilon <
          |postKickFixedCurveCovarianceKernelDeviation
            (Theta i) rows (point i).1 (point i).2|}) ≤
        ∑ i, (outerFeatureMatrixFiberRowMeasure n r).real
          {rows | epsilon <
            |postKickFixedCurveCovarianceKernelDeviation
              (Theta i) rows (point i).1 (point i).2|} :=
      measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : I, 2 * Real.exp (-epsilon ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance
          (-(n : ℝ)⁻¹) (n : ℝ)⁻¹)) := by
      apply Finset.sum_le_sum
      intro i _
      exact measureReal_postKickFixedCurveCovarianceKernelDeviation_absTail_le
        hn hr (Theta i) (point i).1 (point i).2 hepsilon
    _ = Fintype.card I *
        (2 * Real.exp (-epsilon ^ 2 /
          (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance
            (-(n : ℝ)⁻¹) (n : ℝ)⁻¹))) := by
      simp

/-- Explicit source-grid specialization for a finite deterministic curve
net.  Its probability cost is the curve-net cardinality times `(N+1)^2`. -/
theorem measureReal_curveNet_endpointGrid_postKickCovarianceKernel_absTail_le
    {n r N : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N)
    {I : Type*} [Fintype I] (Theta : I → ℝ → Fin r → ℝ)
    {epsilon : ℝ} (hepsilon : 0 ≤ epsilon) :
    (outerFeatureMatrixFiberRowMeasure n r).real
      (⋃ iq : I × ↑(compactifiedChordEndpointGrid N),
        {rows | epsilon <
          |postKickFixedCurveCovarianceKernelDeviation
            (Theta iq.1) rows iq.2.1.1 iq.2.1.2|}) ≤
      (Fintype.card I * (N + 1) ^ 2) *
        (2 * Real.exp (-epsilon ^ 2 /
          (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance
            (-(n : ℝ)⁻¹) (n : ℝ)⁻¹))) := by
  let point : I × ↑(compactifiedChordEndpointGrid N) → ℝ × ℝ :=
    fun iq ↦ iq.2.1
  have htail :=
    measureReal_iUnion_postKickFixedCurveCovarianceKernelDeviation_absTail_le
      hn hr (fun iq : I × ↑(compactifiedChordEndpointGrid N) ↦ Theta iq.1)
        point hepsilon
  rw [Fintype.card_prod, Fintype.card_coe,
    card_compactifiedChordEndpointGrid hN] at htail
  simpa only [point, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one] using htail

end

end MMNNTrain
