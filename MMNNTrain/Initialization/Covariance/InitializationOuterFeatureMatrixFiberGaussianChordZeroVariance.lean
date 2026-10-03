import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandTail

/-!
The degenerate fixed-block branch of the conditional Gaussian-chord law.

When the exact hidden-row variance vanishes, every hidden-coordinate chord
vanishes pointwise.  The conditional Gaussian-chord kernel is therefore the
Dirac mass at `1 / 2`; no relative-energy normalization is used here.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- A zero fixed-block row variance makes every initialized hidden chord vector
identically zero, including the zero-width case. -/
theorem uniformFixedBlockHiddenCoordinateChordVector_eq_zero_of_gaussianChordRowVariance_eq_zero
    {n r : ℕ} (x y : ℝ) (u : UniformFixedBlock n) (w : Fin r → Fin n → ℝ)
    (hvariance : uniformFixedBlockGaussianChordRowVariance n x y u = 0) :
    uniformFixedBlockHiddenCoordinateChordVector n r x y (u, w) = 0 := by
  by_cases hn : n = 0
  · subst n
    funext i
    simp [uniformFixedBlockHiddenCoordinateChordVector]
  · have hnonneg : 0 ≤ (trainableVariance n : ℝ) * ∑ j,
        (Real.sin (u.1 j * x + u.2.1 j) -
          Real.sin (u.1 j * y + u.2.1 j)) ^ 2 := by
      apply mul_nonneg
      · positivity
      · exact Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    change (Real.toNNReal ((trainableVariance n : ℝ) * ∑ j,
      (Real.sin (u.1 j * x + u.2.1 j) -
        Real.sin (u.1 j * y + u.2.1 j)) ^ 2) : ℝ) = 0 at hvariance
    rw [Real.coe_toNNReal _ hnonneg, trainableVariance_coe] at hvariance
    have hvarianceReal : (1 / (3 * (n : ℝ))) * ∑ j,
        (Real.sin (u.1 j * x + u.2.1 j) -
          Real.sin (u.1 j * y + u.2.1 j)) ^ 2 = 0 := hvariance
    have hnReal : 0 < (n : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hn
    have hsum : ∑ j,
        (Real.sin (u.1 j * x + u.2.1 j) -
          Real.sin (u.1 j * y + u.2.1 j)) ^ 2 = 0 := by
      exact (mul_eq_zero.mp hvarianceReal).resolve_left (by positivity)
    funext i
    unfold uniformFixedBlockHiddenCoordinateChordVector
    apply Finset.sum_eq_zero
    intro j _
    have hsq : (Real.sin (u.1 j * x + u.2.1 j) -
        Real.sin (u.1 j * y + u.2.1 j)) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg _)).mp hsum j
        (Finset.mem_univ _)
    rw [(sq_eq_zero_iff).mp hsq, mul_zero]

/-- On the zero-variance fiber, the conditional Gaussian-chord law is exactly
the Dirac mass at its value on the zero hidden chord vector. -/
theorem uniformFixedBlockGaussianChordConditionalKernel_eq_dirac_half_of_rowVariance_eq_zero
    {n r : ℕ} (x y : ℝ) (u : UniformFixedBlock n)
    (hvariance : uniformFixedBlockGaussianChordRowVariance n x y u = 0) :
    uniformFixedBlockGaussianChordConditionalKernel n r x y u = Measure.dirac (1 / 2) := by
  let f : (Fin r → ℝ) → ℝ := fun v ↦
    Real.exp (-((outerWeightVariance r : ℝ) * ∑ i, v i ^ 2 / 2)) / 2
  have hf : Measurable f := by
    dsimp only [f]
    fun_prop
  have hvectorMeas : Measurable (fun z : InitializationCoordinate n r → ℝ ↦
      uniformFixedBlockHiddenCoordinateChordVector n r x y
        (u, initializationHiddenWeightMatrix n r z)) :=
    (measurable_uniformFixedBlockHiddenCoordinateChordVector n r x y).comp
      (measurable_const.prodMk (measurable_initializationHiddenWeightMatrix n r))
  have hvector (z : InitializationCoordinate n r → ℝ) :
      uniformFixedBlockHiddenCoordinateChordVector n r x y
        (u, initializationHiddenWeightMatrix n r z) = 0 :=
    uniformFixedBlockHiddenCoordinateChordVector_eq_zero_of_gaussianChordRowVariance_eq_zero
      x y u _ hvariance
  rw [uniformFixedBlockGaussianChordConditionalKernel, Kernel.map_apply _ hf,
    uniformFixedBlockHiddenCoordinateChordVectorConditionalKernel_apply,
    Measure.map_map hf hvectorMeas]
  rw [show f ∘ (fun z : InitializationCoordinate n r → ℝ ↦
      uniformFixedBlockHiddenCoordinateChordVector n r x y
        (u, initializationHiddenWeightMatrix n r z)) = fun _ ↦ 1 / 2 by
        funext z
        dsimp only [Function.comp_apply, f]
        rw [hvector z]
        simp]
  simp [Measure.map_const]

/-- The conditional mean on a zero-variance fiber is exactly `1 / 2`. -/
theorem uniformFixedBlockGaussianChordConditionalMean_eq_half_of_rowVariance_eq_zero
    {n r : ℕ} (x y : ℝ) (u : UniformFixedBlock n)
    (hvariance : uniformFixedBlockGaussianChordRowVariance n x y u = 0) :
    uniformFixedBlockGaussianChordConditionalMean n r x y u = 1 / 2 := by
  rw [uniformFixedBlockGaussianChordConditionalMean_eq_integral,
    uniformFixedBlockGaussianChordConditionalKernel_eq_dirac_half_of_rowVariance_eq_zero
      x y u hvariance]
  simp

/-- A zero-variance fiber has no positive centered Gaussian-chord deviation. -/
theorem uniformFixedBlockGaussianChordConditionalKernel_absTail_measureReal_eq_zero
    {n r : ℕ} (x y epsilon : ℝ) (u : UniformFixedBlock n)
    (hepsilon : 0 ≤ epsilon)
    (hvariance : uniformFixedBlockGaussianChordRowVariance n x y u = 0) :
    (uniformFixedBlockGaussianChordConditionalKernel n r x y u).real
      {t | epsilon < |t - uniformFixedBlockGaussianChordConditionalMean n r x y u|} = 0 := by
  rw [uniformFixedBlockGaussianChordConditionalKernel_eq_dirac_half_of_rowVariance_eq_zero
    x y u hvariance,
    uniformFixedBlockGaussianChordConditionalMean_eq_half_of_rowVariance_eq_zero x y u hvariance,
    Measure.real]
  have hset : MeasurableSet {t : ℝ | epsilon < |t - 1 / 2|} := by
    change MeasurableSet ((fun t : ℝ ↦ |t - 1 / 2|) ⁻¹' Set.Ioi epsilon)
    exact MeasurableSet.preimage measurableSet_Ioi
      (continuous_abs.measurable.comp (measurable_id.sub measurable_const))
  rw [Measure.dirac_apply' _ hset]
  have hnot : (1 / 2 : ℝ) ∉ {t | epsilon < |t - 1 / 2|} := by
    simpa using (not_lt_of_ge hepsilon)
  rw [Set.indicator_of_notMem hnot]
  simp

end

end MMNNTrain
