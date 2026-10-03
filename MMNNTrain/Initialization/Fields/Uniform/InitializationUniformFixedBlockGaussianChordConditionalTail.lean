import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedBlockGaussianChordProfile
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedBlockHiddenChordQuadraticChernoff

/-!
One-sided conditional fluctuation control for the Gaussian chord.

A realized chord above a displayed level forces small hidden-chord energy.
The module transports the existing exact lower-energy Chernoff estimate through
the nonlinear Gaussian-chord map.  It does not prove a two-sided concentration
or a finite-grid theorem for the actual fixed-environment chord.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- The Gaussian-chord value corresponding to hidden-chord energy `threshold`. -/
def uniformFixedBlockGaussianChordHighTailLevel (r : ℕ) (threshold : ℝ) : ℝ :=
  Real.exp (-((outerWeightVariance r : ℝ) * threshold / 2)) / 2

/-- At a positive rank, every nonnegative Chernoff parameter controls the
conditional Gaussian-chord upper tail through the exact lower-energy product. -/
theorem uniformFixedBlockGaussianChordConditionalKernel_highTail_measureReal_le_chernoff
    (n r : ℕ) (hr : 0 < r) (x y threshold c : ℝ) (hc : 0 ≤ c) (u : UniformFixedBlock n) :
    (uniformFixedBlockGaussianChordConditionalKernel n r x y u).real
      {t | uniformFixedBlockGaussianChordHighTailLevel r threshold < t} ≤
      Real.exp (c * threshold / 2) *
        ∏ _ : Fin r, (Real.sqrt (1 + c *
          (Real.toNNReal ((trainableVariance n : ℝ) * ∑ j,
            (Real.sin (u.1 j * x + u.2.1 j) -
              Real.sin (u.1 j * y + u.2.1 j)) ^ 2) : ℝ)))⁻¹ := by
  let a : ℝ := (outerWeightVariance r : ℝ)
  let energy : (Fin r → ℝ) → ℝ := fun v ↦ ∑ i, v i ^ 2
  let f : (Fin r → ℝ) → ℝ := fun v ↦
    Real.exp (-((outerWeightVariance r : ℝ) * ∑ i, v i ^ 2 / 2)) / 2
  have hrReal : 0 < (r : ℝ) := by exact_mod_cast hr
  have ha : 0 < a := by
    dsimp only [a]
    rw [outerWeightVariance_coe]
    positivity
  have hf : Measurable f := by
    dsimp only [f, energy]
    fun_prop
  have hsubset : f ⁻¹' Set.Ioi (uniformFixedBlockGaussianChordHighTailLevel r threshold) ⊆
      energy ⁻¹' Set.Iic threshold := by
    intro v hv
    change uniformFixedBlockGaussianChordHighTailLevel r threshold < f v at hv
    change energy v ≤ threshold
    have hhalf : (∑ i, v i ^ 2 / 2) = energy v / 2 := by
      dsimp only [energy]
      rw [Finset.sum_div]
    have hexp : Real.exp (-(a * threshold / 2)) <
        Real.exp (-(a * ∑ i, v i ^ 2 / 2)) := by
      apply (div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).mp
      simpa only [uniformFixedBlockGaussianChordHighTailLevel, f, a] using hv
    have harg : -(a * threshold / 2) < -(a * ∑ i, v i ^ 2 / 2) :=
      (Real.exp_lt_exp.mp hexp)
    rw [hhalf] at harg
    have hmul : a * energy v < a * threshold := by nlinarith
    exact le_of_lt (lt_of_mul_lt_mul_left hmul ha.le)
  have hchernoff :=
    uniformFixedBlockHiddenCoordinateChordVectorConditionalKernel_sq_measureReal_le_chernoff
      n r x y threshold c hc u
  have henergy_chernoff :
      (uniformFixedBlockHiddenCoordinateChordVectorConditionalKernel n r x y u).real
        (energy ⁻¹' Set.Iic threshold) ≤
      Real.exp (c * threshold / 2) *
        ∏ _ : Fin r, (Real.sqrt (1 + c *
          (Real.toNNReal ((trainableVariance n : ℝ) * ∑ j,
            (Real.sin (u.1 j * x + u.2.1 j) -
              Real.sin (u.1 j * y + u.2.1 j)) ^ 2) : ℝ)))⁻¹ := by
    change (uniformFixedBlockHiddenCoordinateChordVectorConditionalKernel n r x y u).real
      {v | ∑ i, v i ^ 2 ≤ threshold} ≤ _
    exact hchernoff
  let _ : IsFiniteMeasure
      (uniformFixedBlockHiddenCoordinateChordVectorConditionalKernel n r x y u) := by
    rw [uniformFixedBlockHiddenCoordinateChordVectorConditionalKernel_apply]
    infer_instance
  have hkernel : uniformFixedBlockGaussianChordConditionalKernel n r x y =
      (uniformFixedBlockHiddenCoordinateChordVectorConditionalKernel n r x y).map f := by
    rfl
  rw [hkernel, Kernel.map_apply _ hf]
  change (Measure.map f
    (uniformFixedBlockHiddenCoordinateChordVectorConditionalKernel n r x y u)).real
    (Set.Ioi (uniformFixedBlockGaussianChordHighTailLevel r threshold)) ≤ _
  rw [map_measureReal_apply hf measurableSet_Ioi]
  calc
    (uniformFixedBlockHiddenCoordinateChordVectorConditionalKernel n r x y u).real
        (f ⁻¹' Set.Ioi (uniformFixedBlockGaussianChordHighTailLevel r threshold)) ≤
        (uniformFixedBlockHiddenCoordinateChordVectorConditionalKernel n r x y u).real
          (energy ⁻¹' Set.Iic threshold) :=
      measureReal_mono hsubset (measure_ne_top _ _)
    _ ≤ Real.exp (c * threshold / 2) *
        ∏ _ : Fin r, (Real.sqrt (1 + c *
          (Real.toNNReal ((trainableVariance n : ℝ) * ∑ j,
            (Real.sin (u.1 j * x + u.2.1 j) -
              Real.sin (u.1 j * y + u.2.1 j)) ^ 2) : ℝ)))⁻¹ :=
      henergy_chernoff

/-- The conditional Gaussian-chord upper tail at the outer variance is the
profile-compatible specialization of the exact Chernoff family. -/
theorem uniformFixedBlockGaussianChordConditionalKernel_highTail_measureReal_le
    (n r : ℕ) (hr : 0 < r) (x y threshold : ℝ) (u : UniformFixedBlock n) :
    (uniformFixedBlockGaussianChordConditionalKernel n r x y u).real
      {t | uniformFixedBlockGaussianChordHighTailLevel r threshold < t} ≤
      Real.exp ((outerWeightVariance r : ℝ) * threshold / 2) *
        ∏ _ : Fin r, (Real.sqrt (1 + (outerWeightVariance r : ℝ) *
          (Real.toNNReal ((trainableVariance n : ℝ) * ∑ j,
            (Real.sin (u.1 j * x + u.2.1 j) -
              Real.sin (u.1 j * y + u.2.1 j)) ^ 2) : ℝ)))⁻¹ := by
  have hc : 0 ≤ (outerWeightVariance r : ℝ) := by
    rw [outerWeightVariance_coe]
    positivity
  simpa using uniformFixedBlockGaussianChordConditionalKernel_highTail_measureReal_le_chernoff
    n r hr x y threshold (outerWeightVariance r) hc u

/-- The same conditional upper-tail charge is two times the exponential
factor times the literal conditional Gaussian-chord profile. -/
theorem
    initializationUniformFixedBlockGaussianChordConditionalKernel_highTail_measureReal_le_profile
    (n r : ℕ) (hr : 0 < r) (x y threshold : ℝ) (z : InitializationCoordinate n r → ℝ) :
    (uniformFixedBlockGaussianChordConditionalKernel n r x y
      (initializationUniformFixedBlock n r z)).real
      {t | uniformFixedBlockGaussianChordHighTailLevel r threshold < t} ≤
      2 * Real.exp ((outerWeightVariance r : ℝ) * threshold / 2) *
        initializationUniformFixedBlockGaussianChordProfile n r x y z := by
  calc
    (uniformFixedBlockGaussianChordConditionalKernel n r x y
        (initializationUniformFixedBlock n r z)).real
        {t | uniformFixedBlockGaussianChordHighTailLevel r threshold < t} ≤
        Real.exp ((outerWeightVariance r : ℝ) * threshold / 2) *
          ∏ _ : Fin r, (Real.sqrt (1 + (outerWeightVariance r : ℝ) *
            (Real.toNNReal ((trainableVariance n : ℝ) * ∑ j,
              (Real.sin ((initializationUniformFixedBlock n r z).1 j * x +
                (initializationUniformFixedBlock n r z).2.1 j) -
                Real.sin ((initializationUniformFixedBlock n r z).1 j * y +
                  (initializationUniformFixedBlock n r z).2.1 j)) ^ 2) : ℝ)))⁻¹ :=
      uniformFixedBlockGaussianChordConditionalKernel_highTail_measureReal_le
        n r hr x y threshold (initializationUniformFixedBlock n r z)
    _ = 2 * Real.exp ((outerWeightVariance r : ℝ) * threshold / 2) *
        ∫ t, t ∂uniformFixedBlockGaussianChordConditionalKernel n r x y
          (initializationUniformFixedBlock n r z) := by
      rw [uniformFixedBlockGaussianChordConditionalKernel_integral_id]
      ring
    _ = 2 * Real.exp ((outerWeightVariance r : ℝ) * threshold / 2) *
        initializationUniformFixedBlockGaussianChordProfile n r x y z := by
      rw [← initializationUniformFixedBlockGaussianChordProfile_eq_conditionalMean]

end

end MMNNTrain
