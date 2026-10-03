import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedBlockGaussianChordConditionalTail
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedBlockHiddenChordQuadraticUpperChernoff

/-!
The complementary conditional lower tail for the Gaussian hidden-chord kernel.

A chord below an energy level forces large hidden-chord energy.  This is still
pointwise in the common uniform block, with the positive-Laplace admissibility
condition retained explicitly.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- At positive rank, the conditional Gaussian-chord lower tail is bounded by
the existing upper-energy Chernoff product. -/
theorem uniformFixedBlockGaussianChordConditionalKernel_lowTail_measureReal_le
    (n r : ℕ) (hr : 0 < r) (x y threshold c : ℝ) (hc : 0 ≤ c)
    (u : UniformFixedBlock n)
    (hcv : c * (Real.toNNReal ((trainableVariance n : ℝ) * ∑ j,
      (Real.sin (u.1 j * x + u.2.1 j) -
        Real.sin (u.1 j * y + u.2.1 j)) ^ 2) : ℝ) < 1) :
    (uniformFixedBlockGaussianChordConditionalKernel n r x y u).real
      {t | t < uniformFixedBlockGaussianChordHighTailLevel r threshold} ≤
      Real.exp (-(c * threshold / 2)) *
        ∏ _ : Fin r, (Real.sqrt (1 - c *
          (Real.toNNReal ((trainableVariance n : ℝ) * ∑ j,
            (Real.sin (u.1 j * x + u.2.1 j) -
              Real.sin (u.1 j * y + u.2.1 j)) ^ 2) : ℝ)))⁻¹ := by
  let a : ℝ := outerWeightVariance r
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
  have hsubset : f ⁻¹' Set.Iio (uniformFixedBlockGaussianChordHighTailLevel r threshold) ⊆
      energy ⁻¹' Set.Ici threshold := by
    intro v hv
    change f v < uniformFixedBlockGaussianChordHighTailLevel r threshold at hv
    change threshold ≤ energy v
    have hhalf : (∑ i, v i ^ 2 / 2) = energy v / 2 := by
      dsimp only [energy]
      rw [Finset.sum_div]
    have hexp : Real.exp (-(a * ∑ i, v i ^ 2 / 2)) <
        Real.exp (-(a * threshold / 2)) := by
      apply (div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).mp
      simpa only [uniformFixedBlockGaussianChordHighTailLevel, f, a] using hv
    have harg : -(a * ∑ i, v i ^ 2 / 2) < -(a * threshold / 2) :=
      Real.exp_lt_exp.mp hexp
    rw [hhalf] at harg
    have hmul : a * threshold < a * energy v := by nlinarith
    exact le_of_lt (lt_of_mul_lt_mul_left hmul ha.le)
  have hchernoff :=
    uniformFixedBlockHiddenCoordinateChordVectorConditionalKernel_sq_measureReal_ge_chernoff
      n r x y threshold c hc u hcv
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
    (Set.Iio (uniformFixedBlockGaussianChordHighTailLevel r threshold)) ≤ _
  rw [map_measureReal_apply hf measurableSet_Iio]
  calc
    (uniformFixedBlockHiddenCoordinateChordVectorConditionalKernel n r x y u).real
        (f ⁻¹' Set.Iio (uniformFixedBlockGaussianChordHighTailLevel r threshold)) ≤
        (uniformFixedBlockHiddenCoordinateChordVectorConditionalKernel n r x y u).real
          (energy ⁻¹' Set.Ici threshold) :=
      measureReal_mono hsubset (measure_ne_top _ _)
    _ ≤ Real.exp (-(c * threshold / 2)) *
        ∏ _ : Fin r, (Real.sqrt (1 - c *
          (Real.toNNReal ((trainableVariance n : ℝ) * ∑ j,
            (Real.sin (u.1 j * x + u.2.1 j) -
              Real.sin (u.1 j * y + u.2.1 j)) ^ 2) : ℝ)))⁻¹ := by
      change (uniformFixedBlockHiddenCoordinateChordVectorConditionalKernel n r x y u).real
        {v | threshold ≤ ∑ i, v i ^ 2} ≤ _
      exact hchernoff

end

end MMNNTrain
