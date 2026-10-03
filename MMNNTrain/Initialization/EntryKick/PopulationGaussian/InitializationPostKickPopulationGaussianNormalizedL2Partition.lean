import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianBoundaryLayer

/-!
# Normalized source L2 partition bound

An interior pointwise error estimate and a separate boundary-layer square
integral estimate combine without losing a measure factor: the normalized
source interval has total mass one.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

private instance : IsProbabilityMeasure normalizedIntervalMeasure := ⟨by
  rw [normalizedIntervalMeasure_univ]⟩

/-- Partition normalized source `L²` into a measurable exceptional set and
its complement.  A uniform complement bound costs at most `E²`, since the
normalized source measure has mass one. -/
theorem integral_sq_normalizedIntervalMeasure_le_sq_add_of_off_set_bound
    {S : Set ℝ} (hS : MeasurableSet S) {f : ℝ → ℝ} {E D : ℝ}
    (hf : MemLp f 2 normalizedIntervalMeasure) (hE : 0 ≤ E)
    (hoff : ∀ᵐ x ∂(normalizedIntervalMeasure.restrict Sᶜ), |f x| ≤ E)
    (hboundary :
      ∫ x, f x ^ 2 ∂(normalizedIntervalMeasure.restrict S) ≤ D) :
    ∫ x, f x ^ 2 ∂normalizedIntervalMeasure ≤ E ^ 2 + D := by
  have hoffIntegral :
      ∫ x, f x ^ 2 ∂(normalizedIntervalMeasure.restrict Sᶜ) ≤ E ^ 2 := by
    calc
      (∫ x, f x ^ 2 ∂(normalizedIntervalMeasure.restrict Sᶜ)) ≤
          ∫ _x, E ^ 2 ∂(normalizedIntervalMeasure.restrict Sᶜ) := by
        apply integral_mono_ae
        · exact hf.integrable_sq.integrableOn
        · exact integrable_const _
        · filter_upwards [hoff] with x hx
          simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (f x)) hE).2 hx
      _ = E ^ 2 * normalizedIntervalMeasure.real Sᶜ := by
        rw [integral_const, measureReal_restrict_apply_univ]
        simp only [smul_eq_mul, mul_comm]
      _ ≤ E ^ 2 * 1 := by
        exact mul_le_mul_of_nonneg_left measureReal_le_one (sq_nonneg E)
      _ = E ^ 2 := mul_one _
  rw [← integral_add_compl hS hf.integrable_sq]
  calc
    (∫ x, f x ^ 2 ∂(normalizedIntervalMeasure.restrict S)) +
        ∫ x, f x ^ 2 ∂(normalizedIntervalMeasure.restrict Sᶜ) ≤
        D + E ^ 2 := add_le_add hboundary hoffIntegral
    _ = E ^ 2 + D := add_comm D (E ^ 2)

/-- Boundary-layer specialization of the normalized source partition bound. -/
theorem integral_sq_normalizedIntervalMeasure_le_sq_add_boundaryLayer
    {d : ℝ} {f : ℝ → ℝ} {E D : ℝ}
    (hf : MemLp f 2 normalizedIntervalMeasure) (hE : 0 ≤ E)
    (hoff : ∀ᵐ x ∂(normalizedIntervalMeasure.restrict
      (postKickPopulationBoundaryLayer d)ᶜ), |f x| ≤ E)
    (hboundary :
      ∫ x, f x ^ 2 ∂(normalizedIntervalMeasure.restrict
        (postKickPopulationBoundaryLayer d)) ≤ D) :
    ∫ x, f x ^ 2 ∂normalizedIntervalMeasure ≤ E ^ 2 + D := by
  exact integral_sq_normalizedIntervalMeasure_le_sq_add_of_off_set_bound
    (measurableSet_postKickPopulationBoundaryLayer d) hf hE hoff hboundary

end

end MMNNTrain
