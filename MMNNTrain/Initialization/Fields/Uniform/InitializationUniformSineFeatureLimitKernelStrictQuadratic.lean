import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureGenericStrictQuadratic
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureWeightContinuity

/-!
Strict quadratic positivity of the literal limiting Gaussian-chord kernel.

The radial factors in the kernel are absorbed into the compact density.  The
generic tensor/Stone--Weierstrass strictness theorem then applies directly.
-/

namespace MMNNTrain

open Filter MeasureTheory Set

noncomputable section

/-- A compact source density after absorbing the positive radial Gaussian
factor from the limiting kernel. -/
def uniformSineFeatureCompactRadialDensity
    (h : C(Set.Icc (-1 : ℝ) 1, ℝ)) : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
  uniformSineFeatureCompactGaussianWeight * h

/-- Multiplication by the strictly positive radial factor preserves
nonzeroness of a compact density. -/
theorem uniformSineFeatureCompactRadialDensity_ne_zero
    (h : C(Set.Icc (-1 : ℝ) 1, ℝ)) (hne : h ≠ 0) :
    uniformSineFeatureCompactRadialDensity h ≠ 0 := by
  intro hzero
  apply hne
  ext x
  have hx := DFunLike.congr_fun hzero x
  change uniformSineFeatureGaussianWeight x * h x = 0 at hx
  exact (mul_eq_zero.mp hx).resolve_left (uniformSineFeatureGaussianWeight_pos x).ne'

private theorem ae_mem_sourceInterval_prod :
    ∀ᵐ p ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure),
      p.1 ∈ Set.Icc (-1 : ℝ) 1 ∧ p.2 ∈ Set.Icc (-1 : ℝ) 1 := by
  have hsource : ∀ᵐ x ∂normalizedIntervalMeasure, x ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [normalizedIntervalMeasure]
    exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) (1 / 2 : ENNReal)
  have hmeas : MeasurableSet
      {p : ℝ × ℝ | p.1 ∈ Set.Icc (-1 : ℝ) 1 ∧ p.2 ∈ Set.Icc (-1 : ℝ) 1} := by
    change MeasurableSet
      (Prod.fst ⁻¹' Set.Icc (-1 : ℝ) 1 ∩ Prod.snd ⁻¹' Set.Icc (-1 : ℝ) 1)
    exact (measurableSet_Icc.preimage measurable_fst).inter
      (measurableSet_Icc.preimage measurable_snd)
  apply (Measure.ae_prod_iff_ae_ae hmeas).2
  filter_upwards [hsource] with x hx
  filter_upwards [hsource] with y hy
  exact ⟨hx, hy⟩

/-- The literal limiting Gaussian-chord kernel has a strictly positive
quadratic form at every nonzero continuous compact source density. -/
theorem integral_diagonalGaussianChordReferenceLimitKernel_mul_compactDensity_pos
    (h : C(Set.Icc (-1 : ℝ) 1, ℝ)) (hne : h ≠ 0) :
    0 < ∫ p : ℝ × ℝ,
      diagonalGaussianChordReferenceLimitKernel p.1 p.2 *
        uniformSineFeatureCompactDensityExtension h p.1 *
          uniformSineFeatureCompactDensityExtension h p.2
      ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure) := by
  let hr := uniformSineFeatureCompactRadialDensity h
  have hrne : hr ≠ 0 := uniformSineFeatureCompactRadialDensity_ne_zero h hne
  have hstrict :=
    integral_exp_uniformSineFeatureInner_mul_compactDensityExtension_pos hr hrne
  have heq :
      (∫ p : ℝ × ℝ,
        diagonalGaussianChordReferenceLimitKernel p.1 p.2 *
          uniformSineFeatureCompactDensityExtension h p.1 *
            uniformSineFeatureCompactDensityExtension h p.2
        ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure)) =
      (1 / 2 : ℝ) * ∫ p : ℝ × ℝ,
        Real.exp (uniformSineFeatureInner p.1 p.2 / 9) *
          uniformSineFeatureCompactDensityExtension hr p.1 *
            uniformSineFeatureCompactDensityExtension hr p.2
        ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_mem_sourceInterval_prod] with p hp
    rw [diagonalGaussianChordReferenceLimitKernel_eq_radial_inner,
      uniformSineFeatureCompactDensityExtension_of_mem h p.1 hp.1,
      uniformSineFeatureCompactDensityExtension_of_mem h p.2 hp.2,
      uniformSineFeatureCompactDensityExtension_of_mem hr p.1 hp.1,
      uniformSineFeatureCompactDensityExtension_of_mem hr p.2 hp.2]
    change
      (uniformSineFeatureGaussianWeight p.1 * uniformSineFeatureGaussianWeight p.2 *
          Real.exp (uniformSineFeatureInner p.1 p.2 / 9) / 2) * h ⟨p.1, hp.1⟩ *
            h ⟨p.2, hp.2⟩ =
        (1 / 2 : ℝ) *
          (Real.exp (uniformSineFeatureInner p.1 p.2 / 9) *
            (uniformSineFeatureGaussianWeight p.1 * h ⟨p.1, hp.1⟩) *
              (uniformSineFeatureGaussianWeight p.2 * h ⟨p.2, hp.2⟩))
    ring
  rw [heq]
  exact mul_pos (by norm_num) hstrict

end

end MMNNTrain
