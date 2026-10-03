import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureGenericStrictQuadratic
import Mathlib.Analysis.Analytic.Order
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
Null zero sets for nontrivial real-analytic source sections.

Mathlib's isolated-zero theorem places the nonzero locus in the codiscrete
filter.  On the compact training interval this leaves only finitely many
zeros, hence a null set for the normalized source law.
-/

namespace MMNNTrain

open Filter MeasureTheory Set

noncomputable section

/-- A globally real-analytic function which is nonzero somewhere is nonzero
almost everywhere under the normalized source measure. -/
theorem ae_ne_zero_normalizedIntervalMeasure_of_analyticOnNhd_of_exists_ne_zero
    (f : ℝ → ℝ) (hf : AnalyticOnNhd ℝ f Set.univ)
    (hne : ∃ x : ℝ, f x ≠ 0) :
    ∀ᵐ x ∂normalizedIntervalMeasure, f x ≠ 0 := by
  obtain ⟨x₀, hx₀⟩ := hne
  let K : Set ℝ := Set.Icc (-1 : ℝ) 1
  have hcodiscrete : f ⁻¹' ({0} : Set ℝ)ᶜ ∈ Filter.codiscrete ℝ :=
    hf.preimage_zero_mem_codiscrete hx₀
  have hwithin : f ⁻¹' ({0} : Set ℝ)ᶜ ∈ Filter.codiscreteWithin K := by
    have hle : Filter.codiscreteWithin K ≤ Filter.codiscrete ℝ :=
      (codiscreteWithin_le_codiscrete_inf_principal K).trans inf_le_left
    exact hle hcodiscrete
  have hfinite : (K ∩ {x : ℝ | f x = 0}).Finite := by
    have hdiff := (isCompact_Icc : IsCompact K).finite_sdiff_of_mem_codiscreteWithin hwithin
    have heq : K ∩ {x : ℝ | f x = 0} = K \ f ⁻¹' ({0} : Set ℝ)ᶜ := by
      ext x
      simp
    rw [heq]
    exact hdiff
  have hcontinuous : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro x
    exact (hf x (Set.mem_univ x)).continuousAt
  have hzeroMeasurable : MeasurableSet {x : ℝ | f x = 0} :=
    (isClosed_eq hcontinuous continuous_const).measurableSet
  rw [ae_iff]
  change normalizedIntervalMeasure {x : ℝ | ¬f x ≠ 0} = 0
  rw [show {x : ℝ | ¬f x ≠ 0} = {x : ℝ | f x = 0} by ext x; simp]
  rw [normalizedIntervalMeasure, Measure.smul_apply,
    Measure.restrict_apply hzeroMeasurable]
  simp only [smul_eq_mul]
  have hfinite' : ({x : ℝ | f x = 0} ∩ Set.Icc (-1 : ℝ) 1).Finite := by
    simpa only [K, Set.inter_comm] using hfinite
  rw [hfinite'.measure_zero volume]
  simp

/-- Restricting a nontrivial globally analytic function to the compact
source interval, then clamping it, preserves almost-everywhere nonvanishing
for the normalized source law. -/
theorem ae_ne_zero_uniformSineFeatureCompactDensityExtension_of_analyticOnNhd
    (f : ℝ → ℝ) (hf : AnalyticOnNhd ℝ f Set.univ)
    (hne : ∃ x : ℝ, f x ≠ 0) (h : C(Set.Icc (-1 : ℝ) 1, ℝ))
    (hh : ∀ x : Set.Icc (-1 : ℝ) 1, h x = f x) :
    ∀ᵐ x ∂normalizedIntervalMeasure,
      uniformSineFeatureCompactDensityExtension h x ≠ 0 := by
  have hsource : ∀ᵐ x ∂normalizedIntervalMeasure, x ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [normalizedIntervalMeasure]
    exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) (1 / 2 : ENNReal)
  have hanalytic :=
    ae_ne_zero_normalizedIntervalMeasure_of_analyticOnNhd_of_exists_ne_zero f hf hne
  filter_upwards [hsource, hanalytic] with x hx hfx
  rw [uniformSineFeatureCompactDensityExtension_of_mem h x hx, hh]
  exact hfx

end

end MMNNTrain
