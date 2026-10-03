import MMNNTrain.Model.Calculus.PopulationGradient
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
Continuity of normalized source integrals in finite-dimensional parameters.

The normalized source law is supported on `[-1, 1]`, whereas Mathlib's
compact-parametric integral theorem is stated for an integral restricted to a
compact set.  This module records the small support-transport step once, so
later population-gradient continuity proofs only need joint continuity of
their scalar integrands.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- A jointly continuous scalar integrand has a continuous integral against
the normalized source law.  The proof uses compactness only on the literal
support interval and then transports the restricted integral back to the
normalized measure. -/
theorem continuous_parametric_normalizedInterval_integral_of_continuous
    {P : Type*} [TopologicalSpace P] [FirstCountableTopology P]
    [LocallyCompactSpace P] (F : P → ℝ → ℝ)
    (hF : Continuous F.uncurry) :
    Continuous (fun p ↦ ∫ x, F p x ∂normalizedIntervalMeasure) := by
  let _ : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  have hcompact : Continuous (fun p ↦
      ∫ x in Set.Icc (-1 : ℝ) 1, F p x ∂normalizedIntervalMeasure) :=
    continuous_parametric_integral_of_continuous hF isCompact_Icc
  have hsupport : ∀ᵐ x ∂normalizedIntervalMeasure, x ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [normalizedIntervalMeasure]
    exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc)
      (1 / 2 : ENNReal)
  have hrestrict (p : P) :
      (∫ x in Set.Icc (-1 : ℝ) 1, F p x ∂normalizedIntervalMeasure) =
        ∫ x, F p x ∂normalizedIntervalMeasure := by
    rw [← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards [hsupport] with x hx
    simp [hx]
  have heq : (fun p ↦ ∫ x, F p x ∂normalizedIntervalMeasure) =
      fun p ↦ ∫ x in Set.Icc (-1 : ℝ) 1, F p x ∂normalizedIntervalMeasure := by
    funext p
    exact (hrestrict p).symm
  rw [heq]
  exact hcompact

end

end MMNNTrain
