import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationNonAmplitudeFrequencySupport
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedBlockCompactifiedChordSectionApproximation
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureGenericStrictQuadratic
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureLimitCompactifiedFiveMatrix

/-!
The environment-dependent compactified chord section, restricted to the compact source
interval.  This packages the existing pointwise envelope and uniform approximation as
continuous-map norm bounds for use by the adapted operator comparison.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- Restriction of the environment-dependent compactified chord section to the source interval. -/
def nonAmplitudeEnvironmentCompactifiedChordCompactSection
    (n r : ℕ) (x y : ℝ) (e : NonAmplitudeEnvironment n r) : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
  ⟨fun s ↦ nonAmplitudeEnvironmentCompactifiedChordSection n r x y e s,
    (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e).comp
      continuous_subtype_val⟩

/-- Evaluation of the compact restriction agrees with the original section. -/
@[simp]
theorem nonAmplitudeEnvironmentCompactifiedChordCompactSection_apply
    (n r : ℕ) (x y : ℝ) (e : NonAmplitudeEnvironment n r) (s : Set.Icc (-1 : ℝ) 1) :
    nonAmplitudeEnvironmentCompactifiedChordCompactSection n r x y e s =
      nonAmplitudeEnvironmentCompactifiedChordSection n r x y e s :=
  rfl

/-- The canonical real-line extension agrees with the original section on the source interval. -/
theorem uniformSineFeatureCompactDensityExtension_environmentCompactifiedChord_eq
    (n r : ℕ) (x y : ℝ) (e : NonAmplitudeEnvironment n r)
    (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    uniformSineFeatureCompactDensityExtension
        (nonAmplitudeEnvironmentCompactifiedChordCompactSection n r x y e) s =
      nonAmplitudeEnvironmentCompactifiedChordSection n r x y e s := by
  rw [uniformSineFeatureCompactDensityExtension_of_mem _ s hs]
  rfl

/-- Unit frequency support gives the compact restriction continuous-map norm at most one. -/
theorem norm_nonAmplitudeEnvironmentCompactifiedChordCompactSection_le_one
    {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (he : e ∈ nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r) (x y : ℝ) :
    ‖nonAmplitudeEnvironmentCompactifiedChordCompactSection n r x y e‖ ≤ 1 := by
  apply (ContinuousMap.norm_le _ zero_le_one).2
  intro s
  rw [Real.norm_eq_abs]
  exact abs_nonAmplitudeEnvironmentCompactifiedChordSection_le_one_of_mem
    hn e he x y s

/-- Outside the source-tail event, the compact restriction is uniformly close to its limit. -/
theorem norm_nonAmplitudeEnvironmentCompactifiedChordCompactSection_sub_limit_le_of_not_mem
    {n r N : ℕ} (x y sectionEpsilon : ℝ)
    (z : InitializationCoordinate n r → ℝ)
    (hgood : z ∉
      initializationCompactifiedChordSourceUniformTailEvent n r N x y sectionEpsilon) :
    ‖nonAmplitudeEnvironmentCompactifiedChordCompactSection n r x y
          (nonAmplitudeEnvironmentTuple n r z) -
        uniformSineFeatureLimitCompactifiedChordCompactSection x y‖ ≤
      sectionEpsilon + 4 / (N : ℝ) := by
  have hnonneg : 0 ≤ sectionEpsilon + 4 / (N : ℝ) := by
    have hpoint := abs_nonAmplitudeEnvironmentCompactifiedChordSection_sub_limit_le_of_not_mem
      x y sectionEpsilon z hgood (0 : ℝ) (by constructor <;> norm_num)
    exact (abs_nonneg _).trans hpoint
  apply (ContinuousMap.norm_le _ hnonneg).2
  intro s
  rw [Real.norm_eq_abs]
  change |nonAmplitudeEnvironmentCompactifiedChordSection n r x y
      (nonAmplitudeEnvironmentTuple n r z) s -
    uniformSineFeatureLimitCompactifiedChordCompactSection x y s| ≤
      sectionEpsilon + 4 / (N : ℝ)
  rw [uniformSineFeatureLimitCompactifiedChordCompactSection_apply]
  exact abs_nonAmplitudeEnvironmentCompactifiedChordSection_sub_limit_le_of_not_mem
    x y sectionEpsilon z hgood s s.property

end

end MMNNTrain
