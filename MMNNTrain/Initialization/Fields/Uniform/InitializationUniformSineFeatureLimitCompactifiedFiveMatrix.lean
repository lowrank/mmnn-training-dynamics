import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureLimitCompactifiedSection
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureLimitDiagonalSectionAnalytic
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureLimitPointChordFiveMatrix

/-!
Strict limiting five-test matrices on the full compactified chord chart.

The analytic zero-set argument now includes the derivative-valued diagonal, so the single
compactified family has a strictly positive determinant at every pair of source endpoints.
-/

namespace MMNNTrain

open Filter MeasureTheory Set

noncomputable section

/-- The limiting diagonal derivative section restricted to the compact source interval. -/
def uniformSineFeatureLimitDiagonalChordCompactSection
    (x : ℝ) : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
  ⟨fun z ↦ uniformSineFeatureLimitDiagonalChordSection x z, by
    rw [continuous_iff_continuousAt]
    intro z
    exact ((analyticOnNhd_uniformSineFeatureLimitDiagonalChordSection x)
      z.1 (Set.mem_univ z.1)).continuousAt.comp continuousAt_subtype_val⟩

/-- A diagonal derivative section is nonzero almost everywhere. -/
theorem ae_ne_zero_uniformSineFeatureLimitDiagonalChordCompactSection
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ∀ᵐ z ∂normalizedIntervalMeasure,
      uniformSineFeatureCompactDensityExtension
        (uniformSineFeatureLimitDiagonalChordCompactSection x) z ≠ 0 := by
  apply ae_ne_zero_uniformSineFeatureCompactDensityExtension_of_analyticOnNhd
    (uniformSineFeatureLimitDiagonalChordSection x)
    (analyticOnNhd_uniformSineFeatureLimitDiagonalChordSection x)
  · by_contra hnone
    apply uniformSineFeatureLimitDiagonalChordSection_ne_zero hx
    funext z
    by_contra hz
    exact hnone ⟨z, hz⟩
  · intro z
    rfl

/-- The full compactified limiting chord section as a compact continuous function. -/
def uniformSineFeatureLimitCompactifiedChordCompactSection
    (x y : ℝ) : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
  if x = y then uniformSineFeatureLimitDiagonalChordCompactSection x
  else uniformSineFeatureLimitOffDiagonalChordCompactSection x y

/-- The compact continuous representative agrees with the scalar compactified section. -/
theorem uniformSineFeatureLimitCompactifiedChordCompactSection_apply
    (x y : ℝ) (z : Set.Icc (-1 : ℝ) 1) :
    uniformSineFeatureLimitCompactifiedChordCompactSection x y z =
      uniformSineFeatureLimitCompactifiedChordSection x y z := by
  by_cases hxy : x = y
  · simp [uniformSineFeatureLimitCompactifiedChordCompactSection,
      uniformSineFeatureLimitCompactifiedChordSection, hxy,
      uniformSineFeatureLimitDiagonalChordCompactSection]
  · simp only [uniformSineFeatureLimitCompactifiedChordCompactSection, hxy]
    rw [uniformSineFeatureLimitCompactifiedChordSection_of_ne hxy]
    rfl

/-- Every compactified limiting chord section is nonzero almost everywhere. -/
theorem ae_ne_zero_uniformSineFeatureLimitCompactifiedChordCompactSection
    {x y : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    ∀ᵐ z ∂normalizedIntervalMeasure,
      uniformSineFeatureCompactDensityExtension
        (uniformSineFeatureLimitCompactifiedChordCompactSection x y) z ≠ 0 := by
  by_cases hxy : x = y
  · subst y
    simpa [uniformSineFeatureLimitCompactifiedChordCompactSection] using
      ae_ne_zero_uniformSineFeatureLimitDiagonalChordCompactSection hx
  · simp only [uniformSineFeatureLimitCompactifiedChordCompactSection, hxy]
    exact ae_ne_zero_uniformSineFeatureLimitOffDiagonalChordCompactSection hx hy hxy

/-- Every endpoint pair in the source interval produces a strictly positive compactified-chord
five-test determinant. -/
theorem det_diagonalGaussianChordReferenceWeightedFiveTestMatrixLimit_compactified_pos
    {x y : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    0 < (diagonalGaussianChordReferenceWeightedFiveTestMatrixLimit
      (uniformSineFeatureLimitCompactifiedChordCompactSection x y)).det :=
  det_diagonalGaussianChordReferenceWeightedFiveTestMatrixLimit_pos _
    (ae_ne_zero_uniformSineFeatureLimitCompactifiedChordCompactSection hx hy)

end

end MMNNTrain
