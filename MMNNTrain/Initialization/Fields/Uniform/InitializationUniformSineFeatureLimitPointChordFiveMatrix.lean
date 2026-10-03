import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureLimitPointChordAeNonzero
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureWeightedLimitFiveMatrix

/-!
Strict limiting five-test matrices for point and off-diagonal compactified-chord sections.
-/

namespace MMNNTrain

open Filter MeasureTheory Set

noncomputable section

/-- The off-diagonal limiting divided-difference section restricted to the compact source
interval. -/
def uniformSineFeatureLimitOffDiagonalChordCompactSection
    (x y : ℝ) : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
  ⟨fun z ↦ (uniformSineFeatureInner x z - uniformSineFeatureInner y z) / (x - y),
    (((uniformSineFeatureLimitChordDifferenceCompactSection x y).continuous).div_const
      (x - y))⟩

/-- An off-diagonal divided-difference section is nonzero almost everywhere. -/
theorem ae_ne_zero_uniformSineFeatureLimitOffDiagonalChordCompactSection
    {x y : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hy : y ∈ Set.Icc (-1 : ℝ) 1)
    (hxy : x ≠ y) :
    ∀ᵐ z ∂normalizedIntervalMeasure,
      uniformSineFeatureCompactDensityExtension
        (uniformSineFeatureLimitOffDiagonalChordCompactSection x y) z ≠ 0 := by
  apply ae_ne_zero_uniformSineFeatureCompactDensityExtension_of_analyticOnNhd
    (fun z ↦ (uniformSineFeatureInner x z - uniformSineFeatureInner y z) / (x - y))
  · show AnalyticOnNhd ℝ
      ((fun z ↦ uniformSineFeatureInner x z - uniformSineFeatureInner y z) · / (x - y))
        Set.univ
    exact ((analyticOnNhd_uniformSineFeatureInner_right x).sub
      (analyticOnNhd_uniformSineFeatureInner_right y)).div_const
  · obtain ⟨z, hz⟩ : ∃ z : ℝ,
        uniformSineFeatureInner x z - uniformSineFeatureInner y z ≠ 0 := by
      by_contra hnone
      apply uniformSineFeatureLimitChordDifferenceSection_ne_zero hx hy hxy
      funext z
      by_contra hz
      exact hnone ⟨z, hz⟩
    exact ⟨z, div_ne_zero hz (sub_ne_zero.mpr hxy)⟩
  · intro z
    rfl

/-- Every limiting point section produces a strictly positive five-test determinant. -/
theorem det_diagonalGaussianChordReferenceWeightedFiveTestMatrixLimit_point_pos (x : ℝ) :
    0 < (diagonalGaussianChordReferenceWeightedFiveTestMatrixLimit
      (uniformSineFeatureLimitPointCompactSection x)).det :=
  det_diagonalGaussianChordReferenceWeightedFiveTestMatrixLimit_pos _
    (ae_ne_zero_uniformSineFeatureLimitPointCompactSection x)

/-- Every off-diagonal limiting compactified chord produces a strictly positive five-test
determinant. -/
theorem det_diagonalGaussianChordReferenceWeightedFiveTestMatrixLimit_offDiagonal_pos
    {x y : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hy : y ∈ Set.Icc (-1 : ℝ) 1)
    (hxy : x ≠ y) :
    0 < (diagonalGaussianChordReferenceWeightedFiveTestMatrixLimit
      (uniformSineFeatureLimitOffDiagonalChordCompactSection x y)).det :=
  det_diagonalGaussianChordReferenceWeightedFiveTestMatrixLimit_pos _
    (ae_ne_zero_uniformSineFeatureLimitOffDiagonalChordCompactSection hx hy hxy)

end

end MMNNTrain
