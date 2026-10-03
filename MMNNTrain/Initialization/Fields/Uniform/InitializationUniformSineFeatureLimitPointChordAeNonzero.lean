import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureInnerSinc
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureLimitSectionNonzero
import MMNNTrain.Model.MathematicalAdapters.RealAnalyticZeroSet

/-!
Almost-everywhere nonvanishing of limiting point and off-diagonal chord sections.

The explicit sinc formula supplies real analyticity, while the Hilbert-space separation
argument supplies nontriviality.  Mathlib's isolated-zero theorem then makes the zero set
null for the normalized source law.
-/

namespace MMNNTrain

open Filter MeasureTheory Set

noncomputable section

private theorem continuous_uniformSineFeatureInner_right (x : ℝ) :
    Continuous (fun z : ℝ ↦ uniformSineFeatureInner x z) := by
  rw [continuous_iff_continuousAt]
  intro z
  exact (analyticAt_uniformSineFeatureInner_right x z).continuousAt

/-- The limiting point section restricted to the compact source interval. -/
def uniformSineFeatureLimitPointCompactSection (x : ℝ) : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
  ⟨fun z ↦ uniformSineFeatureInner x z,
    (continuous_uniformSineFeatureInner_right x).comp continuous_subtype_val⟩

/-- The limiting chord-difference section restricted to the compact source interval. -/
def uniformSineFeatureLimitChordDifferenceCompactSection (x y : ℝ) :
    C(Set.Icc (-1 : ℝ) 1, ℝ) :=
  ⟨fun z ↦ uniformSineFeatureInner x z - uniformSineFeatureInner y z,
    ((continuous_uniformSineFeatureInner_right x).sub
      (continuous_uniformSineFeatureInner_right y)).comp continuous_subtype_val⟩

/-- Every limiting point section is nonzero almost everywhere under the source law. -/
theorem ae_ne_zero_uniformSineFeatureLimitPointCompactSection (x : ℝ) :
    ∀ᵐ z ∂normalizedIntervalMeasure,
      uniformSineFeatureCompactDensityExtension
        (uniformSineFeatureLimitPointCompactSection x) z ≠ 0 := by
  apply ae_ne_zero_uniformSineFeatureCompactDensityExtension_of_analyticOnNhd
    (fun z ↦ uniformSineFeatureInner x z)
    (analyticOnNhd_uniformSineFeatureInner_right x)
  · exact ⟨x, by
      rw [uniformSineFeatureInner_self]
      exact (uniformSineFeatureNormSq_pos x).ne'⟩
  · intro z
    rfl

/-- Every off-diagonal limiting chord-difference section with endpoints in the training
interval is nonzero almost everywhere under the source law. -/
theorem ae_ne_zero_uniformSineFeatureLimitChordDifferenceCompactSection
    {x y : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hy : y ∈ Set.Icc (-1 : ℝ) 1)
    (hxy : x ≠ y) :
    ∀ᵐ z ∂normalizedIntervalMeasure,
      uniformSineFeatureCompactDensityExtension
        (uniformSineFeatureLimitChordDifferenceCompactSection x y) z ≠ 0 := by
  apply ae_ne_zero_uniformSineFeatureCompactDensityExtension_of_analyticOnNhd
    (fun z ↦ uniformSineFeatureInner x z - uniformSineFeatureInner y z)
    ((analyticOnNhd_uniformSineFeatureInner_right x).sub
      (analyticOnNhd_uniformSineFeatureInner_right y))
  · by_contra hnone
    apply uniformSineFeatureLimitChordDifferenceSection_ne_zero hx hy hxy
    funext z
    by_contra hz
    exact hnone ⟨z, hz⟩
  · intro z
    rfl

end

end MMNNTrain
