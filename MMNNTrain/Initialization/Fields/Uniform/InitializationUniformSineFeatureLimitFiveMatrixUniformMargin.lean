import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureLimitCompactSectionContinuity
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureWeightedLimitFiveMatrixContinuity

/-!
Uniform positive determinant margins for the limiting point and compactified-chord charts.

Pointwise strict positivity is combined with continuity and compactness.  This is the
finite-five-test replacement for invoking unavailable infinite-dimensional singular values.
-/

namespace MMNNTrain

open Set

noncomputable section

set_option maxRecDepth 4096

/-- The limiting point-section five-test determinants have one positive floor over the whole
training interval. -/
theorem exists_pos_uniform_pointWeightedFiveTestMatrixLimit_det_lower :
    ∃ d : ℝ, 0 < d ∧ ∀ x : Set.Icc (-1 : ℝ) 1,
      d ≤ (diagonalGaussianChordReferenceWeightedFiveTestMatrixLimit
        (uniformSineFeatureLimitPointCompactSection x)).det := by
  have hsection : Continuous (fun x : Set.Icc (-1 : ℝ) 1 ↦
      uniformSineFeatureLimitPointCompactSection (x : ℝ)) :=
    continuous_uniformSineFeatureLimitPointCompactSection.comp continuous_subtype_val
  have hf : Continuous (fun x : Set.Icc (-1 : ℝ) 1 ↦
      (diagonalGaussianChordReferenceWeightedFiveTestMatrixLimit
        (uniformSineFeatureLimitPointCompactSection x)).det) :=
    continuous_det_diagonalGaussianChordReferenceWeightedFiveTestMatrixLimit.comp hsection
  obtain ⟨d, hd, hfloor⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set (Set.Icc (-1 : ℝ) 1))).exists_forall_le'
      hf.continuousOn (fun x _ ↦
        det_diagonalGaussianChordReferenceWeightedFiveTestMatrixLimit_point_pos x)
  exact ⟨d, hd, fun x ↦ hfloor x (Set.mem_univ x)⟩

/-- The limiting compactified-chord five-test determinants have one positive floor over the
entire compact endpoint chart, including its diagonal. -/
theorem exists_pos_uniform_compactifiedWeightedFiveTestMatrixLimit_det_lower :
    ∃ d : ℝ, 0 < d ∧
      ∀ xy : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1,
        d ≤ (diagonalGaussianChordReferenceWeightedFiveTestMatrixLimit
          (uniformSineFeatureLimitCompactifiedChordCompactSection xy.1 xy.2)).det := by
  have hpair : Continuous (fun xy : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1 ↦
      ((xy.1 : ℝ), (xy.2 : ℝ))) :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)
  have hsection : Continuous (fun xy : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1 ↦
      uniformSineFeatureLimitCompactifiedChordCompactSection xy.1 xy.2) :=
    continuous_uniformSineFeatureLimitCompactifiedChordCompactSection.comp hpair
  have hf : Continuous (fun xy : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1 ↦
      (diagonalGaussianChordReferenceWeightedFiveTestMatrixLimit
        (uniformSineFeatureLimitCompactifiedChordCompactSection xy.1 xy.2)).det) :=
    continuous_det_diagonalGaussianChordReferenceWeightedFiveTestMatrixLimit.comp hsection
  obtain ⟨d, hd, hfloor⟩ :=
    (isCompact_univ : IsCompact
      (Set.univ : Set (Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1))).exists_forall_le'
      hf.continuousOn (fun xy _ ↦
        det_diagonalGaussianChordReferenceWeightedFiveTestMatrixLimit_compactified_pos
          xy.1.property xy.2.property)
  exact ⟨d, hd, fun xy ↦ hfloor xy (Set.mem_univ xy)⟩

end

end MMNNTrain
