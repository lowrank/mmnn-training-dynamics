import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureLimitFiveMatrixUniformMargin
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureLimitSectionNorm
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureWeightedFiniteFiveMatrix

/-!
Uniform positive determinant margins for the finite-width weighted
Gaussian-chord references.

The limiting point and compactified-chord charts already have positive
determinant floors.  Their sections lie in the unit ball, and the finite
weighted matrices converge uniformly on that whole ball through the single
kernel `L¹` error.  Thus both compact charts inherit fixed positive floors at
all sufficiently large diagonal widths.
-/

namespace MMNNTrain

open Filter Set

noncomputable section

/-- The finite-width weighted references have one eventual positive
determinant floor uniformly over the full point chart. -/
theorem exists_pos_eventually_uniform_pointWeightedFiveTestMatrix_det_lower :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ t : ℕ in atTop, ∀ x : Set.Icc (-1 : ℝ) 1,
      d ≤ (initializationGaussianChordReferenceWeightedFiveTestMatrix t t
        (uniformSineFeatureLimitPointCompactSection x)).det := by
  obtain ⟨d, hd, hlimit⟩ :=
    exists_pos_uniform_pointWeightedFiveTestMatrixLimit_det_lower
  refine ⟨d / 2, half_pos hd, ?_⟩
  filter_upwards [
    eventually_forall_unitSection_weightedFiveTestMatrix_det_lower_of_limit hd]
    with t ht
  intro x
  exact ht (uniformSineFeatureLimitPointCompactSection x)
    (norm_uniformSineFeatureLimitPointCompactSection_le_one x) (hlimit x)

/-- The finite-width weighted references have one eventual positive
determinant floor uniformly over the full compactified endpoint chart,
including its diagonal. -/
theorem exists_pos_eventually_uniform_compactifiedWeightedFiveTestMatrix_det_lower :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ t : ℕ in atTop,
      ∀ xy : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1,
        d ≤ (initializationGaussianChordReferenceWeightedFiveTestMatrix t t
          (uniformSineFeatureLimitCompactifiedChordCompactSection xy.1 xy.2)).det := by
  obtain ⟨d, hd, hlimit⟩ :=
    exists_pos_uniform_compactifiedWeightedFiveTestMatrixLimit_det_lower
  refine ⟨d / 2, half_pos hd, ?_⟩
  filter_upwards [
    eventually_forall_unitSection_weightedFiveTestMatrix_det_lower_of_limit hd]
    with t ht
  intro xy
  exact ht (uniformSineFeatureLimitCompactifiedChordCompactSection xy.1 xy.2)
    (norm_uniformSineFeatureLimitCompactifiedChordCompactSection_le_one xy.1 xy.2)
    (hlimit xy)

end

end MMNNTrain
