import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureLimitPointChordAeNonzero
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureLimitCompactSectionContinuity
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureTripleKernelFiveMatrixUniformMargin
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureGeneralFiniteTripleKernelFiveMatrix
import MMNNTrain.Dynamics.Schedules.LogarithmicHiddenRank

/-!
# Uniform reference determinant margin for the point chart

The limiting triple-kernel matrix is positive definite for every source section
that is nonzero almost everywhere. The point sections form a compact family, so
their limiting determinants have one positive floor. Uniform finite-width
convergence then transfers that floor to the manuscript's logarithmic-rank
schedule.
-/

namespace MMNNTrain

open Filter Set

noncomputable section

set_option maxRecDepth 4096

/-- The limiting triple-kernel five-test determinants have a common positive
floor over all point sections on the source interval. -/
theorem exists_pos_uniform_pointTripleKernelFiveTestMatrixLimit_det_lower :
    ∃ d : ℝ, 0 < d ∧ ∀ x : Set.Icc (-1 : ℝ) 1,
      d ≤ (diagonalGaussianChordReferenceTripleKernelFiveTestMatrixLimit
        (uniformSineFeatureLimitPointCompactSection x)).det := by
  have hsection : Continuous
      (fun x : Set.Icc (-1 : ℝ) 1 ↦
        uniformSineFeatureLimitPointCompactSection (x : ℝ)) :=
    continuous_uniformSineFeatureLimitPointCompactSection.comp continuous_subtype_val
  have hf : Continuous
      (fun x : Set.Icc (-1 : ℝ) 1 ↦
        (diagonalGaussianChordReferenceTripleKernelFiveTestMatrixLimit
          (uniformSineFeatureLimitPointCompactSection x)).det) :=
    (continuous_det_diagonalGaussianChordReferenceTripleKernelFiveTestMatrixLimit.comp
      hsection)
  obtain ⟨d, hd, hfloor⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set (Set.Icc (-1 : ℝ) 1))).exists_forall_le'
      hf.continuousOn (fun x _ ↦
        det_diagonalGaussianChordReferenceTripleKernelFiveTestMatrixLimit_pos _
          (ae_ne_zero_uniformSineFeatureLimitPointCompactSection x))
  exact ⟨d, hd, fun x ↦ hfloor x (Set.mem_univ x)⟩

/-- At logarithmic hidden rank, the finite triple-kernel reference has one
eventual positive determinant floor uniformly over all point-chart locations. -/
theorem exists_pos_eventually_uniform_pointLogRankGeneralTripleKernelFiveTestMatrix_det_lower
    {R : ℝ} (hR : 0 < R) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ n : ℕ in atTop,
      ∀ x : Set.Icc (-1 : ℝ) 1,
        d ≤ (initializationGaussianChordReferenceTripleKernelFiveTestMatrixGeneral
          n (logarithmicHiddenRank R n)
          (uniformSineFeatureLimitPointCompactSection x)).det := by
  obtain ⟨D, hD, hlimit⟩ :=
    exists_pos_uniform_pointTripleKernelFiveTestMatrixLimit_det_lower
  have hfinite :=
    eventually_forall_unitSection_generalTripleKernelFiveTestMatrix_det_lower_of_cofinal
      id (logarithmicHiddenRank R) tendsto_id
      (tendsto_logarithmicHiddenRank_atTop hR) hD
  refine ⟨D / 2, half_pos hD, ?_⟩
  filter_upwards [hfinite] with n hn
  intro x
  exact hn (uniformSineFeatureLimitPointCompactSection x)
    (norm_uniformSineFeatureLimitPointCompactSection_le_one x) (hlimit x)

#print axioms exists_pos_uniform_pointTripleKernelFiveTestMatrixLimit_det_lower
#print axioms exists_pos_eventually_uniform_pointLogRankGeneralTripleKernelFiveTestMatrix_det_lower

end

end MMNNTrain
