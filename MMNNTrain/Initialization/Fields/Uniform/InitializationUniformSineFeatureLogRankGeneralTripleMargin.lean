import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureGeneralFiniteTripleKernelFiveMatrix
import MMNNTrain.Dynamics.Schedules.LogarithmicHiddenRank

/-!
# General triple-kernel margin at logarithmic hidden rank

The independent-width cofinal determinant theorem applies directly to the
manuscript schedule with width `n` and hidden rank
`logarithmicHiddenRank R n`.  Positivity of `R` is exactly the hypothesis
needed for the rank schedule to tend to infinity.
-/

namespace MMNNTrain

open Filter Set Topology

noncomputable section

/-- At manuscript logarithmic hidden rank, the general finite triple-kernel
reference has one eventually uniform positive determinant floor over the
entire compactified endpoint square. -/
theorem
    exists_pos_eventually_uniform_compactifiedLogRankGeneralTripleKernelFiveTestMatrix_det_lower
    {R : ℝ} (hR : 0 < R) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ n : ℕ in atTop,
      ∀ xy : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1,
        d ≤ (initializationGaussianChordReferenceTripleKernelFiveTestMatrixGeneral
          n (logarithmicHiddenRank R n)
          (uniformSineFeatureLimitCompactifiedChordCompactSection xy.1 xy.2)).det := by
  simpa only [id_eq] using
    (exists_pos_eventually_uniform_compactifiedGeneralTripleKernelFiveTestMatrix_det_lower_of_cofinal
      id (logarithmicHiddenRank R) tendsto_id
      (tendsto_logarithmicHiddenRank_atTop hR))

end

end MMNNTrain
