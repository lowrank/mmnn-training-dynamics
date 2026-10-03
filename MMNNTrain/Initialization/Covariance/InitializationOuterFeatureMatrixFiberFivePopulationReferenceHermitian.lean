import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberFiveMeanPSD
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberFivePopulationReference

/-!
Hermitian structure of the unconditional complete-row population reference.

This is a structural consequence of the pointwise positive-semidefinite fiber
means.  It does not provide strict positivity or a covariance convergence rate.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The canonical unconditional complete-row population reference is
Hermitian. -/
theorem initializationOuterFeatureMatrixFiberFivePopulationReference_isHermitian
    {n r : ℕ} (hn : n ≠ 0) :
    (initializationOuterFeatureMatrixFiberFivePopulationReference n r).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [star_trivial]
  unfold initializationOuterFeatureMatrixFiberFivePopulationReference
  apply integral_congr_ae
  filter_upwards with z
  exact (posSemidef_initializationOuterFeatureMatrixFiberFiveMeanMatrix hn z).isHermitian.apply i j

end

end MMNNTrain
