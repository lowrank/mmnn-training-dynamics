import MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordReferenceFiveTestMatrix
import MMNNTrain.InitializationNearIdentityFiveWidthWitness

/-!
Strict positivity of the width-normalized Gaussian-chord five-test determinant.
-/

namespace MMNNTrain

noncomputable section

/-- The normalized Gaussian-chord five-test determinant is strictly positive
at every width at least five and every positive hidden rank. -/
theorem gaussianChordFiveTest_det_pos_nearIdentityFiveWidth (m s : ℕ) :
    0 <
      (initializationOuterFeatureMatrixFiberGaussianChordReferenceFiveTestMatrix
        (5 + m) (1 + s)).det := by
  have hreference :=
    det_initializationOuterFeatureMatrixFiberFivePopulationReference_pos_nearIdentityFiveWidth m s
  have hn : 5 + m ≠ 0 := by omega
  rw [populationReference_det_eq_width_pow_mul_gaussianChord hn] at hreference
  exact pos_of_mul_pos_right hreference (pow_nonneg (Nat.cast_nonneg (5 + m)) _)

end

end MMNNTrain
