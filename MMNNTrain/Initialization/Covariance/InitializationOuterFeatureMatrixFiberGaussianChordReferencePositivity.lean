import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberGaussianChordReferenceRaw

/-!
Strict positivity of the averaged Gaussian hidden-chord reference kernel.

The fixed-block covariance lower profile is pointwise strictly positive, so
the deterministic scalar kernel cannot vanish.  This does not establish a
positive-definite margin for the five-test population matrix.
-/

namespace MMNNTrain

noncomputable section

/-- Every deterministic Gaussian hidden-chord reference-kernel value is
strictly positive. -/
theorem initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_pos
    {n r : ℕ} (k : Fin n) (x y : ℝ) :
    0 < initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y := by
  have hfactor (i : Fin r) :
      0 < (Real.sqrt (1 + (outerWeightVariance r : ℝ) *
        (Real.toNNReal ((trainableVariance n : ℝ) * (n : ℝ) * (x - y) ^ 2) : ℝ)))⁻¹ := by
    apply inv_pos.mpr
    apply Real.sqrt_pos.2
    positivity
  have hprofile :
      0 < (∏ _ : Fin r, (Real.sqrt (1 + (outerWeightVariance r : ℝ) *
        (Real.toNNReal ((trainableVariance n : ℝ) * (n : ℝ) * (x - y) ^ 2) : ℝ)))⁻¹) / 2 := by
    exact div_pos (Finset.prod_pos fun i _ ↦ hfactor i) (by norm_num)
  exact hprofile.trans_le (fixedBlock_quadraticProfile_le_gaussianChordReferenceKernel k x y)

end

end MMNNTrain
