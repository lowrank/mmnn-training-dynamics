import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorFiberGaussianChordKernel
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorFiberCovarianceHoeffding
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorFiberSineCovarianceHoeffding

/-!
Pointwise representatives of the frozen-Taylor row features in their explicit
affine Gaussian-phase form.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The row-local frozen sine `L2` representative is almost everywhere the
explicit affine phase sine feature on its common environment fibre. -/
theorem outerFeatureMatrixFiberFrozenHiddenTaylorSineFeatureL2_coeFn_ae_eq_phase
    {n r M : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (k : Fin n) (p : ℝ × (Fin r → ℝ)) :
    outerFeatureMatrixFiberFrozenHiddenTaylorSineFeatureL2 M e k p =ᵐ[
      normalizedIntervalMeasure]
      fun x ↦ Real.sin
        (outerFeatureMatrixFiberFrozenHiddenTaylorPhase M e k p ((x + 1) / 2)) := by
  unfold outerFeatureMatrixFiberFrozenHiddenTaylorSineFeatureL2
  filter_upwards [frozenHiddenTaylorConditionalSineFeatureL2_coeFn_ae n r M
    (nonAmplitudeEnvironmentTuple n r
      (outerFeatureMatrixReassembly n r e (outerFeatureMatrixConstantRows p))) k] with x hx
  rw [hx]
  unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature
  rw [outerWeightMatrixEnvironmentFrozenHiddenTaylorPhase_outerFeatureMatrixReassembly_eq]

/-- The row-local frozen cosine `L2` representative is almost everywhere the
explicit affine phase cosine feature on its common environment fibre. -/
theorem outerFeatureMatrixFiberFrozenHiddenTaylorCosineFeatureL2_coeFn_ae_eq_phase
    {n r M : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (k : Fin n) (p : ℝ × (Fin r → ℝ)) :
    outerFeatureMatrixFiberFrozenHiddenTaylorCosineFeatureL2 M e k p =ᵐ[
      normalizedIntervalMeasure]
      fun x ↦ Real.cos
        (outerFeatureMatrixFiberFrozenHiddenTaylorPhase M e k p ((x + 1) / 2)) := by
  unfold outerFeatureMatrixFiberFrozenHiddenTaylorCosineFeatureL2
  filter_upwards [outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2_coeFn_ae n r M
    (outerWeightMatrixEnvironmentTuple n r
      (nonAmplitudeEnvironmentLift n r
        (nonAmplitudeEnvironmentTuple n r
          (outerFeatureMatrixReassembly n r e (outerFeatureMatrixConstantRows p)))))
    (initializationOuterWeightMatrix n r
      (nonAmplitudeEnvironmentLift n r
        (nonAmplitudeEnvironmentTuple n r
          (outerFeatureMatrixReassembly n r e (outerFeatureMatrixConstantRows p))))) k] with
      x hx
  rw [hx]
  unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature
  rw [outerWeightMatrixEnvironmentFrozenHiddenTaylorPhase_outerFeatureMatrixReassembly_eq]

/-- Averaging the literal row-local frozen sine features gives the explicit
frozen-Taylor Gaussian chord kernel pointwise in the two source variables. -/
theorem integral_outerFeatureRowPair_frozenHiddenTaylorSineFeature_covariance_eq_gaussianChord
    {n r : ℕ}
    (M : ℕ)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (k : Fin n) (x y : ℝ) :
    (∫ p,
      outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M
        (outerWeightMatrixEnvironmentTuple n r
          (nonAmplitudeEnvironmentLift n r
            (nonAmplitudeEnvironmentTuple n r
              (outerFeatureMatrixReassembly n r e (outerFeatureMatrixConstantRows p)))))
        (initializationOuterWeightMatrix n r
          (nonAmplitudeEnvironmentLift n r
            (nonAmplitudeEnvironmentTuple n r
              (outerFeatureMatrixReassembly n r e (outerFeatureMatrixConstantRows p))))) k x *
      outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M
        (outerWeightMatrixEnvironmentTuple n r
          (nonAmplitudeEnvironmentLift n r
            (nonAmplitudeEnvironmentTuple n r
              (outerFeatureMatrixReassembly n r e (outerFeatureMatrixConstantRows p)))))
        (initializationOuterWeightMatrix n r
          (nonAmplitudeEnvironmentLift n r
            (nonAmplitudeEnvironmentTuple n r
              (outerFeatureMatrixReassembly n r e (outerFeatureMatrixConstantRows p))))) k y
      ∂((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k))) =
      outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e x y := by
  simp_rw [outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature,
    outerWeightMatrixEnvironmentFrozenHiddenTaylorPhase_outerFeatureMatrixReassembly_eq]
  exact integral_outerFeatureRowPair_frozenHiddenTaylorSine_covariance_eq_gaussianChord M e k x y

/-- Averaging the literal row-local frozen cosine features gives the same
explicit frozen-Taylor Gaussian chord kernel pointwise in source variables. -/
theorem integral_outerFeatureRowPair_frozenHiddenTaylorCosineFeature_covariance_eq_gaussianChord
    {n r : ℕ}
    (M : ℕ)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (k : Fin n) (x y : ℝ) :
    (∫ p,
      outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M
        (outerWeightMatrixEnvironmentTuple n r
          (nonAmplitudeEnvironmentLift n r
            (nonAmplitudeEnvironmentTuple n r
              (outerFeatureMatrixReassembly n r e (outerFeatureMatrixConstantRows p)))))
        (initializationOuterWeightMatrix n r
          (nonAmplitudeEnvironmentLift n r
            (nonAmplitudeEnvironmentTuple n r
              (outerFeatureMatrixReassembly n r e (outerFeatureMatrixConstantRows p))))) k x *
      outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M
        (outerWeightMatrixEnvironmentTuple n r
          (nonAmplitudeEnvironmentLift n r
            (nonAmplitudeEnvironmentTuple n r
              (outerFeatureMatrixReassembly n r e (outerFeatureMatrixConstantRows p)))))
        (initializationOuterWeightMatrix n r
          (nonAmplitudeEnvironmentLift n r
            (nonAmplitudeEnvironmentTuple n r
              (outerFeatureMatrixReassembly n r e (outerFeatureMatrixConstantRows p))))) k y
      ∂((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k))) =
      outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e x y := by
  simp_rw [outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature,
    outerWeightMatrixEnvironmentFrozenHiddenTaylorPhase_outerFeatureMatrixReassembly_eq]
  exact integral_outerFeatureRowPair_frozenHiddenTaylorCosine_covariance_eq_gaussianChord M e k x y

end

end MMNNTrain
