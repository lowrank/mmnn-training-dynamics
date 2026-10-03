import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorCosinePopulationImage
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorFiberGaussianChordFiveMean

/-!
# The one-row population cosine image as a Gaussian-chord covariance operator

The Bochner population image of one frozen cosine row is a contraction on the
source `L²` space.  Its matrix coefficients on the five fixed trigonometric
tests are exactly the double integrals against the frozen Gaussian-chord
kernel.  The row index remains explicit, so no extra exchangeability or
all-row averaging hypothesis is introduced.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The one-row frozen Gaussian-chord covariance operator, realized as the
Bochner population cosine image. -/
def outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordCovarianceOperator
    {n r : ℕ} (M : ℕ)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (k : Fin n) :
    Lp ℝ 2 normalizedIntervalMeasure →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
  LinearMap.mkContinuous
    { toFun := outerFeatureMatrixFiberFrozenHiddenTaylorCosinePopulationImage M e k
      map_add' := by
        intro f g
        unfold outerFeatureMatrixFiberFrozenHiddenTaylorCosinePopulationImage
        rw [show
          outerFeatureMatrixFiberFrozenHiddenTaylorCosinePopulationImageIntegrand M e k (f + g) =
            fun p ↦
              outerFeatureMatrixFiberFrozenHiddenTaylorCosinePopulationImageIntegrand M e k f p +
                outerFeatureMatrixFiberFrozenHiddenTaylorCosinePopulationImageIntegrand M e k g p
          by
            funext p
            unfold outerFeatureMatrixFiberFrozenHiddenTaylorCosinePopulationImageIntegrand
            rw [inner_add_right, add_smul],
          integral_add
          (integrable_outerFeatureMatrixFiberFrozenHiddenTaylorCosinePopulationImageIntegrand
            (M := M) e k f)
          (integrable_outerFeatureMatrixFiberFrozenHiddenTaylorCosinePopulationImageIntegrand
            (M := M) e k g)]
      map_smul' := by
        intro c f
        unfold outerFeatureMatrixFiberFrozenHiddenTaylorCosinePopulationImage
          outerFeatureMatrixFiberFrozenHiddenTaylorCosinePopulationImageIntegrand
        rw [← integral_smul]
        apply integral_congr_ae
        filter_upwards with p
        rw [inner_smul_right, smul_smul]
        simp only [RingHom.id_apply] }
    1 (by
      intro f
      change ‖outerFeatureMatrixFiberFrozenHiddenTaylorCosinePopulationImage M e k f‖ ≤
        1 * ‖f‖
      simpa only [one_mul] using
        norm_outerFeatureMatrixFiberFrozenHiddenTaylorCosinePopulationImage_le
          (M := M) e k f)

/-- Applying the frozen Gaussian-chord covariance operator is exactly the
one-row population cosine image. -/
@[simp] theorem
    outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordCovarianceOperator_apply
    {n r : ℕ} (M : ℕ)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (k : Fin n) (f : Lp ℝ 2 normalizedIntervalMeasure) :
    outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordCovarianceOperator M e k f =
      outerFeatureMatrixFiberFrozenHiddenTaylorCosinePopulationImage M e k f :=
  rfl

/-- The covariance operator has the exact one-row population bilinear form. -/
theorem inner_outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordCovarianceOperator
    {n r : ℕ} (M : ℕ)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (k : Fin n) (f g : Lp ℝ 2 normalizedIntervalMeasure) :
    inner ℝ
        (outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordCovarianceOperator M e k f) g =
      ∫ p,
        inner ℝ (outerFeatureMatrixFiberFrozenHiddenTaylorCosineFeatureL2 M e k p) f *
          inner ℝ (outerFeatureMatrixFiberFrozenHiddenTaylorCosineFeatureL2 M e k p) g
        ∂outerFeatureMatrixFrozenHiddenTaylorCosineRowMeasure n r k := by
  rw [outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordCovarianceOperator_apply]
  exact inner_outerFeatureMatrixFiberFrozenHiddenTaylorCosinePopulationImage e k f g

/-- On the five manuscript test directions, the one-row population cosine
image is exactly the integral action of the frozen Gaussian-chord kernel. -/
theorem inner_outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordCovarianceOperator_fiveTest
    {n r : ℕ} (M : ℕ)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (k : Fin n) (i j : Fin 5) :
    inner ℝ
        (outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordCovarianceOperator M e k
          (trigonometricFiveTestL2 i))
        (trigonometricFiveTestL2 j) =
      ∫ x, ∫ y, outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e x y *
        trigonometricFiveTest i x * trigonometricFiveTest j y
        ∂normalizedIntervalMeasure ∂normalizedIntervalMeasure := by
  rw [inner_outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordCovarianceOperator]
  simpa only [outerFeatureMatrixFrozenHiddenTaylorCosineRowMeasure, real_inner_comm] using
    integral_outerFeatureRowPair_inner_frozenHiddenTaylorCosineFeature_mul_eq_kernel
      M e k i j

end

end MMNNTrain
