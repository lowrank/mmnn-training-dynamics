import MMNNTrain.InitializationUniformSineFeatureFiniteTripleKernelFiveMatrix
import MMNNTrain.InitializationFrozenHiddenTaylorFiberGaussianChordWeightedFiveMean

/-!
# Deterministic finite triple-kernel identification

This module isolates the four-source-variable value of the conditional fibre
mean for section-weighted finite cosine-kernel images.  If the conditional
middle sine kernel is the finite Gaussian-chord reference kernel, the matrix
is literally the deterministic finite `K M_v K M_v K` matrix.  The initialized
amplitude normalization contributes one additional factor `1/3`.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

private abbrev adaptedSourceFourMeasure : Measure ((ℝ × ℝ) × (ℝ × ℝ)) :=
  (normalizedIntervalMeasure.prod normalizedIntervalMeasure).prod
    (normalizedIntervalMeasure.prod normalizedIntervalMeasure)

/-- Four-variable conditional fibre mean for the section-weighted images of
the finite cosine reference kernel.  The first kernel is the conditional sine
kernel; the other two are the deterministic finite cosine kernels. -/
def frozenHiddenTaylorCosineKernelAdaptedConditionalTripleFibreMeanMatrix
    (t : ℕ) (middleKernel : ℝ → ℝ → ℝ)
    (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j ↦ ∫ q : (ℝ × ℝ) × (ℝ × ℝ),
    middleKernel q.1.1 q.1.2 *
      (initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t q.1.1 q.2.1 *
        initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t q.1.2 q.2.2) *
      uniformSineFeatureCompactDensityExtension v q.1.1 *
      uniformSineFeatureCompactDensityExtension v q.1.2 *
      trigonometricFiveTest i q.2.1 * trigonometricFiveTest j q.2.2
    ∂adaptedSourceFourMeasure

/-- Replacing the conditional middle kernel by the same finite reference
kernel used in the two adapted cosine images gives exactly the deterministic
finite triple-kernel matrix. -/
theorem frozenHiddenTaylorCosineKernelAdaptedConditionalTripleFibreMeanMatrix_eq_finite
    (t : ℕ) (middleKernel : ℝ → ℝ → ℝ)
    (v : C(Set.Icc (-1 : ℝ) 1, ℝ))
    (hkernel : ∀ x y,
      middleKernel x y =
        initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t x y) :
    frozenHiddenTaylorCosineKernelAdaptedConditionalTripleFibreMeanMatrix
        t middleKernel v =
      initializationGaussianChordReferenceTripleKernelFiveTestMatrix t v := by
  ext i j
  unfold frozenHiddenTaylorCosineKernelAdaptedConditionalTripleFibreMeanMatrix
    initializationGaussianChordReferenceTripleKernelFiveTestMatrix
  change (∫ q : (ℝ × ℝ) × (ℝ × ℝ),
      middleKernel q.1.1 q.1.2 *
        (initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t q.1.1 q.2.1 *
          initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t q.1.2 q.2.2) *
        uniformSineFeatureCompactDensityExtension v q.1.1 *
        uniformSineFeatureCompactDensityExtension v q.1.2 *
        trigonometricFiveTest i q.2.1 * trigonometricFiveTest j q.2.2
      ∂adaptedSourceFourMeasure) =
    ∫ q : (ℝ × ℝ) × (ℝ × ℝ),
      (initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t q.1.1 q.1.2 *
        (initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t q.1.1 q.2.1 *
          initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t q.1.2 q.2.2)) *
        uniformSineFeatureCompactDensityExtension v q.1.1 *
        uniformSineFeatureCompactDensityExtension v q.1.2 *
        trigonometricFiveTest i q.2.1 * trigonometricFiveTest j q.2.2
      ∂adaptedSourceFourMeasure
  apply integral_congr_ae
  filter_upwards with q
  rw [hkernel]

/-- The actual adapted residual-analysis covariance has the additional
initialized-amplitude factor `1/3`. -/
def frozenHiddenTaylorCosineKernelAdaptedScaledConditionalTripleFibreMeanMatrix
    (t : ℕ) (middleKernel : ℝ → ℝ → ℝ)
    (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) : Matrix (Fin 5) (Fin 5) ℝ :=
  (1 / 3 : ℝ) •
    frozenHiddenTaylorCosineKernelAdaptedConditionalTripleFibreMeanMatrix t middleKernel v

/-- Exact normalization of the conditional adapted fibre mean against the
finite deterministic triple matrix. -/
theorem
    frozenHiddenTaylorCosineKernelAdaptedScaledConditionalTripleFibreMeanMatrix_eq_finite
    (t : ℕ) (middleKernel : ℝ → ℝ → ℝ)
    (v : C(Set.Icc (-1 : ℝ) 1, ℝ))
    (hkernel : ∀ x y,
      middleKernel x y =
        initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t x y) :
    frozenHiddenTaylorCosineKernelAdaptedScaledConditionalTripleFibreMeanMatrix
        t middleKernel v =
      (1 / 3 : ℝ) •
        initializationGaussianChordReferenceTripleKernelFiveTestMatrix t v := by
  unfold frozenHiddenTaylorCosineKernelAdaptedScaledConditionalTripleFibreMeanMatrix
  rw [frozenHiddenTaylorCosineKernelAdaptedConditionalTripleFibreMeanMatrix_eq_finite
    t middleKernel v hkernel]

/-- Consequently the determinant normalization is `(1/3)^5`, not merely
`1/3`. -/
theorem
    det_frozenHiddenTaylorCosineKernelAdaptedScaledConditionalTripleFibreMeanMatrix_eq
    (t : ℕ) (middleKernel : ℝ → ℝ → ℝ)
    (v : C(Set.Icc (-1 : ℝ) 1, ℝ))
    (hkernel : ∀ x y,
      middleKernel x y =
        initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t x y) :
    (frozenHiddenTaylorCosineKernelAdaptedScaledConditionalTripleFibreMeanMatrix
      t middleKernel v).det =
        (1 / 3 : ℝ) ^ 5 *
          (initializationGaussianChordReferenceTripleKernelFiveTestMatrix t v).det := by
  rw [frozenHiddenTaylorCosineKernelAdaptedScaledConditionalTripleFibreMeanMatrix_eq_finite
    t middleKernel v hkernel, Matrix.det_smul]
  norm_num

end

end MMNNTrain
