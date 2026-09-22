import MMNNTrain.InitializationUniformSineFeatureTripleKernelFiveMatrix
import MMNNTrain.InitializationUniformSineFeatureWeightedFiniteFiveMatrix

/-! Deterministic finite reference objects for `K M_v K M_v K`. -/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

private abbrev sourceFourMeasure : Measure ((ℝ × ℝ) × (ℝ × ℝ)) :=
  (normalizedIntervalMeasure.prod normalizedIntervalMeasure).prod
    (normalizedIntervalMeasure.prod normalizedIntervalMeasure)

private def finiteTripleKernelProduct (t : ℕ) (q : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t q.1.1 q.1.2 *
    (initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t q.1.1 q.2.1 *
      initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t q.1.2 q.2.2)

private def limitTripleKernelProduct (q : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  diagonalGaussianChordReferenceLimitKernel q.1.1 q.1.2 *
    (diagonalGaussianChordReferenceLimitKernel q.1.1 q.2.1 *
      diagonalGaussianChordReferenceLimitKernel q.1.2 q.2.2)

/-- The deterministic finite-width matrix with the Gaussian-chord reference
kernel in all three slots. -/
def initializationGaussianChordReferenceTripleKernelFiveTestMatrix
    (t : ℕ) (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j ↦ ∫ q : (ℝ × ℝ) × (ℝ × ℝ),
    finiteTripleKernelProduct t q *
      uniformSineFeatureCompactDensityExtension v q.1.1 *
      uniformSineFeatureCompactDensityExtension v q.1.2 *
      trigonometricFiveTest i q.2.1 * trigonometricFiveTest j q.2.2
    ∂sourceFourMeasure

/-- The four-variable expansion of the limiting triple-kernel matrix. -/
def diagonalGaussianChordReferenceTripleKernelFiveTestMatrixExpandedLimit
    (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j ↦ ∫ q : (ℝ × ℝ) × (ℝ × ℝ),
    limitTripleKernelProduct q *
      uniformSineFeatureCompactDensityExtension v q.1.1 *
      uniformSineFeatureCompactDensityExtension v q.1.2 *
      trigonometricFiveTest i q.2.1 * trigonometricFiveTest j q.2.2
    ∂sourceFourMeasure

/-- The natural `L¹` transfer error of the finite three-kernel product. -/
def diagonalGaussianChordReferenceTripleKernelL1Error (t : ℕ) : ℝ :=
  ∫ q : (ℝ × ℝ) × (ℝ × ℝ),
    |finiteTripleKernelProduct t q - limitTripleKernelProduct q| ∂sourceFourMeasure

end

end MMNNTrain
