import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorFeatureCovarianceTangential
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureRowAffineGaussianCovariance
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberGaussianChordKernel

/-!
The exact one-row Gaussian chord kernel for the literal frozen-Taylor phase.

The common environment fixes the hidden Taylor vector.  One complete outer
phase/weight pair then has the universal affine Gaussian covariance proved in
`InitializationOuterFeatureRowAffineGaussianCovariance`.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The hidden Taylor polynomial determined by a common outer-feature
environment.  The zero outer row is only a canonical representative: the
polynomial uses no outer phase or outer-weight coordinate. -/
def outerFeatureMatrixFiberFrozenHiddenTaylorPolynomial {n r : ℕ}
    (M : ℕ)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (i : Fin r) (t : ℝ) : ℝ :=
  outerWeightMatrixEnvironmentHiddenTaylorPolynomial n r M
    (outerWeightMatrixEnvironmentTuple n r
      (nonAmplitudeEnvironmentLift n r
        (nonAmplitudeEnvironmentTuple n r
          (outerFeatureMatrixReassembly n r e
          (outerFeatureMatrixConstantRows (0, fun _ ↦ 0)))))) i t

/-- At an initialized sample, the canonical common-environment Taylor
polynomial is the ordinary degree-`M` Taylor candidate of the literal hidden
coordinate.  The canonical zero outer row is harmless because this polynomial
uses only the fixed and hidden coordinates. -/
theorem outerFeatureMatrixFiberFrozenHiddenTaylorPolynomial_apply_eq_candidate
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) (M : ℕ)
    (i : Fin r) (t : ℝ) :
    outerFeatureMatrixFiberFrozenHiddenTaylorPolynomial M
      (outerFeatureMatrixEnvironmentTuple n r z) i t =
      sourcePolynomialTest
        (sourceTaylorPolynomial
          (hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i) M)
        (2 * t - 1) := by
  have hpoly : outerWeightMatrixEnvironmentHiddenTaylorPolynomial n r M
      (outerWeightMatrixEnvironmentTuple n r
        (nonAmplitudeEnvironmentLift n r
          (nonAmplitudeEnvironmentTuple n r
            (outerFeatureMatrixReassembly n r
              (outerFeatureMatrixEnvironmentTuple n r z)
              (outerFeatureMatrixConstantRows (0, fun _ ↦ 0)))))) i t =
      outerWeightMatrixEnvironmentHiddenTaylorPolynomial n r M
        (outerWeightMatrixEnvironmentTuple n r z) i t := by
    simp [outerWeightMatrixEnvironmentHiddenTaylorPolynomial,
      outerWeightMatrixEnvironmentHiddenTaylorMatrix,
      outerWeightMatrixEnvironmentHiddenBias,
      outerWeightMatrixEnvironmentHiddenWeightRow,
      uniformFixedBlockFromOuterWeightMatrixEnvironment,
      uniformFixedBlockHiddenTaylorLinearFunctional,
      fixedParametersOfUniformFixedBlock,
      sourceRescaledInnerTaylorLinearCoefficient,
      outerWeightMatrixEnvironmentTuple, nonAmplitudeEnvironmentLift,
      nonAmplitudeEnvironmentTuple, outerFeatureMatrixReassembly,
      outerFeatureMatrixEnvironmentTuple, outerFeatureMatrixConstantRows,
      initializationOutputAmplitudeCoordinates, initializationOuterFeatureCoordinates,
      initializationOuterBiasCoordinates, initializationOuterWeightCoordinates]
  unfold outerFeatureMatrixFiberFrozenHiddenTaylorPolynomial
  rw [hpoly]
  exact outerWeightMatrixEnvironmentHiddenTaylorPolynomial_apply_eq_candidate z M i t

/-- The affine frozen-Taylor phase of one complete outer row over a fixed
common environment. -/
def outerFeatureMatrixFiberFrozenHiddenTaylorPhase {n r : ℕ}
    (M : ℕ)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (_k : Fin n) (p : ℝ × (Fin r → ℝ)) (t : ℝ) : ℝ :=
  p.1 + ∑ i, p.2 i * outerFeatureMatrixFiberFrozenHiddenTaylorPolynomial M e i t

/-- Reassembly identifies the literal frozen Taylor phase with its affine
common-environment row representation. -/
theorem outerWeightMatrixEnvironmentFrozenHiddenTaylorPhase_outerFeatureMatrixReassembly_eq
    {n r M : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (k : Fin n) (p : ℝ × (Fin r → ℝ)) (t : ℝ) :
    outerWeightMatrixEnvironmentFrozenHiddenTaylorPhase n r M
      (outerWeightMatrixEnvironmentTuple n r
        (nonAmplitudeEnvironmentLift n r
          (nonAmplitudeEnvironmentTuple n r
            (outerFeatureMatrixReassembly n r e (outerFeatureMatrixConstantRows p)))))
      (initializationOuterWeightMatrix n r
        (nonAmplitudeEnvironmentLift n r
          (nonAmplitudeEnvironmentTuple n r
            (outerFeatureMatrixReassembly n r e (outerFeatureMatrixConstantRows p))))) k t =
      outerFeatureMatrixFiberFrozenHiddenTaylorPhase M e k p t := by
  simp [outerFeatureMatrixFiberFrozenHiddenTaylorPhase,
    outerFeatureMatrixFiberFrozenHiddenTaylorPolynomial,
    outerWeightMatrixEnvironmentFrozenHiddenTaylorPhase,
    outerWeightMatrixEnvironmentHiddenTaylorPolynomial,
    outerWeightMatrixEnvironmentHiddenTaylorMatrix,
    outerWeightMatrixEnvironmentHiddenBias,
    outerWeightMatrixEnvironmentHiddenWeightRow,
    uniformFixedBlockFromOuterWeightMatrixEnvironment,
    uniformFixedBlockHiddenTaylorLinearFunctional,
    fixedParametersOfUniformFixedBlock, sourceRescaledInnerTaylorLinearCoefficient,
    initializationOuterWeightMatrix, outerWeightMatrixEnvironmentTuple,
    nonAmplitudeEnvironmentLift, nonAmplitudeEnvironmentTuple,
    outerFeatureMatrixReassembly, outerFeatureMatrixConstantRows,
    outerFeatureMatrixEnvironmentTuple_outerFeatureMatrixReassembly,
    nonAmplitudeEnvironmentTuple_nonAmplitudeEnvironmentLift,
    initializationOutputAmplitudeCoordinates, initializationOuterFeatureCoordinates,
    initializationOuterBiasCoordinates, initializationOuterWeightCoordinates]

/-- The exponential squared-chord kernel left after averaging one complete
outer row of the literal frozen-Taylor phase. -/
def outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel {n r : ℕ}
    (M : ℕ)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (x y : ℝ) : ℝ :=
  Real.exp (-((outerWeightVariance r : ℝ) * ∑ i,
    (outerFeatureMatrixFiberFrozenHiddenTaylorPolynomial M e i ((x + 1) / 2) -
      outerFeatureMatrixFiberFrozenHiddenTaylorPolynomial M e i ((y + 1) / 2)) ^ 2 / 2)) / 2

/-- The frozen-Taylor Gaussian chord kernel is measurable in its source pair. -/
theorem measurable_outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel_source
    {n r : ℕ}
    (M : ℕ)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) :
    Measurable (fun p : ℝ × ℝ ↦
      outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e p.1 p.2) := by
  unfold outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel
    outerFeatureMatrixFiberFrozenHiddenTaylorPolynomial
    outerWeightMatrixEnvironmentHiddenTaylorPolynomial
    outerWeightMatrixEnvironmentHiddenTaylorMatrix
    outerWeightMatrixEnvironmentHiddenBias
    outerWeightMatrixEnvironmentHiddenWeightRow
    uniformFixedBlockFromOuterWeightMatrixEnvironment
    outerWeightMatrixEnvironmentTuple
    nonAmplitudeEnvironmentLift nonAmplitudeEnvironmentTuple
    outerFeatureMatrixReassembly outerFeatureMatrixConstantRows
  fun_prop

/-- The frozen-Taylor Gaussian chord kernel is nonnegative. -/
theorem outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel_nonneg
    {n r : ℕ}
    (M : ℕ)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (x y : ℝ) :
    0 ≤ outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e x y := by
  unfold outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel
  positivity

/-- The frozen-Taylor Gaussian chord kernel is bounded by one half. -/
theorem outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel_le_half
    {n r : ℕ}
    (M : ℕ)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (x y : ℝ) :
    outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e x y ≤ 1 / 2 := by
  unfold outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel
  apply div_le_div_of_nonneg_right
  · rw [Real.exp_le_one_iff]
    apply neg_nonpos.mpr
    positivity
  · norm_num

/-- The frozen-Taylor Gaussian chord kernel has integrable weighted
trigonometric-five source entries. -/
theorem integrable_outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel_weighted
    {n r : ℕ}
    (M : ℕ)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (i j : Fin 5) :
    Integrable (fun p : ℝ × ℝ ↦
      outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e p.1 p.2 *
        trigonometricFiveTest i p.1 * trigonometricFiveTest j p.2)
      (normalizedIntervalMeasure.prod normalizedIntervalMeasure) := by
  apply integrable_trigonometricFiveWeightedKernel_of_bound i j
    (C := (1 / 2 : ℝ))
    (outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e)
  · exact measurable_outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel_source M e
  · norm_num
  · intro x y
    rw [abs_of_nonneg
      (outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel_nonneg M e x y)]
    exact outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel_le_half M e x y

/-- The affine frozen-Taylor sine row has the exact exponential Gaussian
chord covariance. -/
theorem integral_outerFeatureRowPair_frozenHiddenTaylorSine_covariance_eq_gaussianChord
    {n r : ℕ}
    (M : ℕ)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (k : Fin n) (x y : ℝ) :
    (∫ p, Real.sin (outerFeatureMatrixFiberFrozenHiddenTaylorPhase M e k p ((x + 1) / 2)) *
      Real.sin (outerFeatureMatrixFiberFrozenHiddenTaylorPhase M e k p ((y + 1) / 2))
      ∂((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k))) =
      outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e x y := by
  unfold outerFeatureMatrixFiberFrozenHiddenTaylorPhase
    outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel
  simpa only using integral_outerFeatureRowPair_sine_affine_covariance_eq_gaussian k
    (fun i ↦ outerFeatureMatrixFiberFrozenHiddenTaylorPolynomial M e i ((x + 1) / 2))
    (fun i ↦ outerFeatureMatrixFiberFrozenHiddenTaylorPolynomial M e i ((y + 1) / 2))

/-- The affine frozen-Taylor cosine row has the same exponential Gaussian
chord covariance. -/
theorem integral_outerFeatureRowPair_frozenHiddenTaylorCosine_covariance_eq_gaussianChord
    {n r : ℕ}
    (M : ℕ)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (k : Fin n) (x y : ℝ) :
    (∫ p, Real.cos (outerFeatureMatrixFiberFrozenHiddenTaylorPhase M e k p ((x + 1) / 2)) *
      Real.cos (outerFeatureMatrixFiberFrozenHiddenTaylorPhase M e k p ((y + 1) / 2))
      ∂((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k))) =
      outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e x y := by
  unfold outerFeatureMatrixFiberFrozenHiddenTaylorPhase
    outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel
  simpa only using integral_outerFeatureRowPair_cosine_affine_covariance_eq_gaussian k
    (fun i ↦ outerFeatureMatrixFiberFrozenHiddenTaylorPolynomial M e i ((x + 1) / 2))
    (fun i ↦ outerFeatureMatrixFiberFrozenHiddenTaylorPolynomial M e i ((y + 1) / 2))

end

end MMNNTrain
