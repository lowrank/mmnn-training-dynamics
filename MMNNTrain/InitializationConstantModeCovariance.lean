import MMNNTrain.InitializationNearIdentityFiveReferenceTailParameters
import MMNNTrain.InitializationSourceOutputCovarianceAtInitialization

/-!
The constant Fourier test as an output-feature covariance coordinate.

This is the deterministic bridge needed to reuse the initialized five-mode
Gram tail for the constant target direction.  It makes no trajectory claim.
-/

namespace MMNNTrain

open MeasureTheory RealTrigPolynomial

noncomputable section

/-- The zeroth trigonometric test is precisely the normalized `L²` constant. -/
theorem trigonometricFiveTestL2_zero_eq_oneL2 :
    trigonometricFiveTestL2 (0 : Fin 5) = RealTrigPolynomial.oneL2 := by
  rw [Lp.ext_iff]
  filter_upwards [trigonometricFiveTestL2_coeFn_ae (0 : Fin 5),
    RealTrigPolynomial.one_memLpTwo.coeFn_toLp] with x htest hone
  simpa only [RealTrigPolynomial.oneL2, trigonometricFiveTest_zero] using
    htest.trans hone.symm

/-- A diagonal trigonometric analysis Gram entry is the corresponding source
covariance quadratic form. -/
theorem sourceTrigonometricFiveOutputAnalysisRowGram_diagonal_eq_sourceCovariance
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (j : Fin 5) :
    RealTrigPolynomial.sourceTrigonometricFiveOutputAnalysisRowGram e j j =
      inner ℝ (sourceInitialAmplitudeOutputL2HilbertEuclideanCovariance e
        (trigonometricFiveTestL2 j)) (trigonometricFiveTestL2 j) := by
  let A := sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e
  let f := trigonometricFiveTestL2 j
  have hcoefficient (k : Fin n) :
      sourceTrigonometricFiveAnalysisCoefficient e j k =
        ContinuousLinearMap.adjoint A f k := by
    have htest :
        inner ℝ (trigonometricFiveTestL2 j)
          (A (EuclideanSpace.basisFun (Fin n) ℝ k)) =
          sourceTrigonometricFiveAnalysisCoefficient e j k := by
      have htestbasis :=
        inner_trigonometricFiveTestL2_sourceInitialAmplitudeOutput_basisFun_eq_analysisCoefficient
          e j k
      exact htestbasis
    calc
      sourceTrigonometricFiveAnalysisCoefficient e j k =
          inner ℝ (trigonometricFiveTestL2 j)
            (A (EuclideanSpace.basisFun (Fin n) ℝ k)) := by
              exact htest.symm
      _ = inner ℝ (A (EuclideanSpace.basisFun (Fin n) ℝ k))
          (trigonometricFiveTestL2 j) := real_inner_comm _ _
      _ = inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ k)
          (ContinuousLinearMap.adjoint A f) := by
            rw [ContinuousLinearMap.adjoint_inner_right]
      _ = ContinuousLinearMap.adjoint A f k := by
            rw [EuclideanSpace.basisFun_inner]
  rw [sourceInitialAmplitudeOutputL2HilbertEuclideanCovariance,
    ContinuousLinearMap.comp_apply]
  change (∑ k, sourceTrigonometricFiveAnalysisCoefficient e j k *
      sourceTrigonometricFiveAnalysisCoefficient e j k) =
    inner ℝ (A (ContinuousLinearMap.adjoint A f)) f
  simp_rw [hcoefficient]
  calc
    (∑ k, ContinuousLinearMap.adjoint A f k * ContinuousLinearMap.adjoint A f k) =
        inner ℝ (ContinuousLinearMap.adjoint A f) (ContinuousLinearMap.adjoint A f) := by
          rw [PiLp.inner_apply]
          simp only [Real.inner_apply]
    _ = inner ℝ (A (ContinuousLinearMap.adjoint A f)) f := by
          rw [ContinuousLinearMap.adjoint_inner_right]

/-- The zeroth width-rescaled five-Gram coordinate is exactly width times the
initialized output-feature covariance energy of the constant direction. -/
theorem initializationOuterFeatureMatrixFiberFiveNormalizedRowGram_zero_zero_eq_constantCovariance
    {n r : ℕ} (hn : n ≠ 0) (z : InitializationCoordinate n r → ℝ) :
    initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix z 0 0 =
      (n : ℝ) * inner ℝ (normalizedOutputFeatureCovariance (decodeInitialization z).1
        (decodeInitialization z).2 RealTrigPolynomial.oneL2) RealTrigPolynomial.oneL2 := by
  rw [initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix_eq_width_smul_rowGram]
  change (n : ℝ) * RealTrigPolynomial.sourceTrigonometricFiveOutputAnalysisRowGram
      (nonAmplitudeEnvironmentTuple n r z) 0 0 = _
  have hinitial :
      sourceInitialAmplitudeOutputL2HilbertEuclideanCovariance
        (nonAmplitudeEnvironmentTuple n r z) =
        normalizedOutputFeatureCovariance (decodeInitialization z).1
          (decodeInitialization z).2 := by
    have hsource :=
      sourceInitialAmplitudeOutputL2HilbertEuclideanCovariance_eq_normalizedOutputFeatureCovariance
        hn (nonAmplitudeEnvironmentTuple n r z)
    calc
      sourceInitialAmplitudeOutputL2HilbertEuclideanCovariance
          (nonAmplitudeEnvironmentTuple n r z) =
          normalizedOutputFeatureCovariance
            (decodeInitialization (nonAmplitudeEnvironmentLift n r
              (nonAmplitudeEnvironmentTuple n r z))).1
            (decodeInitialization (nonAmplitudeEnvironmentLift n r
              (nonAmplitudeEnvironmentTuple n r z))).2 :=
        hsource
      _ = normalizedOutputFeatureCovariance (decodeInitialization z).1
          (decodeInitialization z).2 :=
        normalizedOutputFeatureCovariance_eq_nonAmplitudeEnvironmentLift z
  rw [sourceTrigonometricFiveOutputAnalysisRowGram_diagonal_eq_sourceCovariance,
    trigonometricFiveTestL2_zero_eq_oneL2,
    hinitial]

/-- Constant-direction covariance failure is a special case of five-Gram
quadratic-margin failure, obtained from the zeroth coordinate vector. -/
theorem constantCovarianceBadEvent_subset_fiveGramQuadraticMarginBadEvent
    {n r : ℕ} (hn : n ≠ 0) (gamma epsilon : ℝ) :
    {z | (n : ℝ) * inner ℝ (normalizedOutputFeatureCovariance (decodeInitialization z).1
      (decodeInitialization z).2 RealTrigPolynomial.oneL2) RealTrigPolynomial.oneL2 <
        gamma - 5 * epsilon} ⊆
      finiteFiveGramQuadraticMarginBadEvent
        (initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix (n := n) (r := r))
        gamma epsilon := by
  intro z hz
  let x : Fin 5 → ℝ := fun i ↦ if i = 0 then 1 else 0
  refine ⟨x, ?_⟩
  have hentry :=
    initializationOuterFeatureMatrixFiberFiveNormalizedRowGram_zero_zero_eq_constantCovariance
      hn z
  have hquadratic :
      dotProduct x (Matrix.mulVec
        (initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix z) x) =
        initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix z 0 0 := by
    simp [x, dotProduct, Matrix.mulVec]
  have hunit : dotProduct x x = 1 := by
    simp [x, dotProduct]
  rw [hquadratic, hunit, hentry]
  simpa using hz

/-- The near-identity five-Gram ledger gives an explicit initialized lower
tail for the constant output-feature covariance direction. -/
theorem exists_constantCovarianceBadEvent_measureReal_le_refTail_nearIdentityFiveWidth
    (m s : ℕ) (profileEpsilon : ℝ) (hprofileEpsilon : 0 ≤ profileEpsilon)
    {epsilon : ℝ} (hepsilon : 0 ≤ epsilon) :
    ∃ N : ℕ, ∃ deviation tau : ℝ, 0 < N ∧ 0 ≤ deviation ∧ 0 ≤ tau ∧
      (initializationProbabilitySpace (5 + m) (1 + s) :
        Measure (InitializationCoordinate (5 + m) (1 + s) → ℝ)).real
        {z | ((5 + m : ℕ) : ℝ) *
          inner ℝ (normalizedOutputFeatureCovariance (decodeInitialization z).1
            (decodeInitialization z).2 RealTrigPolynomial.oneL2) RealTrigPolynomial.oneL2 <
            ((initializationOuterFeatureMatrixFiberFivePopulationReference
              (5 + m) (1 + s)).det / 2) / (5 * ((5 + m : ℕ) : ℝ)) ^ 4 - 5 * epsilon} ≤
        50 * Real.exp (-epsilon ^ 2 /
          (2 * ∑ _k : Fin (5 + m), boundedIntervalSubgaussianVariance (-1) 1)) +
          (∑ x ∈ compactifiedChordSourceGrid N, ∑ y : compactifiedChordSourceGrid N,
            initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCharge
              (5 + m) (1 + s) x y profileEpsilon deviation +
            2 * ((1 + s : ℕ) : ℝ) * ((5 + m : ℕ) : ℝ) * Real.exp (-(3 * tau / 2))) := by
  obtain ⟨N, deviation, tau, hN, hdeviation, htau, htail⟩ :=
    exists_fiveGramMargin_measureReal_le_refTail_nearIdentityFiveWidth
      m s profileEpsilon hprofileEpsilon hepsilon
  refine ⟨N, deviation, tau, hN, hdeviation, htau, ?_⟩
  calc
    (initializationProbabilitySpace (5 + m) (1 + s) :
        Measure (InitializationCoordinate (5 + m) (1 + s) → ℝ)).real
        {z | ((5 + m : ℕ) : ℝ) *
          inner ℝ (normalizedOutputFeatureCovariance (decodeInitialization z).1
            (decodeInitialization z).2 RealTrigPolynomial.oneL2) RealTrigPolynomial.oneL2 <
            ((initializationOuterFeatureMatrixFiberFivePopulationReference
              (5 + m) (1 + s)).det / 2) / (5 * ((5 + m : ℕ) : ℝ)) ^ 4 - 5 * epsilon} ≤
        (initializationProbabilitySpace (5 + m) (1 + s) :
          Measure (InitializationCoordinate (5 + m) (1 + s) → ℝ)).real
          (finiteFiveGramQuadraticMarginBadEvent
            (initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix
              (n := 5 + m) (r := 1 + s))
            (((initializationOuterFeatureMatrixFiberFivePopulationReference
              (5 + m) (1 + s)).det / 2) / (5 * ((5 + m : ℕ) : ℝ)) ^ 4) epsilon) :=
      measureReal_mono
        (constantCovarianceBadEvent_subset_fiveGramQuadraticMarginBadEvent
          (by omega) _ _)
    _ ≤ _ := htail

end

end MMNNTrain
