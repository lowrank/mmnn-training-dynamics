import MMNNTrain.Model.Operators.FiniteSourceRidgeQuadraticSpectral
import MMNNTrain.Initialization.Compression.Spectral.InitializationActualCompressionSpectralCutoff
import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenQuadraticPSDMatrixSpectralData

/-!
The strict-complement covariance-resolvent trace is controlled by the
unprojected reference effective dimension.  At the half-ridge used by the
reconstruction ledger, the dimension changes by at most a factor of two.

This is a deterministic trace estimate only.  A probability calibration that
fits the resulting `mu * dimensionBound` energy charge is still required.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- Matrix trace agrees with the linear-map trace of the Euclidean realization. -/
theorem finiteSourceMatrix_trace_eq_linearMap_trace
    {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    Q.trace = LinearMap.trace ℝ (InitialAmplitudeEuclideanSpace n) Q.toEuclideanLin := by
  change (∑ k : Fin n, Q k k) = _
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin n) ℝ)]
  apply Finset.sum_congr rfl
  intro k hk
  rw [← sourceInitialHiddenQuadraticMatrixForm_basisFun_eq_diagonal Q k]
  rfl

/-- Compressing a finite-source covariance-resolvent quadratic by an
orthogonal projection cannot increase its trace. -/
theorem finiteSourceCovarianceResolventQuadraticMatrix_trace_le_of_orthogonalProjection
    {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (T : InitialAmplitudeEuclideanSpace n →L[ℝ] H)
    (U : Submodule ℝ (InitialAmplitudeEuclideanSpace n)) [U.HasOrthogonalProjection]
    {mu : ℝ} (hmu : 0 < mu) :
    (finiteSourceCovarianceResolventQuadraticMatrix T (T.comp U.starProjection) mu hmu).trace ≤
      (finiteSourceCovarianceResolventQuadraticMatrix T T mu hmu).trace := by
  let Q := finiteSourceCovarianceResolventQuadraticMatrix T T mu hmu
  let QP := finiteSourceCovarianceResolventQuadraticMatrix T (T.comp U.starProjection) mu hmu
  let A := Q.toEuclideanLin
  let p := U.starProjection.toLinearMap
  let W := p.comp (A.comp p)
  let hQ : Q.PosSemidef := posSemidef_finiteSourceCovarianceResolventQuadraticMatrix T T hmu
  let b := sourceInitialHiddenQuadraticPSDMatrixEigenbasis Q hQ
  have hpIdem : p.comp p = p := by
    exact ContinuousLinearMap.IsIdempotentElem.toLinearMap U.isIdempotentElem_starProjection
  have hA : A.IsSymmetric := by
    exact Matrix.isSymmetric_toEuclideanLin_iff.mpr hQ.isHermitian
  have hform (x : InitialAmplitudeEuclideanSpace n) :
      sourceInitialHiddenQuadraticMatrixForm QP x =
        inner ℝ x (W x) := by
    calc
      sourceInitialHiddenQuadraticMatrixForm QP x =
          inner ℝ (finiteRankCovarianceResolvent T mu hmu (T (U.starProjection x)))
            (T (U.starProjection x)) := by
          simpa only [QP, ContinuousLinearMap.comp_apply] using
            sourceInitialHiddenQuadraticMatrixForm_finiteSourceCovarianceResolventQuadraticMatrix
              T (T.comp U.starProjection) hmu x
      _ = sourceInitialHiddenQuadraticMatrixForm Q (U.starProjection x) := by
          symm
          simpa only [Q] using
            sourceInitialHiddenQuadraticMatrixForm_finiteSourceCovarianceResolventQuadraticMatrix
              T T hmu (U.starProjection x)
      _ = inner ℝ x (W x) := by
          change inner ℝ (U.starProjection x) (A (U.starProjection x)) =
            inner ℝ x (U.starProjection (A (U.starProjection x)))
          exact U.inner_starProjection_left_eq_right x (A (U.starProjection x))
  have htraceW : QP.trace =
      LinearMap.trace ℝ (InitialAmplitudeEuclideanSpace n) W := by
    calc
      QP.trace = LinearMap.trace ℝ (InitialAmplitudeEuclideanSpace n) QP.toEuclideanLin :=
        finiteSourceMatrix_trace_eq_linearMap_trace QP
      _ = ∑ i, inner ℝ (b i) (W (b i)) := by
        rw [LinearMap.trace_eq_sum_inner _ b]
        apply Finset.sum_congr rfl
        intro i hi
        have h := hform (b i)
        simpa only [sourceInitialHiddenQuadraticMatrixForm] using h
      _ = LinearMap.trace ℝ (InitialAmplitudeEuclideanSpace n) W :=
        (LinearMap.trace_eq_sum_inner W b).symm
  have htraceCycle :
      LinearMap.trace ℝ (InitialAmplitudeEuclideanSpace n) W =
        LinearMap.trace ℝ (InitialAmplitudeEuclideanSpace n) (A.comp p) := by
    calc
      LinearMap.trace ℝ (InitialAmplitudeEuclideanSpace n) W =
          LinearMap.trace ℝ (InitialAmplitudeEuclideanSpace n) ((A.comp p).comp p) := by
        change LinearMap.trace ℝ (InitialAmplitudeEuclideanSpace n)
            (p.comp (A.comp p)) =
          LinearMap.trace ℝ (InitialAmplitudeEuclideanSpace n) ((A.comp p).comp p)
        exact (LinearMap.trace_comp_comm' p (A.comp p)).symm
      _ = LinearMap.trace ℝ (InitialAmplitudeEuclideanSpace n) (A.comp p) := by
        rw [LinearMap.comp_assoc, hpIdem]
  have htraceAP : LinearMap.trace ℝ (InitialAmplitudeEuclideanSpace n) (A.comp p) =
      ∑ i, sourceInitialHiddenQuadraticPSDMatrixEigenvalue Q hQ i *
        ‖U.starProjection (b i)‖ ^ 2 := by
    rw [LinearMap.trace_eq_sum_inner _ b]
    apply Finset.sum_congr rfl
    intro i hi
    have heigen :=
      sourceInitialHiddenQuadraticPSDMatrix_toEuclideanLin_apply_eigenbasis Q hQ i
    have hprojInner : inner ℝ (b i) (U.starProjection (b i)) =
        ‖U.starProjection (b i)‖ ^ 2 := by
      rw [real_inner_comm]
      change inner ℝ (U.starProjection (b i)) (b i) =
        ‖U.orthogonalProjectionOnto (b i)‖ ^ 2
      simpa only [RCLike.re_to_real] using
        (U.re_inner_starProjection_eq_normSq (b i))
    calc
      inner ℝ (b i) (A (U.starProjection (b i))) =
          inner ℝ (A (b i)) (U.starProjection (b i)) := (hA _ _).symm
      _ = inner ℝ
          (sourceInitialHiddenQuadraticPSDMatrixEigenvalue Q hQ i • b i)
          (U.starProjection (b i)) := by rw [heigen]
      _ = sourceInitialHiddenQuadraticPSDMatrixEigenvalue Q hQ i *
          inner ℝ (b i) (U.starProjection (b i)) := by
        rw [real_inner_smul_left]
      _ = sourceInitialHiddenQuadraticPSDMatrixEigenvalue Q hQ i *
          ‖U.starProjection (b i)‖ ^ 2 := by rw [hprojInner]
  have hnorm (i : Fin n) : ‖U.starProjection (b i)‖ ^ 2 ≤ 1 := by
    have hle : ‖U.starProjection (b i)‖ ≤ 1 := by
      calc
        ‖U.starProjection (b i)‖ ≤ ‖b i‖ := U.norm_starProjection_apply_le _
        _ = 1 := b.norm_eq_one i
    nlinarith [norm_nonneg (U.starProjection (b i))]
  have htraceA :
      LinearMap.trace ℝ (InitialAmplitudeEuclideanSpace n) A = Q.trace := by
    exact (finiteSourceMatrix_trace_eq_linearMap_trace Q).symm
  calc
    QP.trace = LinearMap.trace ℝ (InitialAmplitudeEuclideanSpace n) W := htraceW
    _ = LinearMap.trace ℝ (InitialAmplitudeEuclideanSpace n) (A.comp p) := htraceCycle
    _ = ∑ i, sourceInitialHiddenQuadraticPSDMatrixEigenvalue Q hQ i *
        ‖U.starProjection (b i)‖ ^ 2 := htraceAP
    _ ≤ ∑ i, sourceInitialHiddenQuadraticPSDMatrixEigenvalue Q hQ i := by
      apply Finset.sum_le_sum
      intro i hi
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hnorm i)
        (sourceInitialHiddenQuadraticPSDMatrixEigenvalue_nonneg Q hQ i)
    _ = Q.trace := sourceInitialHiddenQuadraticPSDMatrixEigenvalue_sum_eq_trace Q hQ

/-- The covariance-resolvent quadratic form at half ridge is bounded by
twice the same quadratic form at the full ridge. -/
theorem finiteRankCovarianceResolvent_quadratic_half_le_two
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : E →L[ℝ] H) {mu : ℝ} (hmu : 0 < mu) (f : H) :
    inner ℝ (finiteRankCovarianceResolvent T (mu / 2) (by linarith) f) f ≤
      2 * inner ℝ (finiteRankCovarianceResolvent T mu hmu f) f := by
  have hhalf : 0 < mu / 2 := by linarith
  let A := (1 / 2 : ℝ) • finiteRankCovarianceShift T mu
  let B := finiteRankCovarianceShift T (mu / 2)
  let RA := (2 : ℝ) • finiteRankCovarianceResolvent T mu hmu
  let RB := finiteRankCovarianceResolvent T (mu / 2) hhalf
  have hAself : IsSelfAdjoint A := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff']
    simp only [A, map_smul, (finiteRankCovarianceShift_isSelfAdjoint T mu).adjoint_eq]
  have hApositive : ∀ x : H, 0 ≤ inner ℝ (A x) x := by
    intro x
    have hlow := finiteRankCovarianceShift_quadratic_lower T mu x
    dsimp only [A]
    rw [smul_apply, real_inner_smul_left]
    nlinarith [mul_nonneg hmu.le (sq_nonneg ‖x‖)]
  have horder : ∀ x : H, inner ℝ (A x) x ≤ inner ℝ (B x) x := by
    intro x
    have hcovariance : 0 ≤ inner ℝ (T (ContinuousLinearMap.adjoint T x)) x := by
      rw [← ContinuousLinearMap.adjoint_inner_right T (ContinuousLinearMap.adjoint T x) x,
        real_inner_self_eq_norm_sq]
      positivity
    dsimp only [A, B, finiteRankCovarianceShift]
    simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, smul_add, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    nlinarith
  have hAinv : A * RA = 1 := by
    calc
      A * RA = (2 : ℝ) • (A * finiteRankCovarianceResolvent T mu hmu) := by
        dsimp only [RA]
        change A.comp ((2 : ℝ) • finiteRankCovarianceResolvent T mu hmu) =
          (2 : ℝ) • A.comp (finiteRankCovarianceResolvent T mu hmu)
        rw [ContinuousLinearMap.comp_smul]
      _ = (2 : ℝ) • ((1 / 2 : ℝ) •
          (finiteRankCovarianceShift T mu * finiteRankCovarianceResolvent T mu hmu)) := by
        dsimp only [A]
        change (2 : ℝ) • (((1 / 2 : ℝ) • finiteRankCovarianceShift T mu).comp
            (finiteRankCovarianceResolvent T mu hmu)) =
          (2 : ℝ) • ((1 / 2 : ℝ) •
            (finiteRankCovarianceShift T mu).comp (finiteRankCovarianceResolvent T mu hmu))
        congr 1
      _ = 1 := by
        rw [smul_smul, finiteRankCovarianceShift_mul_resolvent T hmu]
        norm_num
  have hBinv : B * RB = 1 := by
    simpa only [B, RB] using finiteRankCovarianceShift_mul_resolvent T hhalf
  have h := inner_rightInverse_le_of_quadratic_order
    A B RA RB hAself hApositive horder hAinv hBinv f
  simpa only [RB, RA, smul_apply, real_inner_smul_left] using h

/-- The finite-source ridge effective dimension at half ridge is at most
twice its value at the original ridge. -/
theorem finiteSourceRidgeEffectiveDimension_half_le_two
    {n : ℕ} (T : InitialAmplitudeEuclideanSpace n →L[ℝ]
      Lp ℝ 2 normalizedIntervalMeasure)
    {mu : ℝ} (hmu : 0 < mu) :
    finiteSourceRidgeEffectiveDimension T (mu / 2) (by linarith) ≤
      2 * finiteSourceRidgeEffectiveDimension T mu hmu := by
  unfold finiteSourceRidgeEffectiveDimension
  calc
    (∑ k : Fin n, inner ℝ
        (T (finiteRankGramResolvent T (mu / 2) (by linarith)
          (EuclideanSpace.basisFun (Fin n) ℝ k)))
        (T (EuclideanSpace.basisFun (Fin n) ℝ k))) =
      ∑ k : Fin n, inner ℝ
        (finiteRankCovarianceResolvent T (mu / 2) (by linarith)
          (T (EuclideanSpace.basisFun (Fin n) ℝ k)))
        (T (EuclideanSpace.basisFun (Fin n) ℝ k)) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [finiteRankGramResolvent_apply_intertwines_covarianceResolvent]
    _ ≤ ∑ k : Fin n, 2 * inner ℝ
        (finiteRankCovarianceResolvent T mu hmu
          (T (EuclideanSpace.basisFun (Fin n) ℝ k)))
        (T (EuclideanSpace.basisFun (Fin n) ℝ k)) := by
      apply Finset.sum_le_sum
      intro k hk
      -- The half-ridge inverse is dominated by twice the full-ridge inverse.
      have h := finiteRankCovarianceResolvent_quadratic_half_le_two T hmu
        (T (EuclideanSpace.basisFun (Fin n) ℝ k))
      simpa only [real_inner_smul_left] using h
    _ = 2 * ∑ k : Fin n, inner ℝ
        (finiteRankCovarianceResolvent T mu hmu
          (T (EuclideanSpace.basisFun (Fin n) ℝ k)))
        (T (EuclideanSpace.basisFun (Fin n) ℝ k)) := by rw [Finset.mul_sum]
    _ = 2 * finiteSourceRidgeEffectiveDimension T mu hmu := by
      unfold finiteSourceRidgeEffectiveDimension
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      rw [finiteRankGramResolvent_apply_intertwines_covarianceResolvent]

/-- Projecting onto the actual strict-high complement cannot increase the
covariance-resolvent trace, at the same ridge. This form can use a local
effective-dimension bound without installing it as a global condition field. -/
theorem finiteSourceStrictComplement_trace_le_effectiveDimension
    {n r M : ℕ}
    (T : InitialAmplitudeEuclideanSpace n →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure)
    (e : NonAmplitudeEnvironment n r) (tau : ℝ) {mu : ℝ} (hmu : 0 < mu) :
    (finiteSourceCovarianceResolventQuadraticMatrix T
      (T.comp (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        (sourceActualCompressionStrictHighComplementMatrix (M := M) e tau))) mu hmu).trace ≤
      finiteSourceRidgeEffectiveDimension T mu hmu := by
  let K : Submodule ℝ (InitialAmplitudeEuclideanSpace n) := LinearMap.range
    (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff
      (M := M) e (tau ^ 2)).toEuclideanLin
  let _ : CompleteSpace K := FiniteDimensional.complete ℝ K
  have hP : Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
      (sourceActualCompressionStrictHighComplementMatrix (M := M) e tau) =
      Kᗮ.starProjection := by
    apply ContinuousLinearMap.ext
    intro x
    change (sourceActualCompressionStrictHighComplementMatrix (M := M) e tau).toEuclideanLin x =
      (Kᗮ.starProjection) x
    rw [sourceActualCompressionStrictHighComplementMatrix_toEuclideanLin_eq,
      Submodule.starProjection_orthogonal]
    rfl
  rw [hP]
  exact (finiteSourceCovarianceResolventQuadraticMatrix_trace_le_of_orthogonalProjection
    T Kᗮ hmu).trans_eq
      (finiteSourceCovarianceResolventQuadraticMatrix_trace_eq_effectiveDimension T hmu)

/-- The covariance-resolvent trace of a source map projected onto the literal
strict-high complement, at the ledger's half-ridge, is at most twice the
reference effective-dimension bound recorded at ridge `mu`.

This deterministic estimate does not assert that `mu * dimensionBound` is
small enough for the high-probability reconstruction ledger. -/
theorem
    InitializationPostFirstKickStrictReferenceCondition.strictComplement_trace_le_two_dimensionBound
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (e : NonAmplitudeEnvironment n r) (high : InitialAmplitudeEuclideanSpace n) :
    (finiteSourceCovarianceResolventQuadraticMatrix
      (condition.referenceFeatureMap e high)
      ((condition.referenceFeatureMap e high).comp
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
          (sourceActualCompressionStrictHighComplementMatrix (M := M) e tau)))
      (mu / 2) (by linarith)).trace ≤ 2 * dimensionBound := by
  let T := condition.referenceFeatureMap e high
  have hhalf := finiteSourceRidgeEffectiveDimension_half_le_two T hmu
  have hdim := condition.effectiveDimension e high
  calc
    (finiteSourceCovarianceResolventQuadraticMatrix T
      (T.comp (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        (sourceActualCompressionStrictHighComplementMatrix (M := M) e tau)))
      (mu / 2) (by linarith)).trace ≤
        finiteSourceRidgeEffectiveDimension T (mu / 2) (by linarith) :=
      finiteSourceStrictComplement_trace_le_effectiveDimension T e tau (by linarith)
    _ ≤ 2 * finiteSourceRidgeEffectiveDimension T mu hmu := hhalf
    _ ≤ 2 * dimensionBound := mul_le_mul_of_nonneg_left hdim (by norm_num)

end

end MMNNTrain
