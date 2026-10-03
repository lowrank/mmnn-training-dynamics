import MMNNTrain.Model.Operators.FiniteSourceRidgeEffectiveDimensionHilbertSchmidt
import MMNNTrain.Initialization.Reference.InitializationActualStrictReferenceConditional
import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenQuadraticPSDMatrixSpectralData
import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenQuadraticSpectralChernoffTrace
import MMNNTrain.Scaffold.OperatorTheory.Ridge.FiniteSpectralCutoffResolvent
import MMNNTrain.Model.Operators.PositiveRidgeLowFilter
import MMNNTrain.Scaffold.OperatorTheory.Ridge.RealHilbertRidgeOrder

/-!
The concrete finite matrix for a covariance-resolvent energy of a finite
source field.  It turns a frozen source map `S` into the exact positive
semidefinite quadratic form associated to `S† (T T† + mu I)⁻¹ S`.

This is deterministic linear algebra.  In particular, it does not estimate
the matrix trace, make `S` measurable in a conditioning environment, or
assert a conditional probability tail.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- A covariance operator-norm cap converts ridge energy back to ordinary
norm energy.  It is the inverse-order inequality
`(covarianceBound + mu)⁻¹ I ≤ (T T† + mu I)⁻¹` in quadratic form. -/
theorem norm_sq_le_covarianceBound_add_mul_finiteRankCovarianceResolvent_quadratic
    {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : InitialAmplitudeEuclideanSpace n →L[ℝ] H)
    {mu covarianceBound : ℝ} (hmu : 0 < mu)
    (hcovariance : ‖T.comp (ContinuousLinearMap.adjoint T)‖ ≤ covarianceBound)
    (y : H) :
    ‖y‖ ^ 2 ≤ (covarianceBound + mu) *
      inner ℝ (finiteRankCovarianceResolvent T mu hmu y) y := by
  have hcovariance_nonneg : 0 ≤ covarianceBound :=
    (norm_nonneg (T.comp (ContinuousLinearMap.adjoint T))).trans hcovariance
  have hsum : 0 < covarianceBound + mu := add_pos_of_nonneg_of_pos hcovariance_nonneg hmu
  let A := finiteRankCovarianceShift T mu
  let B : H →L[ℝ] H := (covarianceBound + mu) • ContinuousLinearMap.id ℝ H
  let RA := finiteRankCovarianceResolvent T mu hmu
  let RB : H →L[ℝ] H := (covarianceBound + mu)⁻¹ • ContinuousLinearMap.id ℝ H
  have horder (x : H) : inner ℝ (A x) x ≤ inner ℝ (B x) x := by
    have hcov : inner ℝ ((T.comp (ContinuousLinearMap.adjoint T)) x) x ≤
        covarianceBound * ‖x‖ ^ 2 := by
      calc
        inner ℝ ((T.comp (ContinuousLinearMap.adjoint T)) x) x ≤
            ‖(T.comp (ContinuousLinearMap.adjoint T)) x‖ * ‖x‖ :=
          real_inner_le_norm _ _
        _ ≤ (‖T.comp (ContinuousLinearMap.adjoint T)‖ * ‖x‖) * ‖x‖ := by
          gcongr
          exact (T.comp (ContinuousLinearMap.adjoint T)).le_opNorm x
        _ = ‖T.comp (ContinuousLinearMap.adjoint T)‖ * ‖x‖ ^ 2 := by ring
        _ ≤ covarianceBound * ‖x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hcovariance (sq_nonneg _)
    dsimp only [A, B, finiteRankCovarianceShift]
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
      inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    linarith
  have hBinverse : B * RB = 1 := by
    apply ContinuousLinearMap.ext
    intro x
    dsimp only [B, RB]
    simp only [mul_apply_eq_comp, smul_apply, ContinuousLinearMap.id_apply,
      one_apply_eq_self, smul_smul]
    rw [mul_inv_cancel₀ hsum.ne']
    exact one_smul ℝ x
  have hinverse := inner_rightInverse_le_of_quadratic_order
    A B RA RB
    (finiteRankCovarianceShift_isSelfAdjoint T mu)
    (fun x ↦ (mul_nonneg hmu.le (sq_nonneg _)).trans
      (finiteRankCovarianceShift_quadratic_lower T mu x))
    horder
    (finiteRankCovarianceShift_mul_resolvent T hmu)
    hBinverse y
  have hscaled : (covarianceBound + mu)⁻¹ * ‖y‖ ^ 2 ≤
      inner ℝ (finiteRankCovarianceResolvent T mu hmu y) y := by
    simpa only [RB, RA, smul_apply, ContinuousLinearMap.id_apply,
      real_inner_smul_left, real_inner_self_eq_norm_sq] using hinverse
  calc
    ‖y‖ ^ 2 = (covarianceBound + mu) *
        ((covarianceBound + mu)⁻¹ * ‖y‖ ^ 2) := by field_simp [hsum.ne']
    _ ≤ (covarianceBound + mu) *
        inner ℝ (finiteRankCovarianceResolvent T mu hmu y) y :=
      mul_le_mul_of_nonneg_left hscaled hsum.le

/-- The finite source matrix whose quadratic form is the covariance-ridge
energy of the source map `S`, measured using the covariance of `T`. -/
noncomputable def finiteSourceCovarianceResolventQuadraticMatrix
    {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T S : InitialAmplitudeEuclideanSpace n →L[ℝ] H)
    (mu : ℝ) (hmu : 0 < mu) : Matrix (Fin n) (Fin n) ℝ :=
  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm
    ((ContinuousLinearMap.adjoint S).comp
      ((finiteRankCovarianceResolvent T mu hmu).comp S))

/-- The source covariance-resolvent matrix is positive semidefinite. -/
theorem posSemidef_finiteSourceCovarianceResolventQuadraticMatrix
    {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T S : InitialAmplitudeEuclideanSpace n →L[ℝ] H)
    {mu : ℝ} (hmu : 0 < mu) :
    (finiteSourceCovarianceResolventQuadraticMatrix T S mu hmu).PosSemidef := by
  have hresolvent : (finiteRankCovarianceResolvent T mu hmu).IsPositive := by
    rw [ContinuousLinearMap.isPositive_iff']
    exact ⟨finiteRankCovarianceResolvent_isSelfAdjoint T hmu,
      fun f ↦ finiteRankCovarianceResolvent_quadratic_nonneg T hmu f⟩
  have hquadratic : ((ContinuousLinearMap.adjoint S).comp
      ((finiteRankCovarianceResolvent T mu hmu).comp S)).IsPositive :=
    hresolvent.adjoint_conj S
  rw [← Matrix.isPositive_toEuclideanLin_iff]
  change (((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ))
    ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm ((ContinuousLinearMap.adjoint S).comp
      ((finiteRankCovarianceResolvent T mu hmu).comp S))) :
      InitialAmplitudeEuclideanSpace n →L[ℝ] InitialAmplitudeEuclideanSpace n).toLinearMap).IsPositive
  rw [(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).apply_symm_apply]
  exact hquadratic.toLinearMap

/-- The matrix quadratic form is exactly the covariance-resolvent energy of
the finite source map `S`. -/
theorem sourceInitialHiddenQuadraticMatrixForm_finiteSourceCovarianceResolventQuadraticMatrix
    {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T S : InitialAmplitudeEuclideanSpace n →L[ℝ] H)
    {mu : ℝ} (hmu : 0 < mu) (xi : InitialAmplitudeEuclideanSpace n) :
    sourceInitialHiddenQuadraticMatrixForm
      (finiteSourceCovarianceResolventQuadraticMatrix T S mu hmu) xi =
      inner ℝ (finiteRankCovarianceResolvent T mu hmu (S xi)) (S xi) := by
  unfold sourceInitialHiddenQuadraticMatrixForm
  rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
  change inner ℝ xi (((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ))
    ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm ((ContinuousLinearMap.adjoint S).comp
      ((finiteRankCovarianceResolvent T mu hmu).comp S))) :
        InitialAmplitudeEuclideanSpace n →L[ℝ] InitialAmplitudeEuclideanSpace n) xi) =
      inner ℝ (finiteRankCovarianceResolvent T mu hmu (S xi)) (S xi)
  rw [(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).apply_symm_apply]
  change inner ℝ xi ((ContinuousLinearMap.adjoint S)
    (finiteRankCovarianceResolvent T mu hmu (S xi))) =
      inner ℝ (finiteRankCovarianceResolvent T mu hmu (S xi)) (S xi)
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact real_inner_comm _ _

/-- Evaluating a finite source matrix quadratic form at a standard Euclidean
basis vector recovers its corresponding diagonal entry. -/
theorem sourceInitialHiddenQuadraticMatrixForm_basisFun_eq_diagonal
    {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) :
    sourceInitialHiddenQuadraticMatrixForm Q (EuclideanSpace.basisFun (Fin n) ℝ k) =
      Q k k := by
  unfold sourceInitialHiddenQuadraticMatrixForm
  rw [EuclideanSpace.basisFun_inner, Matrix.toLpLin_apply]
  simp [Matrix.mulVec]

/-- The trace of any finite-source covariance-resolvent quadratic is at most
the source coordinate Hilbert--Schmidt mass divided by the ridge. -/
theorem finiteSourceCovarianceResolventQuadraticMatrix_trace_le_hilbertSchmidt_sq_div
    {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T S : InitialAmplitudeEuclideanSpace n →L[ℝ] H)
    {mu : ℝ} (hmu : 0 < mu) :
    (finiteSourceCovarianceResolventQuadraticMatrix T S mu hmu).trace ≤
      euclideanBasisHilbertSchmidtNorm S ^ 2 / mu := by
  apply (le_div_iff₀ hmu).mpr
  let Q := finiteSourceCovarianceResolventQuadraticMatrix T S mu hmu
  change Q.trace * mu ≤ euclideanBasisHilbertSchmidtNorm S ^ 2
  change (∑ k : Fin n, Q k k) * mu ≤ euclideanBasisHilbertSchmidtNorm S ^ 2
  rw [euclideanBasisHilbertSchmidtNorm_sq]
  calc
    (∑ k : Fin n, Q k k) * mu = ∑ k : Fin n, mu * inner ℝ
        (finiteRankCovarianceResolvent T mu hmu
          (S (EuclideanSpace.basisFun (Fin n) ℝ k)))
        (S (EuclideanSpace.basisFun (Fin n) ℝ k)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      rw [← sourceInitialHiddenQuadraticMatrixForm_basisFun_eq_diagonal Q k,
        sourceInitialHiddenQuadraticMatrixForm_finiteSourceCovarianceResolventQuadraticMatrix]
      ring
    _ ≤ ∑ k : Fin n, ‖S (EuclideanSpace.basisFun (Fin n) ℝ k)‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro k _
      exact finiteRankCovarianceResolvent_quadratic_le_norm_sq T hmu
        (S (EuclideanSpace.basisFun (Fin n) ℝ k))

/-- Right composition with the literal strict-complement projection leaves
the covariance-resolvent trace bounded by the unprojected source
Hilbert--Schmidt budget. -/
theorem finiteSourceCovarianceQuadratic_strictComplement_trace_le_hilbertSchmidt_sq_div
    {n r M : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (T : InitialAmplitudeEuclideanSpace n →L[ℝ] H)
    (e : NonAmplitudeEnvironment n r) (tau : ℝ)
    {mu : ℝ} (hmu : 0 < mu) :
    (finiteSourceCovarianceResolventQuadraticMatrix T
      (T.comp (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        (sourceActualCompressionStrictHighComplementMatrix (M := M) e tau))) mu hmu).trace ≤
      euclideanBasisHilbertSchmidtNorm T ^ 2 / mu := by
  let P := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
    (sourceActualCompressionStrictHighComplementMatrix (M := M) e tau)
  let S := T.comp P
  have hcontract : euclideanBasisHilbertSchmidtNorm S ≤
      euclideanBasisHilbertSchmidtNorm T := by
    apply euclideanBasisHilbertSchmidtNorm_comp_le_of_forall_norm_le T P
    intro x
    change ‖(Matrix.toEuclideanLin
      (sourceActualCompressionStrictHighComplementMatrix (M := M) e tau)) x‖ ≤ ‖x‖
    exact norm_sourceActualCompressionStrictHighComplement_apply_le e tau x
  have hSnonneg : 0 ≤ euclideanBasisHilbertSchmidtNorm S := by
    unfold euclideanBasisHilbertSchmidtNorm
    exact norm_nonneg _
  have hTnonneg : 0 ≤ euclideanBasisHilbertSchmidtNorm T := by
    unfold euclideanBasisHilbertSchmidtNorm
    exact norm_nonneg _
  have hsq : euclideanBasisHilbertSchmidtNorm S ^ 2 ≤
      euclideanBasisHilbertSchmidtNorm T ^ 2 :=
    (sq_le_sq₀ hSnonneg hTnonneg).mpr hcontract
  calc
    (finiteSourceCovarianceResolventQuadraticMatrix T S mu hmu).trace ≤
        euclideanBasisHilbertSchmidtNorm S ^ 2 / mu :=
      finiteSourceCovarianceResolventQuadraticMatrix_trace_le_hilbertSchmidt_sq_div T S hmu
    _ ≤ euclideanBasisHilbertSchmidtNorm T ^ 2 / mu :=
      div_le_div_of_nonneg_right hsq hmu.le

/-- For the reference source itself, the concrete matrix trace is exactly the
finite-source ridge effective dimension already used by the strict-reference
condition. -/
theorem finiteSourceCovarianceResolventQuadraticMatrix_trace_eq_effectiveDimension
    {n : ℕ} (T : InitialAmplitudeEuclideanSpace n →L[ℝ]
      Lp ℝ 2 normalizedIntervalMeasure)
    {mu : ℝ} (hmu : 0 < mu) :
    (finiteSourceCovarianceResolventQuadraticMatrix T T mu hmu).trace =
      finiteSourceRidgeEffectiveDimension T mu hmu := by
  let Q := finiteSourceCovarianceResolventQuadraticMatrix T T mu hmu
  change Q.trace = finiteSourceRidgeEffectiveDimension T mu hmu
  change (∑ k : Fin n, Q k k) = finiteSourceRidgeEffectiveDimension T mu hmu
  unfold finiteSourceRidgeEffectiveDimension
  apply Finset.sum_congr rfl
  intro k _
  calc
    Q k k = sourceInitialHiddenQuadraticMatrixForm Q
        (EuclideanSpace.basisFun (Fin n) ℝ k) :=
      (sourceInitialHiddenQuadraticMatrixForm_basisFun_eq_diagonal Q k).symm
    _ = inner ℝ (finiteRankCovarianceResolvent T mu hmu
          (T (EuclideanSpace.basisFun (Fin n) ℝ k)))
        (T (EuclideanSpace.basisFun (Fin n) ℝ k)) := by
      simpa only [Q] using
        sourceInitialHiddenQuadraticMatrixForm_finiteSourceCovarianceResolventQuadraticMatrix
          T T hmu (EuclideanSpace.basisFun (Fin n) ℝ k)
    _ = inner ℝ (T (finiteRankGramResolvent T mu hmu
          (EuclideanSpace.basisFun (Fin n) ℝ k)))
        (T (EuclideanSpace.basisFun (Fin n) ℝ k)) := by
      rw [finiteRankGramResolvent_apply_intertwines_covarianceResolvent]

/-- Concrete Hermitian spectral data for the covariance-resolvent source
quadratic.  The existing standardized-amplitude rotation theorem supplies
the law-invariance field of this record. -/
noncomputable def finiteSourceCovarianceResolventQuadraticSpectralDiagonalization
    {n r : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T S : InitialAmplitudeEuclideanSpace n →L[ℝ] H)
    (mu : ℝ) (hmu : 0 < mu) (hn : n ≠ 0) :
    HasSourceInitialHiddenQuadraticSpectralDiagonalization n r
      (finiteSourceCovarianceResolventQuadraticMatrix T S mu hmu) :=
  sourceInitialHiddenQuadraticPSDMatrixSpectralDiagonalization
    (finiteSourceCovarianceResolventQuadraticMatrix T S mu hmu)
    (posSemidef_finiteSourceCovarianceResolventQuadraticMatrix T S hmu) hn

/-- The concrete spectral eigenvalue sum is the ordinary trace of its
finite-source covariance-resolvent quadratic matrix. -/
theorem finiteSourceCovarianceResolventQuadraticSpectral_eigenvalue_sum_eq_trace
    {n r : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T S : InitialAmplitudeEuclideanSpace n →L[ℝ] H)
    (mu : ℝ) (hmu : 0 < mu) (hn : n ≠ 0) :
    (∑ i,
      (finiteSourceCovarianceResolventQuadraticSpectralDiagonalization (r := r)
        T S mu hmu hn).eigenvalue i) =
      (finiteSourceCovarianceResolventQuadraticMatrix T S mu hmu).trace := by
  simpa only [finiteSourceCovarianceResolventQuadraticSpectralDiagonalization] using
    sourceInitialHiddenQuadraticPSDMatrixSpectralDiagonalization_eigenvalue_sum_eq_trace
      (finiteSourceCovarianceResolventQuadraticMatrix T S mu hmu)
      (posSemidef_finiteSourceCovarianceResolventQuadraticMatrix T S hmu) hn

/-- A nonnegative spectral coordinate is bounded by every trace upper bound
for its finite-source covariance-resolvent quadratic matrix. -/
theorem finiteSourceCovarianceResolventQuadraticSpectral_eigenvalue_le_traceBound
    {n r : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T S : InitialAmplitudeEuclideanSpace n →L[ℝ] H)
    (mu : ℝ) (hmu : 0 < mu) (hn : n ≠ 0) (traceBound : ℝ)
    (htraceBound :
      (finiteSourceCovarianceResolventQuadraticMatrix T S mu hmu).trace ≤ traceBound)
    (k : Fin n) :
    (finiteSourceCovarianceResolventQuadraticSpectralDiagonalization (r := r) T S mu hmu hn).eigenvalue k ≤ traceBound := by
  let spectral := finiteSourceCovarianceResolventQuadraticSpectralDiagonalization (r := r) T S mu hmu hn
  change spectral.eigenvalue k ≤ traceBound
  have hnonneg (i : Fin n) : 0 ≤ spectral.eigenvalue i := spectral.eigenvalue_nonneg i
  have hsum : (∑ i, spectral.eigenvalue i) =
      (finiteSourceCovarianceResolventQuadraticMatrix T S mu hmu).trace := by
    simpa only [spectral] using
      finiteSourceCovarianceResolventQuadraticSpectral_eigenvalue_sum_eq_trace T S mu hmu hn
  calc
    spectral.eigenvalue k ≤ ∑ i, spectral.eigenvalue i :=
      Finset.single_le_sum (fun i _ ↦ hnonneg i) (Finset.mem_univ k)
    _ = (finiteSourceCovarianceResolventQuadraticMatrix T S mu hmu).trace := hsum
    _ ≤ traceBound := htraceBound

/-- A direct quadratic-form estimate gives the corresponding largest-mode
bound for the concrete finite-source covariance-resolvent matrix. -/
theorem finiteSourceCovarianceResolventQuadraticSpectral_eigenvalue_le_of_energy_bound
    {n r : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T S : InitialAmplitudeEuclideanSpace n →L[ℝ] H)
    (mu : ℝ) (hmu : 0 < mu) (hn : n ≠ 0) (bound : ℝ)
    (henergy : ∀ x : InitialAmplitudeEuclideanSpace n,
      inner ℝ (finiteRankCovarianceResolvent T mu hmu (S x)) (S x) ≤
        bound * ‖x‖ ^ 2)
    (k : Fin n) :
    (finiteSourceCovarianceResolventQuadraticSpectralDiagonalization (r := r)
      T S mu hmu hn).eigenvalue k ≤ bound := by
  let Q := finiteSourceCovarianceResolventQuadraticMatrix T S mu hmu
  let spectral := finiteSourceCovarianceResolventQuadraticSpectralDiagonalization
    (r := r) T S mu hmu hn
  apply spectral.eigenvalue_le_of_quadratic_bound
  intro x
  rw [show sourceInitialHiddenQuadraticMatrixForm Q x =
      inner ℝ (finiteRankCovarianceResolvent T mu hmu (S x)) (S x) by
        simpa only [Q] using
          sourceInitialHiddenQuadraticMatrixForm_finiteSourceCovarianceResolventQuadraticMatrix
            T S hmu x]
  exact henergy x

/-- If the source projection is contractive, a covariance operator-norm
bound controls every spectral coordinate of the projected
covariance-resolvent quadratic by `covarianceBound / mu`. -/
theorem finiteSourceCovarianceResolventQuadraticSpectral_eigenvalue_le_covarianceBound_div
    {n r : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : InitialAmplitudeEuclideanSpace n →L[ℝ] H)
    (P : InitialAmplitudeEuclideanSpace n →L[ℝ] InitialAmplitudeEuclideanSpace n)
    {mu : ℝ} (hmu : 0 < mu) (hn : n ≠ 0) (covarianceBound : ℝ)
    (hcovariance : ‖T.comp (ContinuousLinearMap.adjoint T)‖ ≤ covarianceBound)
    (hP : ∀ x, ‖P x‖ ≤ ‖x‖)
    (k : Fin n) :
    (finiteSourceCovarianceResolventQuadraticSpectralDiagonalization (r := r)
      T (T.comp P) mu hmu hn).eigenvalue k ≤ covarianceBound / mu := by
  have hT_sq : ‖T‖ ^ 2 ≤ covarianceBound := by
    have hnorm := ContinuousLinearMap.norm_adjoint_comp_self
      (ContinuousLinearMap.adjoint T)
    rw [ContinuousLinearMap.adjoint_adjoint] at hnorm
    have hnorm' : ‖T.comp (ContinuousLinearMap.adjoint T)‖ = ‖T‖ ^ 2 := by
      simpa only [LinearIsometryEquiv.norm_map, pow_two] using hnorm
    rw [← hnorm']
    exact hcovariance
  apply finiteSourceCovarianceResolventQuadraticSpectral_eigenvalue_le_of_energy_bound
    T (T.comp P) mu hmu hn (covarianceBound / mu)
  intro x
  have hresolvent := finiteRankCovarianceResolvent_quadratic_le_norm_sq
    T hmu ((T.comp P) x)
  have hTx : ‖(T.comp P) x‖ ≤ ‖T‖ * ‖x‖ := by
    calc
      ‖(T.comp P) x‖ = ‖T (P x)‖ := rfl
      _ ≤ ‖T‖ * ‖P x‖ := T.le_opNorm _
      _ ≤ ‖T‖ * ‖x‖ := mul_le_mul_of_nonneg_left (hP x) (norm_nonneg T)
  have hTx_sq : ‖(T.comp P) x‖ ^ 2 ≤ covarianceBound * ‖x‖ ^ 2 := by
    have hsquare : ‖(T.comp P) x‖ ^ 2 ≤ (‖T‖ * ‖x‖) ^ 2 := by
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg T) (norm_nonneg x))).mpr hTx
    calc
      ‖(T.comp P) x‖ ^ 2 ≤ (‖T‖ * ‖x‖) ^ 2 := hsquare
      _ = ‖T‖ ^ 2 * ‖x‖ ^ 2 := by ring
      _ ≤ covarianceBound * ‖x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hT_sq (sq_nonneg _)
  calc
    inner ℝ (finiteRankCovarianceResolvent T mu hmu ((T.comp P) x)) ((T.comp P) x) ≤
        ‖(T.comp P) x‖ ^ 2 / mu := by
      apply (le_div_iff₀ hmu).mpr
      simpa only [mul_comm] using hresolvent
    _ ≤ (covarianceBound * ‖x‖ ^ 2) / mu :=
      div_le_div_of_nonneg_right hTx_sq hmu.le
    _ = covarianceBound / mu * ‖x‖ ^ 2 := by ring

/-- The source covariance-resolvent quadratic is a contraction whenever its
source map is obtained by composing the covariance map with a contraction.
This sharper spectral-radius bound is independent of the ridge scale. -/
theorem finiteSourceCovarianceResolventQuadraticSpectral_eigenvalue_le_one_of_source_contraction
    {n r : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (T : InitialAmplitudeEuclideanSpace n →L[ℝ] H)
    (P : InitialAmplitudeEuclideanSpace n →L[ℝ] InitialAmplitudeEuclideanSpace n)
    {mu : ℝ} (hmu : 0 < mu) (hn : n ≠ 0)
    (hP : ∀ x, ‖P x‖ ≤ ‖x‖) (k : Fin n) :
    (finiteSourceCovarianceResolventQuadraticSpectralDiagonalization (r := r)
      T (T.comp P) mu hmu hn).eigenvalue k ≤ 1 := by
  apply finiteSourceCovarianceResolventQuadraticSpectral_eigenvalue_le_of_energy_bound
    T (T.comp P) mu hmu hn 1
  intro x
  let v := P x
  let u := finiteRankGramResolvent T mu hmu v
  have hshift : finiteRankGramShift T mu u = v := by
    simpa only [u] using finiteRankGramResolvent_apply T hmu v
  have hpositive : 0 ≤ inner ℝ u v := by
    simpa only [u] using finiteRankGramResolvent_quadratic_nonneg T hmu v
  have hdecompose : ContinuousLinearMap.adjoint T (T u) = v - mu • u := by
    apply eq_sub_iff_add_eq.mpr
    simpa only [finiteRankGramShift, ContinuousLinearMap.comp_apply, add_apply,
      smul_apply, ContinuousLinearMap.id_apply] using hshift
  have hnorm : ‖v‖ ^ 2 ≤ ‖x‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hP x)
  change inner ℝ (finiteRankCovarianceResolvent T mu hmu (T (P x)))
      (T (P x)) ≤ 1 * ‖x‖ ^ 2
  rw [← finiteRankGramResolvent_apply_intertwines_covarianceResolvent T hmu (P x)]
  change inner ℝ (T u) (T v) ≤ 1 * ‖x‖ ^ 2
  calc
    inner ℝ (T u) (T v) = inner ℝ (ContinuousLinearMap.adjoint T (T u)) v :=
      (ContinuousLinearMap.adjoint_inner_left T v (T u)).symm
    _ = inner ℝ (v - mu • u) v := by rw [hdecompose]
    _ = ‖v‖ ^ 2 - mu * inner ℝ u v := by
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    _ ≤ ‖v‖ ^ 2 := sub_le_self _ (mul_nonneg hmu.le hpositive)
    _ ≤ ‖x‖ ^ 2 := hnorm
    _ = 1 * ‖x‖ ^ 2 := by ring

/-- A scalar trace half-domain gives the coordinatewise Chernoff half-domain
for every finite-source covariance-resolvent spectral coordinate. -/
theorem finiteSourceCovarianceResolventQuadraticSpectral_half_domain_of_traceBound
    {n r : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T S : InitialAmplitudeEuclideanSpace n →L[ℝ] H)
    (mu : ℝ) (hmu : 0 < mu) (hn : n ≠ 0) (c traceBound : ℝ) (hc : 0 ≤ c)
    (htraceBound :
      (finiteSourceCovarianceResolventQuadraticMatrix T S mu hmu).trace ≤ traceBound)
    (htraceHalf : c * traceBound / 3 ≤ 1 / 2) (k : Fin n) :
    0 ≤ c *
        (finiteSourceCovarianceResolventQuadraticSpectralDiagonalization (r := r) T S mu hmu hn).eigenvalue k *
        (1 / 3 : ℝ) ∧
      c *
          (finiteSourceCovarianceResolventQuadraticSpectralDiagonalization (r := r) T S mu hmu hn).eigenvalue k *
          (1 / 3 : ℝ) ≤
        1 / 2 := by
  let spectral := finiteSourceCovarianceResolventQuadraticSpectralDiagonalization (r := r) T S mu hmu hn
  have heigen_nonneg : 0 ≤ spectral.eigenvalue k := spectral.eigenvalue_nonneg k
  have heigen_le : spectral.eigenvalue k ≤ traceBound := by
    simpa only [spectral] using
      finiteSourceCovarianceResolventQuadraticSpectral_eigenvalue_le_traceBound
        T S mu hmu hn traceBound htraceBound k
  constructor
  · exact mul_nonneg (mul_nonneg hc heigen_nonneg) (by norm_num)
  · calc
      c * spectral.eigenvalue k * (1 / 3 : ℝ) =
          (c * spectral.eigenvalue k) * (1 / 3 : ℝ) := by ring
      _ ≤ (c * traceBound) * (1 / 3 : ℝ) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left heigen_le hc) (by norm_num)
      _ = c * traceBound / 3 := by ring
      _ ≤ 1 / 2 := htraceHalf

/-- The exact Gaussian Chernoff tail for the covariance-resolvent energy of
two fixed finite source maps.  Conditional use still requires a measurable
frozen-high specialization and a kernel-transport argument. -/
theorem measureReal_finiteSourceCovarianceResolventEnergy_ge_chernoff
    {n r : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T S : InitialAmplitudeEuclideanSpace n →L[ℝ] H)
    {mu : ℝ} (hmu : 0 < mu) (threshold c : ℝ) (hn : n ≠ 0) (hc : 0 ≤ c)
    (hcv : ∀ k, c *
      (finiteSourceCovarianceResolventQuadraticSpectralDiagonalization (r := r)
        T S mu hmu hn).eigenvalue k * (1 / 3 : ℝ) < 1) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      {z | threshold ≤ inner ℝ
        (finiteRankCovarianceResolvent T mu hmu
          (S (initializationStandardizedOutputAmplitudeEuclideanVector n r z)))
        (S (initializationStandardizedOutputAmplitudeEuclideanVector n r z))} ≤
      Real.exp (-(c * threshold / 2)) *
        ∏ k, (Real.sqrt (1 - c *
          (finiteSourceCovarianceResolventQuadraticSpectralDiagonalization (r := r)
            T S mu hmu hn).eigenvalue k * (1 / 3 : ℝ)))⁻¹ := by
  let P : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let xi : (InitializationCoordinate n r → ℝ) → InitialAmplitudeEuclideanSpace n :=
    initializationStandardizedOutputAmplitudeEuclideanVector n r
  let Q := finiteSourceCovarianceResolventQuadraticMatrix T S mu hmu
  let spectral := finiteSourceCovarianceResolventQuadraticSpectralDiagonalization (r := r) T S mu hmu hn
  let energy : InitialAmplitudeEuclideanSpace n → ℝ := fun x ↦
    inner ℝ (finiteRankCovarianceResolvent T mu hmu (S x)) (S x)
  have henergy_nonneg (x : InitialAmplitudeEuclideanSpace n) : 0 ≤ energy x := by
    exact finiteRankCovarianceResolvent_quadratic_nonneg T hmu (S x)
  have hmajorant (x : InitialAmplitudeEuclideanSpace n) :
      ‖energy x‖ ≤ sourceInitialHiddenQuadraticMatrixForm Q x := by
    rw [Real.norm_eq_abs, abs_of_nonneg (henergy_nonneg x)]
    exact le_of_eq
      (sourceInitialHiddenQuadraticMatrixForm_finiteSourceCovarianceResolventQuadraticMatrix
        T S hmu x).symm
  have hcv' : ∀ k, c * spectral.eigenvalue k * (1 / 3 : ℝ) < 1 := by
    simpa only [spectral] using hcv
  have hevent :
      {z | threshold ≤ ‖energy (xi z)‖} = {z | threshold ≤ energy (xi z)} := by
    ext z
    change (threshold ≤ ‖energy (xi z)‖) ↔ (threshold ≤ energy (xi z))
    rw [Real.norm_eq_abs, abs_of_nonneg (henergy_nonneg (xi z))]
  change P.real {z | threshold ≤ energy (xi z)} ≤ _
  calc
    P.real {z | threshold ≤ energy (xi z)} = P.real {z | threshold ≤ ‖energy (xi z)‖} := by
      rw [hevent]
    _ ≤ Real.exp (-(c * threshold / 2)) *
        ∏ k, (Real.sqrt (1 - c * spectral.eigenvalue k * (1 / 3 : ℝ)))⁻¹ := by
      exact measureReal_norm_quadraticGaussianImage_ge_chernoff_of_spectralDiagonalization
        Q spectral energy threshold c hn hc hmajorant hcv'
    _ = Real.exp (-(c * threshold / 2)) *
        ∏ k, (Real.sqrt (1 - c *
          (finiteSourceCovarianceResolventQuadraticSpectralDiagonalization (r := r)
            T S mu hmu hn).eigenvalue k * (1 / 3 : ℝ)))⁻¹ := by
      rfl

/-- The fixed-source covariance-resolvent energy has a width-independent
Chernoff tail whenever its finite matrix has a scalar trace half-domain. -/
theorem measureReal_finiteSourceCovarianceResolventEnergy_ge_exp_trace_of_half_domain
    {n r : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T S : InitialAmplitudeEuclideanSpace n →L[ℝ] H)
    {mu : ℝ} (hmu : 0 < mu) (threshold c traceBound : ℝ) (hn : n ≠ 0) (hc : 0 ≤ c)
    (htraceBound :
      (finiteSourceCovarianceResolventQuadraticMatrix T S mu hmu).trace ≤ traceBound)
    (htraceHalf : c * traceBound / 3 ≤ 1 / 2) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      {z | threshold ≤ inner ℝ
        (finiteRankCovarianceResolvent T mu hmu
          (S (initializationStandardizedOutputAmplitudeEuclideanVector n r z)))
        (S (initializationStandardizedOutputAmplitudeEuclideanVector n r z))} ≤
      Real.exp (-(c * threshold / 2) + c * traceBound / 3) := by
  let spectral := finiteSourceCovarianceResolventQuadraticSpectralDiagonalization (r := r) T S mu hmu hn
  have hdomain (k : Fin n) :
      0 ≤ c * spectral.eigenvalue k * (1 / 3 : ℝ) ∧
        c * spectral.eigenvalue k * (1 / 3 : ℝ) ≤ 1 / 2 := by
    simpa only [spectral] using
      finiteSourceCovarianceResolventQuadraticSpectral_half_domain_of_traceBound
        T S mu hmu hn c traceBound hc htraceBound htraceHalf k
  have hcv (k : Fin n) : c * spectral.eigenvalue k * (1 / 3 : ℝ) < 1 :=
    (hdomain k).2.trans_lt (by norm_num)
  have hsum : (∑ k, spectral.eigenvalue k) ≤ traceBound := by
    rw [show (∑ k, spectral.eigenvalue k) =
        (finiteSourceCovarianceResolventQuadraticMatrix T S mu hmu).trace by
          simpa only [spectral] using
            finiteSourceCovarianceResolventQuadraticSpectral_eigenvalue_sum_eq_trace
              T S mu hmu hn]
    exact htraceBound
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        {z | threshold ≤ inner ℝ
          (finiteRankCovarianceResolvent T mu hmu
            (S (initializationStandardizedOutputAmplitudeEuclideanVector n r z)))
          (S (initializationStandardizedOutputAmplitudeEuclideanVector n r z))} ≤
        Real.exp (-(c * threshold / 2)) *
          ∏ k, (Real.sqrt (1 - c * spectral.eigenvalue k * (1 / 3 : ℝ)))⁻¹ := by
            simpa only [spectral] using
              measureReal_finiteSourceCovarianceResolventEnergy_ge_chernoff
                T S hmu threshold c hn hc hcv
    _ = sourceInitialHiddenQuadraticSpectralChernoffTail spectral threshold c := rfl
    _ ≤ Real.exp (-(c * threshold / 2) + c * traceBound / 3) :=
      sourceInitialHiddenQuadraticSpectralChernoffTail_le_exp_trace_of_half_domain
        (finiteSourceCovarianceResolventQuadraticMatrix T S mu hmu)
        spectral threshold c traceBound hc hdomain hsum

/-- The concentration form of the finite-source Gaussian quadratic tail.
The largest eigenvalue and trace are deliberately bounded separately: the
former determines the admissible Chernoff parameter, while the latter
controls the mean-size term in the exponent. -/
theorem measureReal_finiteSourceCovarianceResolventEnergy_ge_exp_trace_of_eigenvalueBound
    {n r : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T S : InitialAmplitudeEuclideanSpace n →L[ℝ] H)
    {mu : ℝ} (hmu : 0 < mu) (threshold c eigenvalueBound traceBound : ℝ)
    (hn : n ≠ 0) (hc : 0 ≤ c)
    (heigenvalue : ∀ k,
      (finiteSourceCovarianceResolventQuadraticSpectralDiagonalization (r := r)
        T S mu hmu hn).eigenvalue k ≤ eigenvalueBound)
    (hhalf : c * eigenvalueBound / 3 ≤ 1 / 2)
    (htraceBound :
      (finiteSourceCovarianceResolventQuadraticMatrix T S mu hmu).trace ≤ traceBound) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      {z | threshold ≤ inner ℝ
        (finiteRankCovarianceResolvent T mu hmu
          (S (initializationStandardizedOutputAmplitudeEuclideanVector n r z)))
        (S (initializationStandardizedOutputAmplitudeEuclideanVector n r z))} ≤
      Real.exp (-(c * threshold / 2) + c * traceBound / 3) := by
  let spectral := finiteSourceCovarianceResolventQuadraticSpectralDiagonalization
    (r := r) T S mu hmu hn
  have hcv (k : Fin n) : c * spectral.eigenvalue k * (1 / 3 : ℝ) < 1 := by
    have hk_nonneg : 0 ≤ spectral.eigenvalue k := spectral.eigenvalue_nonneg k
    have hk_half : c * spectral.eigenvalue k * (1 / 3 : ℝ) ≤ 1 / 2 := by
      calc
        c * spectral.eigenvalue k * (1 / 3 : ℝ) ≤
            c * eigenvalueBound * (1 / 3 : ℝ) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (heigenvalue k) hc) (by norm_num)
        _ = c * eigenvalueBound / 3 := by ring
        _ ≤ 1 / 2 := hhalf
    exact hk_half.trans_lt (by norm_num)
  have hsum : (∑ k, spectral.eigenvalue k) ≤ traceBound := by
    rw [show (∑ k, spectral.eigenvalue k) =
        (finiteSourceCovarianceResolventQuadraticMatrix T S mu hmu).trace by
          simpa only [spectral] using
            finiteSourceCovarianceResolventQuadraticSpectral_eigenvalue_sum_eq_trace
              T S mu hmu hn]
    exact htraceBound
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        {z | threshold ≤ inner ℝ
          (finiteRankCovarianceResolvent T mu hmu
            (S (initializationStandardizedOutputAmplitudeEuclideanVector n r z)))
          (S (initializationStandardizedOutputAmplitudeEuclideanVector n r z))} ≤
        sourceInitialHiddenQuadraticSpectralChernoffTail spectral threshold c := by
      change _ ≤ Real.exp (-(c * threshold / 2)) *
        ∏ k, (Real.sqrt (1 - c *
          (finiteSourceCovarianceResolventQuadraticSpectralDiagonalization (r := r)
            T S mu hmu hn).eigenvalue k * (1 / 3 : ℝ)))⁻¹
      exact
        measureReal_finiteSourceCovarianceResolventEnergy_ge_chernoff
          T S hmu threshold c hn hc hcv
    _ ≤ Real.exp (-(c * threshold / 2) + c * traceBound / 3) :=
      sourceInitialHiddenQuadraticSpectralChernoffTail_le_exp_trace_of_eigenvalueBound
        (finiteSourceCovarianceResolventQuadraticMatrix T S mu hmu)
        spectral threshold c eigenvalueBound traceBound hc heigenvalue hhalf hsum

/-- Sharp eighth-domain version of the finite-source concentration theorem.
It retains enough of the Gaussian log-determinant constant for a norm radius
strictly above the trace scale, as required at the first post-kick entry. -/
theorem measureReal_finiteSourceCovarianceResolventEnergy_ge_exp_trace_of_eigenvalueBound_eighth
    {n r : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T S : InitialAmplitudeEuclideanSpace n →L[ℝ] H)
    {mu : ℝ} (hmu : 0 < mu) (threshold c eigenvalueBound traceBound : ℝ)
    (hn : n ≠ 0) (hc : 0 ≤ c)
    (heigenvalue : ∀ k,
      (finiteSourceCovarianceResolventQuadraticSpectralDiagonalization (r := r)
        T S mu hmu hn).eigenvalue k ≤ eigenvalueBound)
    (heighth : c * eigenvalueBound / 3 ≤ 1 / 8)
    (htraceBound :
      (finiteSourceCovarianceResolventQuadraticMatrix T S mu hmu).trace ≤ traceBound) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      {z | threshold ≤ inner ℝ
        (finiteRankCovarianceResolvent T mu hmu
          (S (initializationStandardizedOutputAmplitudeEuclideanVector n r z)))
        (S (initializationStandardizedOutputAmplitudeEuclideanVector n r z))} ≤
      Real.exp (-(c * threshold / 2) + (4 / 21 : ℝ) * c * traceBound) := by
  let spectral := finiteSourceCovarianceResolventQuadraticSpectralDiagonalization
    (r := r) T S mu hmu hn
  have hcv (k : Fin n) : c * spectral.eigenvalue k * (1 / 3 : ℝ) < 1 := by
    have hk : c * spectral.eigenvalue k * (1 / 3 : ℝ) ≤ 1 / 8 := by
      calc
        c * spectral.eigenvalue k * (1 / 3 : ℝ) ≤
            c * eigenvalueBound * (1 / 3 : ℝ) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (heigenvalue k) hc) (by norm_num)
        _ = c * eigenvalueBound / 3 := by ring
        _ ≤ 1 / 8 := heighth
    exact hk.trans_lt (by norm_num)
  have hsum : (∑ k, spectral.eigenvalue k) ≤ traceBound := by
    rw [show (∑ k, spectral.eigenvalue k) =
        (finiteSourceCovarianceResolventQuadraticMatrix T S mu hmu).trace by
          simpa only [spectral] using
            finiteSourceCovarianceResolventQuadraticSpectral_eigenvalue_sum_eq_trace
              T S mu hmu hn]
    exact htraceBound
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        {z | threshold ≤ inner ℝ
          (finiteRankCovarianceResolvent T mu hmu
            (S (initializationStandardizedOutputAmplitudeEuclideanVector n r z)))
          (S (initializationStandardizedOutputAmplitudeEuclideanVector n r z))} ≤
        sourceInitialHiddenQuadraticSpectralChernoffTail spectral threshold c := by
      change _ ≤ Real.exp (-(c * threshold / 2)) *
        ∏ k, (Real.sqrt (1 - c *
          (finiteSourceCovarianceResolventQuadraticSpectralDiagonalization (r := r)
            T S mu hmu hn).eigenvalue k * (1 / 3 : ℝ)))⁻¹
      exact measureReal_finiteSourceCovarianceResolventEnergy_ge_chernoff
        T S hmu threshold c hn hc hcv
    _ ≤ Real.exp (-(c * threshold / 2) + (4 / 21 : ℝ) * c * traceBound) :=
      sourceInitialHiddenQuadraticSpectralChernoffTail_le_exp_trace_of_eigenvalueBound_eighth
        (finiteSourceCovarianceResolventQuadraticMatrix T S mu hmu)
        spectral threshold c eigenvalueBound traceBound hc heigenvalue heighth hsum

/-- The concrete spectral eigenvalue sum of the reference-source ridge
quadratic is exactly its finite-source effective dimension. -/
theorem finiteSourceCovarianceResolventQuadraticSpectral_eigenvalue_sum_eq_effectiveDimension
    {n r : ℕ} (T : InitialAmplitudeEuclideanSpace n →L[ℝ]
      Lp ℝ 2 normalizedIntervalMeasure)
    {mu : ℝ} (hmu : 0 < mu) (hn : n ≠ 0) :
    (∑ i,
      (finiteSourceCovarianceResolventQuadraticSpectralDiagonalization
        (r := r) T T mu hmu hn).eigenvalue i) = finiteSourceRidgeEffectiveDimension T mu hmu := by
  calc
    (∑ i,
      (finiteSourceCovarianceResolventQuadraticSpectralDiagonalization
        (r := r) T T mu hmu hn).eigenvalue i) =
        (finiteSourceCovarianceResolventQuadraticMatrix T T mu hmu).trace :=
      finiteSourceCovarianceResolventQuadraticSpectral_eigenvalue_sum_eq_trace
        (r := r) T T mu hmu hn
    _ = finiteSourceRidgeEffectiveDimension T mu hmu :=
      finiteSourceCovarianceResolventQuadraticMatrix_trace_eq_effectiveDimension T hmu

/-- The smooth spectral multiplier for a finite-rank self-adjoint operator.
It acts by `chi (κ / mu)` on the finite-dimensional range and by `chi 0` on
the orthogonal complement, which is the kernel of the operator.  This is the
finite-rank spectral-calculus scaffold for TeX Proposition
`prop: readable adaptive field`; it deliberately does not identify `chi` with
the rational `positiveRidgeLowFilter`. -/
noncomputable def finiteRangeSmoothSpectralMultiplier
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (K : H →L[ℝ] H) [FiniteDimensional ℝ K.toLinearMap.range]
    (hself : IsSelfAdjoint K) (chi : ℝ → ℝ) (mu : ℝ) (f : H) : H := by
  let U := K.toLinearMap.range
  let hU : ∀ x ∈ U, K.toLinearMap x ∈ U := by
    intro x hx
    exact LinearMap.mem_range_self K.toLinearMap x
  let hKU := hself.isSymmetric.restrict_invariant hU
  let b := hKU.eigenvectorBasis rfl
  let kappa := hKU.eigenvalues rfl
  exact (U.subtypeL (finiteSpectralCutoff b (fun i ↦ chi (kappa i / mu))
      (U.orthogonalProjectionOnto f))) + chi 0 • Uᗮ.starProjection f

/-- Continuous-linear-map form of the finite-rank smooth spectral multiplier.
This is the reusable operator interface needed by the exact fixed-filter
recurrence in TeX Lemmas `lem: Plow e_m` and `lem: decay ii`. -/
noncomputable def finiteRangeSmoothSpectralMultiplierCLM
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (K : H →L[ℝ] H) [FiniteDimensional ℝ K.toLinearMap.range]
    (hself : IsSelfAdjoint K) (chi : ℝ → ℝ) (mu : ℝ) : H →L[ℝ] H := by
  let U := K.toLinearMap.range
  let hU : ∀ x ∈ U, K.toLinearMap x ∈ U := by
    intro x hx
    exact LinearMap.mem_range_self K.toLinearMap x
  let hKU := hself.isSymmetric.restrict_invariant hU
  let b := hKU.eigenvectorBasis rfl
  let kappa := hKU.eigenvalues rfl
  let P : U →L[ℝ] U :=
    ∑ i, (innerSL ℝ (b i)).smulRight ((chi (kappa i / mu)) • b i)
  exact U.subtypeL.comp (P.comp U.orthogonalProjectionOnto) +
    chi 0 • Uᗮ.starProjection

/-- The bundled multiplier has the pointwise action used by the finite-rank
spectral estimates above. -/
theorem finiteRangeSmoothSpectralMultiplierCLM_apply
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (K : H →L[ℝ] H) [FiniteDimensional ℝ K.toLinearMap.range]
    (hself : IsSelfAdjoint K) (chi : ℝ → ℝ) (mu : ℝ) (f : H) :
    finiteRangeSmoothSpectralMultiplierCLM K hself chi mu f =
      finiteRangeSmoothSpectralMultiplier K hself chi mu f := by
  let U := K.toLinearMap.range
  let hU : ∀ x ∈ U, K.toLinearMap x ∈ U := by
    intro x hx
    exact LinearMap.mem_range_self K.toLinearMap x
  let hKU := hself.isSymmetric.restrict_invariant hU
  let b := hKU.eigenvectorBasis rfl
  let kappa := hKU.eigenvalues rfl
  have hP (x : U) :
      (∑ i, (innerSL ℝ (b i)).smulRight ((chi (kappa i / mu)) • b i)) x =
        finiteSpectralCutoff b (fun i ↦ chi (kappa i / mu)) x := by
    simp only [sum_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
    change (∑ i, inner ℝ (b i) x • ((chi (kappa i / mu)) • b i)) = _
    simp only [finiteSpectralCutoff]
    apply Finset.sum_congr rfl
    intro i hi
    rw [smul_smul]
    exact congrArg (fun a : ℝ => a • b i) (by ring)
  change U.subtypeL
      ((∑ i, (innerSL ℝ (b i)).smulRight ((chi (kappa i / mu)) • b i))
        (U.orthogonalProjectionOnto f)) + chi 0 • Uᗮ.starProjection f =
    U.subtypeL (finiteSpectralCutoff b (fun i ↦ chi (kappa i / mu))
      (U.orthogonalProjectionOnto f)) + chi 0 • Uᗮ.starProjection f
  rw [hP]

/-- A smooth cutoff taking values in `[0,1]` defines a contraction on the
ambient Hilbert space; the orthogonal-complement action is the identity. -/
theorem finiteRangeSmoothSpectralMultiplierCLM_opNorm_le_one
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (K : H →L[ℝ] H) [FiniteDimensional ℝ K.toLinearMap.range]
    (hself : IsSelfAdjoint K)
    (hpositive : ∀ x : H, 0 ≤ inner ℝ (K x) x)
    (chi : ℝ → ℝ) (hchi_zero : chi 0 = 1)
    (hchi_range : ∀ t : ℝ, 0 ≤ t → 0 ≤ chi t ∧ chi t ≤ 1)
    {mu : ℝ} (hmu : 0 < mu) :
    ‖finiteRangeSmoothSpectralMultiplierCLM K hself chi mu‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro f
  let U := K.toLinearMap.range
  let hU : ∀ x ∈ U, K.toLinearMap x ∈ U := by
    intro x hx
    exact LinearMap.mem_range_self K.toLinearMap x
  let hKU := hself.isSymmetric.restrict_invariant hU
  let b := hKU.eigenvectorBasis rfl
  let kappa := hKU.eigenvalues rfl
  have heigenU (i : Fin (Module.finrank ℝ U)) :
      (K.toLinearMap.restrict hU) (b i) = kappa i • b i :=
    hKU.apply_eigenvectorBasis rfl i
  have hkappa (i : Fin (Module.finrank ℝ U)) : 0 ≤ kappa i := by
    have heigen : K (b i : H) = kappa i • (b i : H) :=
      congrArg Subtype.val (heigenU i)
    have hnonneg := hpositive (b i : H)
    rw [heigen, real_inner_smul_left, real_inner_self_eq_norm_sq] at hnonneg
    have hnorm : ‖(b i : H)‖ = 1 := by
      simpa only [Submodule.norm_coe] using b.orthonormal.norm_eq_one i
    simpa [hnorm] using hnonneg
  have hcutoff (x : U) :
      ‖finiteSpectralCutoff b (fun i ↦ chi (kappa i / mu)) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have hcoeff (i : Fin (Module.finrank ℝ U)) :
        (chi (kappa i / mu)) ^ 2 ≤ 1 := by
      have hratio : 0 ≤ kappa i / mu := div_nonneg (hkappa i) hmu.le
      have hargs := hchi_range _ hratio
      nlinarith [sq_nonneg (chi (kappa i / mu) - 1)]
    have hfinite := finiteSpectralCutoff_sq_norm_le_resolvent_quadratic
      b (0 : U →L[ℝ] U) (1 : U →L[ℝ] U)
      (fun i ↦ chi (kappa i / mu)) (fun _ ↦ 0) (mu := (1 : ℝ)) (C := (1 : ℝ)) x
      (by intro y; simp) (by norm_num) (by intro y; simp)
      (by intro i; simp) (by intro i; norm_num)
      (by intro i; simpa using hcoeff i)
    simpa [real_inner_self_eq_norm_sq] using hfinite
  have hleft :
      ‖U.subtypeL (finiteSpectralCutoff b (fun i ↦ chi (kappa i / mu))
          (U.orthogonalProjectionOnto f))‖ ^ 2 ≤
        ‖U.orthogonalProjectionOnto f‖ ^ 2 := by
    change ‖finiteSpectralCutoff b (fun i ↦ chi (kappa i / mu))
      (U.orthogonalProjectionOnto f)‖ ^ 2 ≤ _
    exact hcutoff (U.orthogonalProjectionOnto f)
  have hright :
      ‖chi 0 • Uᗮ.starProjection f‖ ^ 2 ≤ ‖Uᗮ.starProjection f‖ ^ 2 := by
    rw [hchi_zero]
    simp
  have hleft_mem :
      U.subtypeL (finiteSpectralCutoff b (fun i ↦ chi (kappa i / mu))
        (U.orthogonalProjectionOnto f)) ∈ U := by
    simp
  have hright_mem : chi 0 • Uᗮ.starProjection f ∈ Uᗮ :=
    Submodule.smul_mem _ _ (Submodule.starProjection_apply_mem _ _)
  have horth : inner ℝ
      (U.subtypeL (finiteSpectralCutoff b (fun i ↦ chi (kappa i / mu))
        (U.orthogonalProjectionOnto f))) (chi 0 • Uᗮ.starProjection f) = 0 :=
    (U.mem_orthogonal _).mp hright_mem _ hleft_mem
  have hfilter : finiteRangeSmoothSpectralMultiplier K hself chi mu f =
      U.subtypeL (finiteSpectralCutoff b (fun i ↦ chi (kappa i / mu))
        (U.orthogonalProjectionOnto f)) + chi 0 • Uᗮ.starProjection f := by
    rfl
  have hsq :
      ‖finiteRangeSmoothSpectralMultiplierCLM K hself chi mu f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [finiteRangeSmoothSpectralMultiplierCLM_apply, hfilter]
    simp only [sq]
    rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth]
    calc
      _ ≤ ‖U.orthogonalProjectionOnto f‖ * ‖U.orthogonalProjectionOnto f‖ +
          ‖Uᗮ.starProjection f‖ * ‖Uᗮ.starProjection f‖ := by
        simpa only [sq] using add_le_add hleft hright
      _ = ‖f‖ * ‖f‖ := by
        simpa only [sq, Submodule.starProjection_apply, Submodule.norm_coe] using
          (U.norm_sq_eq_add_norm_sq_starProjection f).symm
  have hnorm :
      ‖finiteRangeSmoothSpectralMultiplierCLM K hself chi mu f‖ ≤ ‖f‖ := by
    nlinarith [norm_nonneg (finiteRangeSmoothSpectralMultiplierCLM K hself chi mu f),
      norm_nonneg f]
  calc
    ‖finiteRangeSmoothSpectralMultiplierCLM K hself chi mu f‖ ≤ ‖f‖ := hnorm
    _ = 1 * ‖f‖ := by ring

/-- The smooth spectral multiplier commutes with the self-adjoint operator
whose finite-range eigenspaces define it. -/
theorem finiteRangeSmoothSpectralMultiplierCLM_commutes
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (K : H →L[ℝ] H) [FiniteDimensional ℝ K.toLinearMap.range]
    (hself : IsSelfAdjoint K) (chi : ℝ → ℝ) (mu : ℝ) :
    (finiteRangeSmoothSpectralMultiplierCLM K hself chi mu).comp K =
      K.comp (finiteRangeSmoothSpectralMultiplierCLM K hself chi mu) := by
  ext f
  let U := K.toLinearMap.range
  let hU : ∀ x ∈ U, K.toLinearMap x ∈ U := by
    intro x hx
    exact LinearMap.mem_range_self K.toLinearMap x
  let hKU := hself.isSymmetric.restrict_invariant hU
  let b := hKU.eigenvectorBasis rfl
  let kappa := hKU.eigenvalues rfl
  let KU : U →L[ℝ] U := K.restrict hU
  have heigenU (i : Fin (Module.finrank ℝ U)) : KU (b i) = kappa i • b i :=
    hKU.apply_eigenvectorBasis rfl i
  let v : U := U.orthogonalProjectionOnto f
  let q : H := Uᗮ.starProjection f
  have hq : q ∈ Uᗮ := Submodule.starProjection_apply_mem Uᗮ f
  have hKq : K q = 0 := by
    have hker : q ∈ K.toLinearMap.ker := by
      rw [← hself.isSymmetric.orthogonal_range]
      exact hq
    exact LinearMap.mem_ker.mp hker
  have hsplit : f = (v : H) + q := by
    dsimp [v, q]
    simpa only [Submodule.starProjection_apply] using
      (U.starProjection_add_starProjection_orthogonal f).symm
  have hKf : K f = (KU v : H) := by
    rw [hsplit, map_add, hKq, add_zero]
    rfl
  have hprojKf : U.orthogonalProjectionOnto (K f) = KU v := by
    rw [hKf]
    exact U.orthogonalProjectionOnto_mem_subspace_eq_self (KU v)
  have hcompKf : Uᗮ.starProjection (K f) = 0 := by
    rw [hKf]
    exact U.starProjection_orthogonal_apply_eq_zero (KU v).property
  have hfilter (x : H) :
      finiteRangeSmoothSpectralMultiplierCLM K hself chi mu x =
        U.subtypeL (finiteSpectralCutoff b (fun i ↦ chi (kappa i / mu))
          (U.orthogonalProjectionOnto x)) + chi 0 • Uᗮ.starProjection x := by
    rw [finiteRangeSmoothSpectralMultiplierCLM_apply]
    rfl
  have hcoef (i : Fin (Module.finrank ℝ U)) :
      inner ℝ (b i) (KU v) = kappa i * inner ℝ (b i) v := by
    calc
      inner ℝ (b i) (KU v) = inner ℝ (KU (b i)) v := (hKU (b i) v).symm
      _ = inner ℝ (kappa i • b i) v := by rw [heigenU i]
      _ = kappa i * inner ℝ (b i) v := by rw [real_inner_smul_left]
  have hcutComm :
      finiteSpectralCutoff b (fun i ↦ chi (kappa i / mu)) (KU v) =
        KU (finiteSpectralCutoff b (fun i ↦ chi (kappa i / mu)) v) := by
    simp only [finiteSpectralCutoff, map_sum, map_smul, heigenU]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hcoef i, smul_smul]
    exact congrArg (fun a : ℝ => a • b i) (by ring)
  have hfilterF :
      finiteRangeSmoothSpectralMultiplierCLM K hself chi mu f =
        U.subtypeL (finiteSpectralCutoff b (fun i ↦ chi (kappa i / mu)) v) + chi 0 • q := by
    rw [hfilter]
  calc
    finiteRangeSmoothSpectralMultiplierCLM K hself chi mu (K f) =
        U.subtypeL (finiteSpectralCutoff b (fun i ↦ chi (kappa i / mu)) (KU v)) := by
          rw [hfilter, hprojKf, hcompKf]
          simp
    _ = K (finiteRangeSmoothSpectralMultiplierCLM K hself chi mu f) := by
          rw [hfilterF]
          simp only [map_add, map_smul, hKq, smul_zero, add_zero]
          change U.subtypeL (finiteSpectralCutoff b (fun i ↦ chi (kappa i / mu)) (KU v)) =
            U.subtypeL (KU (finiteSpectralCutoff b (fun i ↦ chi (kappa i / mu)) v))
          exact congrArg U.subtypeL hcutComm

/-- On the operator's finite-dimensional range, the smooth spectral
multiplier is exactly its diagonal eigenbasis cutoff. -/
theorem finiteRangeSmoothSpectralMultiplier_apply_range
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (K : H →L[ℝ] H) [FiniteDimensional ℝ K.toLinearMap.range]
    (hself : IsSelfAdjoint K) (chi : ℝ → ℝ) (mu : ℝ)
    (f : K.toLinearMap.range) :
    finiteRangeSmoothSpectralMultiplier K hself chi mu (f : H) =
      K.toLinearMap.range.subtypeL
        (finiteSpectralCutoff
          ((hself.isSymmetric.restrict_invariant (by
            intro x _hx
            exact LinearMap.mem_range_self K.toLinearMap x)).eigenvectorBasis rfl)
          (fun i ↦ chi (
            (hself.isSymmetric.restrict_invariant (by
              intro x _hx
              exact LinearMap.mem_range_self K.toLinearMap x)).eigenvalues rfl i / mu)) f) := by
  simp [finiteRangeSmoothSpectralMultiplier, Submodule.starProjection_orthogonal,
    Submodule.starProjection_eq_self_iff.mpr f.2]

/-- On the kernel, the smooth spectral multiplier is multiplication by its
zero-frequency value, hence the identity when `chi 0 = 1`. -/
theorem finiteRangeSmoothSpectralMultiplier_apply_ker
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (K : H →L[ℝ] H) [FiniteDimensional ℝ K.toLinearMap.range]
    (hself : IsSelfAdjoint K) (chi : ℝ → ℝ) (hchi_zero : chi 0 = 1)
    (mu : ℝ) (f : K.toLinearMap.ker) :
    finiteRangeSmoothSpectralMultiplier K hself chi mu (f : H) = f := by
  have hf : (f : H) ∈ K.toLinearMap.rangeᗮ := by
    rw [hself.isSymmetric.orthogonal_range]
    exact f.2
  have hproj : K.toLinearMap.range.starProjection (f : H) = 0 := by
    simp [Submodule.starProjection_apply,
      Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hf]
  simp [finiteRangeSmoothSpectralMultiplier, finiteSpectralCutoff, hchi_zero,
    Submodule.starProjection_orthogonal, hproj,
    Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hf]

private theorem positiveRidgeShift_injective_of_quadratic_nonneg
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (K : H →L[ℝ] H) (hpositive : ∀ f : H, 0 ≤ inner ℝ (K f) f)
    {mu : ℝ} (hmu : 0 < mu) : Function.Injective (positiveRidgeShift K mu) := by
  intro x y hxy
  change K x + mu • x = K y + mu • y at hxy
  have hzero : K (x - y) + mu • (x - y) = 0 := by
    calc
      K (x - y) + mu • (x - y) = (K x + mu • x) - (K y + mu • y) := by
        rw [map_sub, smul_sub]
        abel
      _ = 0 := sub_eq_zero.mpr hxy
  have hinner : inner ℝ (K (x - y)) (x - y) + mu * ‖x - y‖ ^ 2 = 0 := by
    simpa [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] using
      congrArg (fun z : H ↦ inner ℝ z (x - y)) hzero
  have hnorm_sq : ‖x - y‖ ^ 2 = 0 := by
    nlinarith [hinner, hpositive (x - y), sq_nonneg (‖x - y‖)]
  have hnorm : ‖x - y‖ = 0 := by nlinarith [sq_nonneg (‖x - y‖)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

/-- The manuscript smooth cutoff satisfies the resolvent estimate for any
positive finite-rank self-adjoint operator.  This is the reusable operator
estimate behind equation `readable resolvent domination` in TeX Proposition
`prop: readable adaptive field`; the resulting initialized-field estimate is
then consumed by the entry package, in particular its low-residual bound.

Only the two scalar cutoff facts actually used here are assumptions:
`chi 0 = 1` for the kernel and `chi t ^ 2 ≤ 3 / (1 + t)` on nonnegative
eigenvalues.  No equality with the project's rational low filter is asserted. -/
theorem finiteRangeSmoothSpectralMultiplier_sq_norm_le_resolvent_quadratic
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (K : H →L[ℝ] H) [FiniteDimensional ℝ K.toLinearMap.range]
    (hself : IsSelfAdjoint K)
    (hpositive : ∀ f : H, 0 ≤ inner ℝ (K f) f)
    (chi : ℝ → ℝ) (hchi_zero : chi 0 = 1)
    (hchi_bound : ∀ t : ℝ, 0 ≤ t → chi t ^ 2 ≤ 3 / (1 + t))
    {mu : ℝ} (hmu : 0 < mu) (f : H) :
    ‖finiteRangeSmoothSpectralMultiplier K hself chi mu f‖ ^ 2 ≤
      3 * mu * inner ℝ (positiveRidgeResolvent K hpositive hmu f) f := by
  let U := K.toLinearMap.range
  let hU : ∀ x ∈ U, K.toLinearMap x ∈ U := by
    intro x hx
    exact LinearMap.mem_range_self K.toLinearMap x
  let KU : U →L[ℝ] U := K.restrict hU
  have hKU : (KU : U →ₗ[ℝ] U).IsSymmetric := by
    change (K.toLinearMap.restrict hU).IsSymmetric
    exact hself.isSymmetric.restrict_invariant hU
  let b := hKU.eigenvectorBasis rfl
  let kappa := hKU.eigenvalues rfl
  let R := positiveRidgeResolvent K hpositive hmu
  have hRinU : ∀ x ∈ U, R x ∈ U := by
    intro x hx
    have hproject := congrArg Uᗮ.starProjection
      (positiveRidgeResolvent_apply K hpositive hmu x)
    have hprojectK : Uᗮ.starProjection (K (R x)) = 0 :=
      U.starProjection_orthogonal_apply_eq_zero
        (LinearMap.mem_range_self K.toLinearMap (R x))
    have hprojectX : Uᗮ.starProjection x = 0 :=
      U.starProjection_orthogonal_apply_eq_zero hx
    rw [map_add, map_smul, hprojectK, hprojectX, zero_add] at hproject
    have hprojectR : Uᗮ.starProjection (R x) = 0 := by
      rcases smul_eq_zero.mp hproject with hmu0 | hzero
      · exact (ne_of_gt hmu hmu0).elim
      · exact hzero
    have hmem : R x ∈ Uᗮᗮ := by
      rw [← Uᗮ.ker_starProjection, LinearMap.mem_ker]
      exact hprojectR
    simpa only [Submodule.orthogonal_orthogonal] using hmem
  let RU : U →L[ℝ] U := R.restrict hRinU
  have hresolveU (x : U) : KU (RU x) + mu • RU x = x := by
    apply Subtype.ext
    change K (R (x : H)) + mu • R (x : H) = (x : H)
    exact positiveRidgeResolvent_apply K hpositive hmu (x : H)
  have hpositiveU (x : U) : 0 ≤ inner ℝ (KU x) x := by
    change 0 ≤ inner ℝ (K (x : H)) (x : H)
    exact hpositive (x : H)
  have heigenU (i : Fin (Module.finrank ℝ U)) :
      KU (b i) = kappa i • b i := by
    exact hKU.apply_eigenvectorBasis rfl i
  have hkappa (i : Fin (Module.finrank ℝ U)) : 0 ≤ kappa i := by
    have heigen : K (b i : H) = kappa i • (b i : H) := by
      exact congrArg Subtype.val (heigenU i)
    have hnonneg := hpositive (b i : H)
    rw [heigen, real_inner_smul_left, real_inner_self_eq_norm_sq] at hnonneg
    have hnorm : ‖(b i : H)‖ = 1 := by
      simpa only [Submodule.norm_coe] using b.orthonormal.norm_eq_one i
    simpa [hnorm] using hnonneg
  have hdenom (i : Fin (Module.finrank ℝ U)) : kappa i + mu ≠ 0 := by
    have hsum : 0 < kappa i + mu := add_pos_of_nonneg_of_pos (hkappa i) hmu
    exact ne_of_gt hsum
  have hcut (i : Fin (Module.finrank ℝ U)) :
      chi (kappa i / mu) ^ 2 ≤ 3 * mu * (kappa i + mu)⁻¹ := by
    calc
      chi (kappa i / mu) ^ 2 ≤ 3 / (1 + kappa i / mu) :=
        hchi_bound (kappa i / mu) (div_nonneg (hkappa i) hmu.le)
      _ = 3 * mu * (kappa i + mu)⁻¹ := by
        have hratio : 3 / (1 + kappa i / mu) =
            (3 * mu) / (kappa i + mu) := by
          field_simp [ne_of_gt hmu]
          rw [add_comm mu (kappa i)]
        rw [hratio, div_eq_mul_inv]
  let v : U := U.orthogonalProjectionOnto f
  let q : H := Uᗮ.starProjection f
  let w : U := finiteSpectralCutoff b (fun i ↦ chi (kappa i / mu)) v
  let p : H := v
  have hp : p ∈ U := v.2
  have hq : q ∈ Uᗮ := Submodule.starProjection_apply_mem Uᗮ f
  have hsplit : f = p + q := by
    dsimp [p, q, v]
    simpa only [Submodule.starProjection_apply] using
      (U.starProjection_add_starProjection_orthogonal f).symm
  have hfilter : finiteRangeSmoothSpectralMultiplier K hself chi mu f = w + q := by
    change (U.subtypeL (finiteSpectralCutoff b (fun i ↦ chi (kappa i / mu))
        (U.orthogonalProjectionOnto f))) + chi 0 • Uᗮ.starProjection f = w + q
    rw [hchi_zero]
    simp only [one_smul, Submodule.subtypeL_apply, w, q, v]
  have hRorth (x : H) (hx : x ∈ Uᗮ) : R x = mu⁻¹ • x := by
    have hKzero : K x = 0 := by
      have hker : x ∈ K.toLinearMap.ker := by
        rw [← hself.isSymmetric.orthogonal_range]
        exact hx
      exact LinearMap.mem_ker.mp hker
    apply positiveRidgeShift_injective_of_quadratic_nonneg K hpositive hmu
    change K (R x) + mu • R x = K (mu⁻¹ • x) + mu • (mu⁻¹ • x)
    rw [positiveRidgeResolvent_apply K hpositive hmu x]
    simp [map_smul, hKzero, hmu.ne']
  have hRp : R p ∈ U := hRinU p hp
  have hcross : inner ℝ (R p) q = 0 := (U.mem_orthogonal q).mp hq (R p) hRp
  have hcross' : inner ℝ (R q) p = 0 := by
    have hqp : inner ℝ q p = 0 := by
      rw [real_inner_comm]
      exact (U.mem_orthogonal q).mp hq p hp
    calc
      inner ℝ (R q) p = mu⁻¹ * inner ℝ q p := by
        rw [hRorth q hq, real_inner_smul_left]
      _ = 0 := by simp [hqp]
  have hRquadratic :
      inner ℝ (R f) f = inner ℝ (R p) p + mu⁻¹ * ‖q‖ ^ 2 := by
    calc
      inner ℝ (R f) f = inner ℝ (R (p + q)) (p + q) := by rw [hsplit]
      _ = inner ℝ (R p) p + inner ℝ (R p) q +
            inner ℝ (R q) p + inner ℝ (R q) q := by
        simp only [map_add, inner_add_left, inner_add_right]
        ring
      _ = inner ℝ (R p) p + mu⁻¹ * ‖q‖ ^ 2 := by
        rw [hcross, hcross', hRorth q hq]
        simp [real_inner_smul_left]
  have hfinite := finiteSpectralCutoff_sq_norm_le_resolvent_quadratic
    b KU RU (fun i ↦ chi (kappa i / mu)) kappa (mu := mu) (C := 3) v
    hpositiveU hmu hresolveU heigenU hdenom hcut
  have hfiniteAux : ‖(w : H)‖ ^ 2 ≤ 3 * mu * inner ℝ (R p) f := by
    simpa [w, RU, p, v] using hfinite
  have hRpf : inner ℝ (R p) f = inner ℝ (R p) p := by
    rw [hsplit, inner_add_right, hcross, add_zero]
  have hfinite' : ‖(w : H)‖ ^ 2 ≤ 3 * mu * inner ℝ (R p) p := by
    simpa only [hRpf] using hfiniteAux
  have hpw : (w : H) ∈ U := w.2
  have horth : inner ℝ (w : H) q = 0 := (U.mem_orthogonal q).mp hq (w : H) hpw
  have hnormsplit : ‖(w : H) + q‖ ^ 2 = ‖(w : H)‖ ^ 2 + ‖q‖ ^ 2 := by
    simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  have hqnonneg : 0 ≤ ‖q‖ ^ 2 := sq_nonneg _
  have hmuInv : 3 * mu * mu⁻¹ = 3 := by
    field_simp [ne_of_gt hmu]
    <;> ring
  calc
    ‖finiteRangeSmoothSpectralMultiplier K hself chi mu f‖ ^ 2 =
        ‖(w : H)‖ ^ 2 + ‖q‖ ^ 2 := by rw [hfilter, hnormsplit]
    _ ≤ 3 * mu * inner ℝ (R p) p + ‖q‖ ^ 2 := by
      nlinarith [hfinite']
    _ ≤ 3 * mu * inner ℝ (R p) p + 3 * ‖q‖ ^ 2 := by nlinarith
    _ = 3 * mu * (inner ℝ (R p) p + mu⁻¹ * ‖q‖ ^ 2) := by
      calc
        _ = 3 * mu * inner ℝ (R p) p +
            (3 * mu * mu⁻¹) * ‖q‖ ^ 2 := by rw [hmuInv]
        _ = _ := by ring
    _ = 3 * mu * inner ℝ (R f) f := by rw [← hRquadratic]

end

end MMNNTrain

#print axioms MMNNTrain.finiteRangeSmoothSpectralMultiplierCLM_apply
#print axioms MMNNTrain.finiteRangeSmoothSpectralMultiplierCLM_opNorm_le_one
#print axioms MMNNTrain.finiteRangeSmoothSpectralMultiplierCLM_commutes
