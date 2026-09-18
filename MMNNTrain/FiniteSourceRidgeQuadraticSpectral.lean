import MMNNTrain.FiniteSourceRidgeEffectiveDimensionHilbertSchmidt
import MMNNTrain.InitializationActualStrictReferenceConditional
import MMNNTrain.InitializationHiddenQuadraticPSDMatrixSpectralData
import MMNNTrain.InitializationHiddenQuadraticSpectralChernoffTrace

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

/-- The finite source matrix whose quadratic form is the covariance-ridge
energy of the source map `S`, measured using the covariance of `T`. -/
noncomputable def finiteSourceCovarianceResolventQuadraticMatrix
    {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T S : InitialAmplitudeEuclideanSpace n →L[ℝ] H)
    (mu : ℝ) (hmu : 0 < mu) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.toEuclideanCLM.symm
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
  change ((Matrix.toEuclideanCLM
    (Matrix.toEuclideanCLM.symm ((ContinuousLinearMap.adjoint S).comp
      ((finiteRankCovarianceResolvent T mu hmu).comp S))) :
      InitialAmplitudeEuclideanSpace n →L[ℝ] InitialAmplitudeEuclideanSpace n).toLinearMap)
        .IsPositive
  rw [Matrix.toEuclideanCLM.apply_symm_apply]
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
  change inner ℝ xi ((Matrix.toEuclideanCLM
    (Matrix.toEuclideanCLM.symm ((ContinuousLinearMap.adjoint S).comp
      ((finiteRankCovarianceResolvent T mu hmu).comp S))) :
        InitialAmplitudeEuclideanSpace n →L[ℝ] InitialAmplitudeEuclideanSpace n) xi) =
      inner ℝ (finiteRankCovarianceResolvent T mu hmu (S xi)) (S xi)
  rw [Matrix.toEuclideanCLM.apply_symm_apply]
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
      (T.comp (Matrix.toEuclideanCLM
        (sourceActualCompressionStrictHighComplementMatrix (M := M) e tau))) mu hmu).trace ≤
      euclideanBasisHilbertSchmidtNorm T ^ 2 / mu := by
  let P := Matrix.toEuclideanCLM
    (sourceActualCompressionStrictHighComplementMatrix (M := M) e tau)
  let S := T.comp P
  have hcontract : euclideanBasisHilbertSchmidtNorm S ≤
      euclideanBasisHilbertSchmidtNorm T := by
    apply euclideanBasisHilbertSchmidtNorm_comp_le_of_forall_norm_le T P
    intro x
    simpa only [P, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin] using
      norm_sourceActualCompressionStrictHighComplement_apply_le e tau x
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
      (finiteSourceCovarianceResolventQuadraticSpectralDiagonalization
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
    (finiteSourceCovarianceResolventQuadraticSpectralDiagonalization T S mu hmu hn)
      .eigenvalue k ≤ traceBound := by
  let spectral := finiteSourceCovarianceResolventQuadraticSpectralDiagonalization T S mu hmu hn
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
        (finiteSourceCovarianceResolventQuadraticSpectralDiagonalization T S mu hmu hn)
          .eigenvalue k *
        (1 / 3 : ℝ) ∧
      c *
          (finiteSourceCovarianceResolventQuadraticSpectralDiagonalization T S mu hmu hn)
            .eigenvalue k *
          (1 / 3 : ℝ) ≤
        1 / 2 := by
  let spectral := finiteSourceCovarianceResolventQuadraticSpectralDiagonalization T S mu hmu hn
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
  let spectral := finiteSourceCovarianceResolventQuadraticSpectralDiagonalization T S mu hmu hn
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
        spectral threshold c traceBound hc hdomain hsum

/-- The exact Gaussian Chernoff tail for the covariance-resolvent energy of
two fixed finite source maps.  Conditional use still requires a measurable
frozen-high specialization and a kernel-transport argument. -/
theorem measureReal_finiteSourceCovarianceResolventEnergy_ge_chernoff
    {n r : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T S : InitialAmplitudeEuclideanSpace n →L[ℝ] H)
    {mu : ℝ} (hmu : 0 < mu) (threshold c : ℝ) (hn : n ≠ 0) (hc : 0 ≤ c)
    (hcv : ∀ k, c *
      (finiteSourceCovarianceResolventQuadraticSpectralDiagonalization
        T S mu hmu hn).eigenvalue k * (1 / 3 : ℝ) < 1) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      {z | threshold ≤ inner ℝ
        (finiteRankCovarianceResolvent T mu hmu
          (S (initializationStandardizedOutputAmplitudeEuclideanVector n r z)))
        (S (initializationStandardizedOutputAmplitudeEuclideanVector n r z))} ≤
      Real.exp (-(c * threshold / 2)) *
        ∏ k, (Real.sqrt (1 - c *
          (finiteSourceCovarianceResolventQuadraticSpectralDiagonalization
            T S mu hmu hn).eigenvalue k * (1 / 3 : ℝ)))⁻¹ := by
  let P : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let xi : (InitializationCoordinate n r → ℝ) → InitialAmplitudeEuclideanSpace n :=
    initializationStandardizedOutputAmplitudeEuclideanVector n r
  let Q := finiteSourceCovarianceResolventQuadraticMatrix T S mu hmu
  let spectral := finiteSourceCovarianceResolventQuadraticSpectralDiagonalization T S mu hmu hn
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
          (finiteSourceCovarianceResolventQuadraticSpectralDiagonalization
            T S mu hmu hn).eigenvalue k * (1 / 3 : ℝ)))⁻¹ := by
      rfl

/-- Every frozen strict-complement fiber satisfies the concrete
covariance-resolvent energy Chernoff tail.  Here `T` is frozen and the second
source map is `T` postcomposed with the literal strict-complement projection.
The remaining quantitative task is to verify the spectral parameter domain
and to compare this projected trace with the reference effective dimension. -/
theorem initialization_actualStrictComplement_covarianceResolventEnergy_fiber_chernoff
    {n r M : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (T : InitialAmplitudeEuclideanSpace n →L[ℝ] H)
    (e : NonAmplitudeEnvironment n r) (high : InitialAmplitudeEuclideanSpace n) (tau : ℝ)
    {mu : ℝ} (hmu : 0 < mu) (threshold c : ℝ) (hn : n ≠ 0) (hc : 0 ≤ c)
    (hcv : ∀ k, c *
      (finiteSourceCovarianceResolventQuadraticSpectralDiagonalization T
        (T.comp (Matrix.toEuclideanCLM (sourceActualCompressionStrictHighComplementMatrix
          (M := M) e tau))) mu hmu hn).eigenvalue k * (1 / 3 : ℝ) < 1) :
    initializationActualStrictEnvironmentHighComplementKernel n r M tau (e, high)
      {u | threshold ≤ inner ℝ (finiteRankCovarianceResolvent T mu hmu (T u)) (T u)} ≤
      ENNReal.ofReal (Real.exp (-(c * threshold / 2)) *
        ∏ k, (Real.sqrt (1 - c *
          (finiteSourceCovarianceResolventQuadraticSpectralDiagonalization T
            (T.comp (Matrix.toEuclideanCLM (sourceActualCompressionStrictHighComplementMatrix
              (M := M) e tau))) mu hmu hn).eigenvalue k * (1 / 3 : ℝ)))⁻¹) := by
  let xi : (InitializationCoordinate n r → ℝ) → InitialAmplitudeEuclideanSpace n :=
    initializationStandardizedOutputAmplitudeEuclideanVector n r
  let P := Matrix.toEuclideanCLM
    (sourceActualCompressionStrictHighComplementMatrix (M := M) e tau)
  let S := T.comp P
  let B : Set (InitialAmplitudeEuclideanSpace n) :=
    {u | threshold ≤ inner ℝ (finiteRankCovarianceResolvent T mu hmu (T u)) (T u)}
  have hxi : Measurable xi := by
    have hphysical : Measurable (initializationOutputAmplitudeVector n r) := by
      change Measurable (fun z : InitializationCoordinate n r → ℝ ↦
        fun k ↦ z (.outputAmplitude k))
      exact measurable_pi_lambda _ fun k ↦ measurable_pi_apply _
    have hstandardized : Measurable (initializationStandardizedOutputAmplitudeVector n r) :=
      (initialAmplitudeStandardizationContinuousLinearMap n).continuous.measurable.comp hphysical
    exact (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.continuous.measurable.comp
      hstandardized
  have hB : MeasurableSet B := by
    apply measurableSet_le measurable_const
    exact (((finiteRankCovarianceResolvent T mu hmu).continuous.comp T.continuous).inner
      T.continuous).measurable
  have hpair : Measurable (sourceActualCompressionStrictProjectedAmplitudePair e M tau) :=
    (measurable_sourceActualCompressionStrictProjectedAmplitudePair n r M tau).comp
      (measurable_const.prodMk measurable_id)
  have hfiber :
      initializationActualStrictEnvironmentHighComplementKernel n r M tau (e, high) B =
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          {z | threshold ≤ inner ℝ
            (finiteRankCovarianceResolvent T mu hmu (T (P (xi z)))) (T (P (xi z)))} := by
    rw [initializationActualStrictEnvironmentHighComplementKernel,
      Kernel.prodMkRight_apply, Kernel.snd_apply,
      initializationSourceActualCompressionStrictProjectedAmplitudePairConditionalKernel_apply]
    rw [Measure.map_apply measurable_snd hB,
      Measure.map_apply hpair (measurable_snd hB),
      Measure.map_apply hxi ((hpair.comp measurable_snd) hB)]
    rfl
  have hcv' : ∀ k, c *
      (finiteSourceCovarianceResolventQuadraticSpectralDiagonalization T S mu hmu hn)
        .eigenvalue k * (1 / 3 : ℝ) < 1 := by
    simpa only [S, P] using hcv
  rw [show {u | threshold ≤ inner ℝ
      (finiteRankCovarianceResolvent T mu hmu (T u)) (T u)} = B by rfl,
    hfiber, ← MeasureTheory.ofReal_measureReal]
  apply ENNReal.ofReal_le_ofReal
  simpa only [S, P, ContinuousLinearMap.comp_apply] using
    measureReal_finiteSourceCovarianceResolventEnergy_ge_chernoff
      T S hmu threshold c hn hc hcv'

/-- The literal strict-complement fiber has the width-independent trace
Chernoff bound once its projected source matrix has a scalar trace budget. -/
theorem initialization_actualStrictComplement_covarianceResolventEnergy_fiber_exp_trace
    {n r M : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (T : InitialAmplitudeEuclideanSpace n →L[ℝ] H)
    (e : NonAmplitudeEnvironment n r) (high : InitialAmplitudeEuclideanSpace n) (tau : ℝ)
    {mu : ℝ} (hmu : 0 < mu) (threshold c traceBound : ℝ)
    (hn : n ≠ 0) (hc : 0 ≤ c)
    (htraceBound : (finiteSourceCovarianceResolventQuadraticMatrix T
      (T.comp (Matrix.toEuclideanCLM
        (sourceActualCompressionStrictHighComplementMatrix (M := M) e tau))) mu hmu).trace ≤
        traceBound)
    (htraceHalf : c * traceBound / 3 ≤ 1 / 2) :
    initializationActualStrictEnvironmentHighComplementKernel n r M tau (e, high)
      {u | threshold ≤ inner ℝ (finiteRankCovarianceResolvent T mu hmu (T u)) (T u)} ≤
      ENNReal.ofReal (Real.exp (-(c * threshold / 2) + c * traceBound / 3)) := by
  let P := Matrix.toEuclideanCLM
    (sourceActualCompressionStrictHighComplementMatrix (M := M) e tau)
  let S := T.comp P
  let spectral := finiteSourceCovarianceResolventQuadraticSpectralDiagonalization T S mu hmu hn
  have htraceBound' :
      (finiteSourceCovarianceResolventQuadraticMatrix T S mu hmu).trace ≤ traceBound := by
    simpa only [S, P] using htraceBound
  have hdomain (k : Fin n) :
      0 ≤ c * spectral.eigenvalue k * (1 / 3 : ℝ) ∧
        c * spectral.eigenvalue k * (1 / 3 : ℝ) ≤ 1 / 2 := by
    simpa only [spectral] using
      finiteSourceCovarianceResolventQuadraticSpectral_half_domain_of_traceBound
        T S mu hmu hn c traceBound hc htraceBound' htraceHalf k
  have hcv (k : Fin n) : c * spectral.eigenvalue k * (1 / 3 : ℝ) < 1 :=
    (hdomain k).2.trans_lt (by norm_num)
  have hsum : (∑ k, spectral.eigenvalue k) ≤ traceBound := by
    rw [show (∑ k, spectral.eigenvalue k) =
        (finiteSourceCovarianceResolventQuadraticMatrix T S mu hmu).trace by
          simpa only [spectral] using
            finiteSourceCovarianceResolventQuadraticSpectral_eigenvalue_sum_eq_trace
              T S mu hmu hn]
    exact htraceBound'
  calc
    initializationActualStrictEnvironmentHighComplementKernel n r M tau (e, high)
        {u | threshold ≤ inner ℝ
          (finiteRankCovarianceResolvent T mu hmu (T u)) (T u)} ≤
        ENNReal.ofReal (Real.exp (-(c * threshold / 2)) *
          ∏ k, (Real.sqrt (1 - c * spectral.eigenvalue k * (1 / 3 : ℝ)))⁻¹) := by
            simpa only [S, P] using
              initialization_actualStrictComplement_covarianceResolventEnergy_fiber_chernoff
                T e high tau hmu threshold c hn hc (by
                  simpa only [spectral] using hcv)
    _ = ENNReal.ofReal
        (sourceInitialHiddenQuadraticSpectralChernoffTail spectral threshold c) := by
          rfl
    _ ≤ ENNReal.ofReal (Real.exp (-(c * threshold / 2) + c * traceBound / 3)) :=
      ENNReal.ofReal_le_ofReal
        (sourceInitialHiddenQuadraticSpectralChernoffTail_le_exp_trace_of_half_domain
          spectral threshold c traceBound hc hdomain hsum)

/-- The concrete spectral eigenvalue sum of the reference-source ridge
quadratic is exactly its finite-source effective dimension. -/
theorem finiteSourceCovarianceResolventQuadraticSpectral_eigenvalue_sum_eq_effectiveDimension
    {n r : ℕ} (T : InitialAmplitudeEuclideanSpace n →L[ℝ]
      Lp ℝ 2 normalizedIntervalMeasure)
    {mu : ℝ} (hmu : 0 < mu) (hn : n ≠ 0) :
    (∑ i,
      (finiteSourceCovarianceResolventQuadraticSpectralDiagonalization
        T T mu hmu hn).eigenvalue i) = finiteSourceRidgeEffectiveDimension T mu hmu := by
  calc
    (∑ i,
      (finiteSourceCovarianceResolventQuadraticSpectralDiagonalization
        T T mu hmu hn).eigenvalue i) =
        (finiteSourceCovarianceResolventQuadraticMatrix T T mu hmu).trace :=
      finiteSourceCovarianceResolventQuadraticSpectral_eigenvalue_sum_eq_trace T T mu hmu hn
    _ = finiteSourceRidgeEffectiveDimension T mu hmu :=
      finiteSourceCovarianceResolventQuadraticMatrix_trace_eq_effectiveDimension T hmu

end

end MMNNTrain
