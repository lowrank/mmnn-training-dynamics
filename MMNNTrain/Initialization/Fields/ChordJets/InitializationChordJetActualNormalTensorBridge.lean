import MMNNTrain.Initialization.Fields.ChordJets.InitializationChordJetGaussianHilbertSynthesis
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightEnvironmentHiddenTaylorNormalResponseMatrixCovariance

/-!
# Actual normal-matrix tensor bridge

The normal outer-weight matrix is coordinated as one finite Euclidean source.
This module identifies its rowwise projection and the finite chord-jet tensor
synthesis in that coordinate space.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The finite outer-weight matrix, equipped with its coordinate `ℓ²`
realization.  The original function-space norm is not used in this map. -/
def outerWeightMatrixEuclideanCoordinates (n r : ℕ) :
    (Fin n → Fin r → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n × Fin r) := by
  let L : (Fin n → Fin r → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n × Fin r) :=
    { toFun := fun A ↦ WithLp.toLp 2 (fun p ↦ A p.1 p.2)
      map_add' := by
        intro A B
        ext p
        rfl
      map_smul' := by
        intro c A
        ext p
        rfl }
  exact ContinuousLinearMap.mk L L.continuous_of_finiteDimensional

/-- Tensor synthesis acts on the actual outer-weight matrix by summing its
independent rows with the jet coefficients. -/
theorem outerWeightTensorSynthesis_matrix_apply
    {n r J : ℕ} (d : Fin J → Fin n → ℝ)
    (A : Fin n → Fin r → ℝ) (j : Fin J) (i : Fin r) :
    outerWeightTensorSynthesis (r := r) d
      (outerWeightMatrixEuclideanCoordinates n r A) (j, i) =
      ∑ k : Fin n, d j k * A k i := rfl

/-- The selected normal matrix is represented by the literal finite row
tensor map.  This is the algebraic identity needed to transfer its conditional
law to the chart jet. -/
theorem outerWeightTensorSynthesis_normalMatrix_eq_rowSum
    {n r M J : ℕ} (d : Fin J → Fin n → ℝ)
    (z : InitializationCoordinate n r → ℝ) (j : Fin J) (i : Fin r) :
    outerWeightTensorSynthesis (r := r) d
      (outerWeightMatrixEuclideanCoordinates n r
        (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M z).snd) (j, i) =
      ∑ k : Fin n, d j k *
        (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M z).snd k i := rfl

/-- The actual finite normal jet synthesis in one phase-exposed fiber. -/
def actualNormalTensorJetConditionalKernel
    (n r M J : ℕ) (d : Fin J → Fin n → ℝ) :
    Kernel (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))
      (EuclideanSpace ℝ (Fin J × Fin r)) :=
  (initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel
    n r M).map
      ((outerWeightTensorSynthesis (r := r) d).comp
        (outerWeightMatrixEuclideanCoordinates n r))

/-- The finite normal jet has the actual Gaussian conditional law. -/
theorem actualNormalTensorJetConditionalKernel_hasGaussianLaw
    {n r M J : ℕ} (d : Fin J → Fin n → ℝ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) :
    HasGaussianLaw id (actualNormalTensorJetConditionalKernel n r M J d ep) := by
  let S := (outerWeightTensorSynthesis (r := r) d).comp
    (outerWeightMatrixEuclideanCoordinates n r)
  change HasGaussianLaw id
    (((initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel
      n r M).map S) ep)
  rw [Kernel.map_apply _ S.measurable]
  exact hasGaussianLaw_postcompose_hiddenTaylorNormalConditionalKernel ep S

/-- The sampled normal jet has the stated conditional law after exposing the
outer-free environment and hidden Taylor phase. -/
theorem actualNormalTensorJet_hasCondDistrib
    {n r M J : ℕ} (d : Fin J → Fin n → ℝ) :
    HasCondDistrib
      (fun z ↦ outerWeightTensorSynthesis (r := r) d
        (outerWeightMatrixEuclideanCoordinates n r
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r M z).snd))
      (fun z ↦ (outerWeightMatrixEnvironmentTuple n r z,
        (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M z).fst))
      (actualNormalTensorJetConditionalKernel n r M J d)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  exact hasCondDistrib_postcompose_hiddenTaylorNormalHilbertSynthesis
    ((outerWeightTensorSynthesis (r := r) d).comp
      (outerWeightMatrixEuclideanCoordinates n r))

/-- A coordinate of the tensor synthesis is the existing scalar normal
response with a Euclidean output basis vector as its test. -/
theorem outerWeightTensorSynthesis_matrix_coordinate_eq_scalarResponse
    {n r J : ℕ} (d : Fin J → Fin n → ℝ)
    (A : Fin n → Fin r → ℝ) (j : Fin J) (i : Fin r) :
    outerWeightTensorSynthesis (r := r) d
      (outerWeightMatrixEuclideanCoordinates n r A) (j, i) =
      outerWeightMatrixScalarResponse n r (d j)
        ((EuclideanSpace.equiv (Fin r) ℝ)
          (EuclideanSpace.basisFun (Fin r) ℝ i)) A := by
  rw [outerWeightTensorSynthesis_matrix_apply]
  unfold outerWeightMatrixScalarResponse
  simp [EuclideanSpace.basisFun_apply]

/-- Exact covariance entries of the actual normal tensor jet in a frozen
environment and phase.  The projector is the environment-selected normal
projection, and the variance remains `outerWeightVariance r = 1/(3r)`. -/
theorem actualNormalTensorJetConditionalKernel_covariance_apply
    {n r M J : ℕ} (d : Fin J → Fin n → ℝ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))
    (j l : Fin J) (i h : Fin r) :
    cov[(fun x : EuclideanSpace ℝ (Fin J × Fin r) ↦ x (j, i)),
      (fun x : EuclideanSpace ℝ (Fin J × Fin r) ↦ x (l, h));
      actualNormalTensorJetConditionalKernel n r M J d ep] =
      (outerWeightVariance r : ℝ) * (∑ k : Fin n, d j k * d l k) *
        inner ℝ
          (outerWeightNormalProjection r
            (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)
            (EuclideanSpace.basisFun (Fin r) ℝ i))
          (outerWeightNormalProjection r
            (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)
            (EuclideanSpace.basisFun (Fin r) ℝ h)) := by
  let S := (outerWeightTensorSynthesis (r := r) d).comp
    (outerWeightMatrixEuclideanCoordinates n r)
  let μ := initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel
    n r M ep
  change cov[(fun x : EuclideanSpace ℝ (Fin J × Fin r) ↦ x (j, i)),
      (fun x : EuclideanSpace ℝ (Fin J × Fin r) ↦ x (l, h));
      ((initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel
        n r M).map S) ep] = _
  rw [Kernel.map_apply _ S.measurable]
  have hm1 : Measurable (fun x : EuclideanSpace ℝ (Fin J × Fin r) ↦ x (j, i)) := by
    fun_prop
  have hm2 : Measurable (fun x : EuclideanSpace ℝ (Fin J × Fin r) ↦ x (l, h)) := by
    fun_prop
  rw [covariance_map
    hm1.aestronglyMeasurable hm2.aestronglyMeasurable
    S.measurable.aemeasurable]
  change cov[(fun A ↦ S A (j, i)), (fun A ↦ S A (l, h)); μ] = _
  have hfirst : (fun A ↦ S A (j, i)) =
      outerWeightMatrixScalarResponse n r (d j)
        ((EuclideanSpace.equiv (Fin r) ℝ)
          (EuclideanSpace.basisFun (Fin r) ℝ i)) := by
    funext A
    exact outerWeightTensorSynthesis_matrix_coordinate_eq_scalarResponse d A j i
  have hsecond : (fun A ↦ S A (l, h)) =
      outerWeightMatrixScalarResponse n r (d l)
        ((EuclideanSpace.equiv (Fin r) ℝ)
          (EuclideanSpace.basisFun (Fin r) ℝ h)) := by
    funext A
    exact outerWeightTensorSynthesis_matrix_coordinate_eq_scalarResponse d A l h
  rw [hfirst, hsecond]
  simpa only [μ, (EuclideanSpace.equiv (Fin r) ℝ).symm_apply_apply] using
    (normalConditionalKernel_scalarResponse_covariance n r M ep
      (d j) (d l)
      ((EuclideanSpace.equiv (Fin r) ℝ)
        (EuclideanSpace.basisFun (Fin r) ℝ i))
      ((EuclideanSpace.equiv (Fin r) ℝ)
        (EuclideanSpace.basisFun (Fin r) ℝ h)))

/-- Apply the environment-selected normal projector independently to each
jet component of the flattened Euclidean output. -/
def actualNormalTensorProjection
    (n r M J : ℕ) (e : OuterWeightMatrixEnvironment n r) :
    EuclideanSpace ℝ (Fin J × Fin r) →L[ℝ]
      EuclideanSpace ℝ (Fin J × Fin r) := by
  let Q := outerWeightNormalProjection r
    (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e)
  let L : EuclideanSpace ℝ (Fin J × Fin r) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin J × Fin r) :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun p ↦
        Q (WithLp.toLp 2 (fun h : Fin r ↦ x (p.1, h))) p.2)
      map_add' := by
        intro x y
        ext p
        simp only [PiLp.add_apply]
        have hrow : (WithLp.toLp 2 fun h : Fin r ↦ x (p.1, h) + y (p.1, h)) =
            (WithLp.toLp 2 fun h : Fin r ↦ x (p.1, h)) +
              (WithLp.toLp 2 fun h : Fin r ↦ y (p.1, h)) := by
          ext h
          rfl
        rw [hrow, map_add, PiLp.add_apply]
      map_smul' := by
        intro c x
        ext p
        simp only [PiLp.smul_apply, RingHom.id_apply]
        have hrow : (WithLp.toLp 2 fun h : Fin r ↦ c • x (p.1, h)) =
            c • (WithLp.toLp 2 fun h : Fin r ↦ x (p.1, h)) := by
          ext h
          rfl
        rw [hrow, map_smul, PiLp.smul_apply]
        }
  exact ContinuousLinearMap.mk L L.continuous_of_finiteDimensional

/-- The actual output projection is a contraction in the flattened Euclidean
tensor norm. -/
theorem actualNormalTensorProjection_norm_le_one
    (n r M J : ℕ) (e : OuterWeightMatrixEnvironment n r) :
    ‖actualNormalTensorProjection n r M J e‖ ≤ 1 := by
  let Q := outerWeightNormalProjection r
    (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e)
  let row (x : EuclideanSpace ℝ (Fin J × Fin r)) (j : Fin J) :
      OuterWeightRowEuclideanSpace r := WithLp.toLp 2 (fun i : Fin r ↦ x (j, i))
  have hrow (x : EuclideanSpace ℝ (Fin J × Fin r)) (j : Fin J) :
      ‖Q (row x j)‖ ≤ ‖row x j‖ := by
    change ‖((outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e)ᗮ).starProjection
      (row x j)‖ ≤ ‖row x j‖
    exact (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e)ᗮ
      |>.norm_starProjection_apply_le _
  have hpoint (x : EuclideanSpace ℝ (Fin J × Fin r)) :
      ‖actualNormalTensorProjection n r M J e x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    change (∑ p : Fin J × Fin r, (Q (row x p.1) p.2) ^ 2) ≤
      ∑ p : Fin J × Fin r, x p ^ 2
    have hleft : (∑ p : Fin J × Fin r, (Q (row x p.1) p.2) ^ 2) =
        ∑ j : Fin J, ‖Q (row x j)‖ ^ 2 := by
      rw [← Finset.univ_product_univ, Finset.sum_product]
      apply Finset.sum_congr rfl
      intro j _
      rw [EuclideanSpace.real_norm_sq_eq]
    have hright : (∑ p : Fin J × Fin r, x p ^ 2) =
        ∑ j : Fin J, ‖row x j‖ ^ 2 := by
      rw [← Finset.univ_product_univ, Finset.sum_product]
      apply Finset.sum_congr rfl
      intro j _
      rw [EuclideanSpace.real_norm_sq_eq]
    rw [hleft, hright]
    change (∑ j : Fin J, ‖Q (row x j)‖ ^ 2) ≤
      ∑ j : Fin J, ‖row x j‖ ^ 2
    exact Finset.sum_le_sum fun j _ ↦
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hrow x j)
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
  have h := hpoint x
  nlinarith [norm_nonneg (actualNormalTensorProjection n r M J e x), norm_nonneg x]

/-- The selected tensor projector acts rowwise on the Euclidean output
basis. -/
theorem actualNormalTensorProjection_apply_basisFun
    (n r M J : ℕ) (e : OuterWeightMatrixEnvironment n r)
    (j l : Fin J) (i h : Fin r) :
    actualNormalTensorProjection n r M J e
      (EuclideanSpace.basisFun (Fin J × Fin r) ℝ (l, h)) (j, i) =
      if j = l then
        outerWeightNormalProjection r
          (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e)
          (EuclideanSpace.basisFun (Fin r) ℝ h) i
      else 0 := by
  by_cases hj : j = l
  · subst l
    have hvec : (WithLp.toLp 2 fun t : Fin r ↦ if t = h then (1 : ℝ) else 0) =
        EuclideanSpace.basisFun (Fin r) ℝ h := by
      apply PiLp.ext
      intro k
      simp [EuclideanSpace.basisFun_apply]
    simp [actualNormalTensorProjection, EuclideanSpace.basisFun_apply]
    rw [hvec]
    rw [EuclideanSpace.basisFun_apply]
  · simp [actualNormalTensorProjection, EuclideanSpace.basisFun_apply, hj]
    have hzero : (WithLp.toLp 2 fun _ : Fin r ↦ (0 : ℝ)) =
        (0 : OuterWeightRowEuclideanSpace r) := by
      ext k
      rfl
    rw [hzero, map_zero]
    rfl

/-- A source basis vector enters only its own output coordinate; its jet
profile is the corresponding coefficient column. -/
theorem outerWeightTensorSynthesis_apply_basisFun
    {n r J : ℕ} (d : Fin J → Fin n → ℝ)
    (k : Fin n) (h : Fin r) (j : Fin J) (i : Fin r) :
    outerWeightTensorSynthesis (r := r) d
      (EuclideanSpace.basisFun (Fin n × Fin r) ℝ (k, h)) (j, i) =
      if i = h then d j k else 0 := by
  change (∑ l : Fin n, d j l *
    (EuclideanSpace.basisFun (Fin n × Fin r) ℝ (k, h)) (l, i)) = _
  by_cases hi : i = h
  · subst h
    simp [EuclideanSpace.basisFun_apply]
  · simp [EuclideanSpace.basisFun_apply, hi]

/-- The projected tensor synthesis sends a source coordinate to its
coefficient times the selected normal-projected output basis vector. -/
theorem actualProjectedTensorSynthesis_apply_basisFun
    {n r M J : ℕ} (d : Fin J → Fin n → ℝ)
    (e : OuterWeightMatrixEnvironment n r)
    (k : Fin n) (h : Fin r) (j : Fin J) (i : Fin r) :
    (actualNormalTensorProjection n r M J e).comp
      (outerWeightTensorSynthesis (r := r) d)
      (EuclideanSpace.basisFun (Fin n × Fin r) ℝ (k, h)) (j, i) =
    d j k * outerWeightNormalProjection r
      (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e)
      (EuclideanSpace.basisFun (Fin r) ℝ h) i := by
  let x := outerWeightTensorSynthesis (r := r) d
    (EuclideanSpace.basisFun (Fin n × Fin r) ℝ (k, h))
  let Q := outerWeightNormalProjection r
    (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e)
  have hrow : (WithLp.toLp 2 fun t : Fin r ↦ x (j, t)) =
      d j k • EuclideanSpace.basisFun (Fin r) ℝ h := by
    apply PiLp.ext
    intro t
    rw [outerWeightTensorSynthesis_apply_basisFun]
    simp [EuclideanSpace.basisFun_apply]
  change Q (WithLp.toLp 2 fun t : Fin r ↦ x (j, t)) i = _
  rw [hrow, map_smul, PiLp.smul_apply]
  rfl

/-- The selected normal projection has symmetric Euclidean coordinates. -/
theorem actualNormalProjection_basis_coordinate_symm
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (i h : Fin r) :
    outerWeightNormalProjection r
      (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e)
      (EuclideanSpace.basisFun (Fin r) ℝ h) i =
    outerWeightNormalProjection r
      (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e)
      (EuclideanSpace.basisFun (Fin r) ℝ i) h := by
  let V := outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e
  let Q := outerWeightNormalProjection r V
  change Q (EuclideanSpace.basisFun (Fin r) ℝ h) i =
    Q (EuclideanSpace.basisFun (Fin r) ℝ i) h
  rw [← EuclideanSpace.basisFun_inner, ← EuclideanSpace.inner_basisFun_real]
  exact ((Vᗮ).inner_starProjection_left_eq_right
    (EuclideanSpace.basisFun (Fin r) ℝ i)
    (EuclideanSpace.basisFun (Fin r) ℝ h)).symm

/-- An adjoint column of the projected tensor synthesis is the coefficient
column tensored with the selected normal-projected basis vector. -/
theorem actualProjectedTensorSynthesis_adjoint_basis_apply
    {n r M J : ℕ} (d : Fin J → Fin n → ℝ)
    (e : OuterWeightMatrixEnvironment n r)
    (j : Fin J) (i : Fin r) (k : Fin n) (h : Fin r) :
    (ContinuousLinearMap.adjoint
      ((actualNormalTensorProjection n r M J e).comp
        (outerWeightTensorSynthesis (r := r) d))
      (EuclideanSpace.basisFun (Fin J × Fin r) ℝ (j, i))) (k, h) =
      d j k * outerWeightNormalProjection r
        (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e)
        (EuclideanSpace.basisFun (Fin r) ℝ i) h := by
  let T := (actualNormalTensorProjection n r M J e).comp
    (outerWeightTensorSynthesis (r := r) d)
  change (ContinuousLinearMap.adjoint T
    (EuclideanSpace.basisFun (Fin J × Fin r) ℝ (j, i))) (k, h) = _
  rw [← EuclideanSpace.basisFun_inner]
  rw [ContinuousLinearMap.adjoint_inner_right]
  rw [EuclideanSpace.inner_basisFun_real]
  rw [actualProjectedTensorSynthesis_apply_basisFun]
  rw [actualNormalProjection_basis_coordinate_symm]

/-- The selected projected tensor Gram has exactly the covariance entries
calculated from the actual conditional normal matrix kernel. -/
theorem actualProjectedTensorGram_basis_covariance
    {n r M J : ℕ} (d : Fin J → Fin n → ℝ)
    (e : OuterWeightMatrixEnvironment n r)
    (j l : Fin J) (i h : Fin r) :
    inner ℝ (EuclideanSpace.basisFun (Fin J × Fin r) ℝ (j, i))
      (((outerWeightVariance r : ℝ) •
        (((actualNormalTensorProjection n r M J e).comp
          (outerWeightTensorSynthesis (r := r) d)).comp
          (ContinuousLinearMap.adjoint
            ((actualNormalTensorProjection n r M J e).comp
              (outerWeightTensorSynthesis (r := r) d)))))
        (EuclideanSpace.basisFun (Fin J × Fin r) ℝ (l, h))) =
      (outerWeightVariance r : ℝ) * (∑ k : Fin n, d j k * d l k) *
        inner ℝ
          (outerWeightNormalProjection r
            (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e)
            (EuclideanSpace.basisFun (Fin r) ℝ i))
          (outerWeightNormalProjection r
            (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e)
            (EuclideanSpace.basisFun (Fin r) ℝ h)) := by
  let T := (actualNormalTensorProjection n r M J e).comp
    (outerWeightTensorSynthesis (r := r) d)
  let Q := outerWeightNormalProjection r
    (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e)
  change inner ℝ (EuclideanSpace.basisFun (Fin J × Fin r) ℝ (j, i))
    (((outerWeightVariance r : ℝ) • T.comp (ContinuousLinearMap.adjoint T))
      (EuclideanSpace.basisFun (Fin J × Fin r) ℝ (l, h))) = _
  rw [smul_apply, real_inner_smul_right]
  change (outerWeightVariance r : ℝ) * inner ℝ
    (EuclideanSpace.basisFun (Fin J × Fin r) ℝ (j, i))
    (T (ContinuousLinearMap.adjoint T
      (EuclideanSpace.basisFun (Fin J × Fin r) ℝ (l, h)))) = _
  rw [← ContinuousLinearMap.adjoint_inner_left]
  rw [PiLp.inner_apply]
  simp only [Real.inner_apply]
  dsimp only [T]
  rw [← Finset.univ_product_univ, Finset.sum_product]
  simp_rw [actualProjectedTensorSynthesis_adjoint_basis_apply]
  rw [PiLp.inner_apply]
  simp only [Real.inner_apply]
  rw [mul_assoc]
  congr 1
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro t _
  ring

/-- The actual covariance matrix of the finite phase-exposed normal tensor
jet, indexed by jet and output coordinates. -/
def actualNormalTensorJetCovarianceMatrix
    (n r M J : ℕ) (d : Fin J → Fin n → ℝ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) :
    Matrix (Fin J × Fin r) (Fin J × Fin r) ℝ :=
  fun a b ↦ cov[(fun x : EuclideanSpace ℝ (Fin J × Fin r) ↦ x a),
    (fun x : EuclideanSpace ℝ (Fin J × Fin r) ↦ x b);
    actualNormalTensorJetConditionalKernel n r M J d ep]

/-- A finite real matrix entry is the Euclidean pairing of its basis
vectors against the matrix action. -/
private theorem basisFun_inner_tensorMatrix_toEuclideanLin_basisFun
    {J r : ℕ} (C : Matrix (Fin J × Fin r) (Fin J × Fin r) ℝ)
    (a b : Fin J × Fin r) :
    inner ℝ (EuclideanSpace.basisFun (Fin J × Fin r) ℝ a)
      (C.toEuclideanLin (EuclideanSpace.basisFun (Fin J × Fin r) ℝ b)) = C a b := by
  rw [EuclideanSpace.basisFun_inner, EuclideanSpace.basisFun_apply, Matrix.ofLp_toLpLin,
    PiLp.ofLp_single, Matrix.toLin'_apply', Matrix.mulVecLin_apply,
    Matrix.mulVec_single_one]
  rfl

/-- Every entry of the actual conditional covariance matrix equals the
corresponding entry of the selected normal tensor Gram operator. -/
theorem actualNormalTensorJetCovarianceMatrix_basis_eq_projectedTensorGram
    {n r M J : ℕ} (d : Fin J → Fin n → ℝ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))
    (a b : Fin J × Fin r) :
    inner ℝ (EuclideanSpace.basisFun (Fin J × Fin r) ℝ a)
      ((actualNormalTensorJetCovarianceMatrix n r M J d ep).toEuclideanLin
        (EuclideanSpace.basisFun (Fin J × Fin r) ℝ b)) =
    inner ℝ (EuclideanSpace.basisFun (Fin J × Fin r) ℝ a)
      (((outerWeightVariance r : ℝ) •
        (((actualNormalTensorProjection n r M J ep.1).comp
          (outerWeightTensorSynthesis (r := r) d)).comp
          (ContinuousLinearMap.adjoint
            ((actualNormalTensorProjection n r M J ep.1).comp
              (outerWeightTensorSynthesis (r := r) d)))))
        (EuclideanSpace.basisFun (Fin J × Fin r) ℝ b)) := by
  rcases a with ⟨j, i⟩
  rcases b with ⟨l, h⟩
  rw [basisFun_inner_tensorMatrix_toEuclideanLin_basisFun]
  exact (actualNormalTensorJetConditionalKernel_covariance_apply d ep j l i h).trans
    (actualProjectedTensorGram_basis_covariance d ep.1 j l i h).symm

/-- The actual covariance matrix as a bounded operator on the finite tensor
output space. -/
def actualNormalTensorJetCovarianceOperator
    (n r M J : ℕ) (d : Fin J → Fin n → ℝ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) :
    EuclideanSpace ℝ (Fin J × Fin r) →L[ℝ]
      EuclideanSpace ℝ (Fin J × Fin r) := by
  let L := (actualNormalTensorJetCovarianceMatrix n r M J d ep).toEuclideanLin
  exact ContinuousLinearMap.mk L L.continuous_of_finiteDimensional

/-- The covariance operator of the actual conditional normal tensor law is
exactly the variance-scaled Gram of the selected normal projection and the
finite row tensor synthesis. -/
theorem actualNormalTensorJetCovarianceOperator_eq_projectedTensorGram
    {n r M J : ℕ} (d : Fin J → Fin n → ℝ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) :
    actualNormalTensorJetCovarianceOperator n r M J d ep =
      (outerWeightVariance r : ℝ) •
        (((actualNormalTensorProjection n r M J ep.1).comp
          (outerWeightTensorSynthesis (r := r) d)).comp
          (ContinuousLinearMap.adjoint
            ((actualNormalTensorProjection n r M J ep.1).comp
              (outerWeightTensorSynthesis (r := r) d)))) := by
  apply ContinuousLinearMap.ext
  intro x
  let b := EuclideanSpace.basisFun (Fin J × Fin r) ℝ
  have hbasis (p : Fin J × Fin r) :
      actualNormalTensorJetCovarianceOperator n r M J d ep (b p) =
        ((outerWeightVariance r : ℝ) •
          (((actualNormalTensorProjection n r M J ep.1).comp
            (outerWeightTensorSynthesis (r := r) d)).comp
            (ContinuousLinearMap.adjoint
              ((actualNormalTensorProjection n r M J ep.1).comp
                (outerWeightTensorSynthesis (r := r) d))))) (b p) := by
    ext q
    rw [← EuclideanSpace.basisFun_inner, ← EuclideanSpace.basisFun_inner]
    exact actualNormalTensorJetCovarianceMatrix_basis_eq_projectedTensorGram d ep q p
  nth_rw 1 [← b.sum_repr x]
  nth_rw 2 [← b.sum_repr x]
  simp only [map_sum, map_smul]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [hbasis p]

/-- The actual phase-exposed normal tensor covariance has operator norm
bounded by the coefficient energy divided by `3r`. -/
theorem actualNormalTensorJetCovarianceOperator_norm_le
    {n r M J : ℕ} (d : Fin J → Fin n → ℝ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) :
    ‖actualNormalTensorJetCovarianceOperator n r M J d ep‖ ≤
      (∑ j : Fin J, ∑ k : Fin n, d j k ^ 2) / (3 * (r : ℝ)) := by
  rw [actualNormalTensorJetCovarianceOperator_eq_projectedTensorGram]
  exact projectedOuterWeightTensorSynthesis_covariance_opNorm_le d
    (actualNormalTensorProjection n r M J ep.1)
    (actualNormalTensorProjection_norm_le_one n r M J ep.1)

/-- The exact ten-component chart jet has a width-normalized conditional
normal covariance cap at every pair of chart endpoints. -/
theorem actualFrozenChordJetNormalCovarianceOperator_norm_le
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n) (hr : 0 < r)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target) (p : ℝ × ℝ) :
    let d : Fin 10 → Fin n → ℝ := fun j k ↦
      outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A target
        (innerKernelCompactifiedChordEndpointJetTest fixed p.1 p.2 j) k
    ‖actualNormalTensorJetCovarianceOperator n r M 10 d (e, A)‖ ≤
      frozenChordJetChartCoefficientBudget (M := M) e A target htarget /
        (3 * (r : ℝ)) := by
  intro d
  have henergy : (∑ j : Fin 10, ∑ k : Fin n, d j k ^ 2) ≤
      frozenChordJetChartCoefficientBudget (M := M) e A target htarget :=
    frozenHiddenTaylorChordJetCoefficient_energy_le fixed hn hfrequency
      e A target htarget p.1 p.2
  calc
    ‖actualNormalTensorJetCovarianceOperator n r M 10 d (e, A)‖ ≤
        (∑ j : Fin 10, ∑ k : Fin n, d j k ^ 2) / (3 * (r : ℝ)) :=
      actualNormalTensorJetCovarianceOperator_norm_le d (e, A)
    _ ≤ frozenChordJetChartCoefficientBudget (M := M) e A target htarget /
          (3 * (r : ℝ)) :=
      div_le_div_of_nonneg_right henergy (by positivity)

#print axioms actualNormalTensorJetConditionalKernel_covariance_apply
#print axioms actualNormalTensorJetCovarianceOperator_eq_projectedTensorGram
#print axioms actualNormalTensorJetCovarianceOperator_norm_le
#print axioms actualFrozenChordJetNormalCovarianceOperator_norm_le

end

end MMNNTrain
