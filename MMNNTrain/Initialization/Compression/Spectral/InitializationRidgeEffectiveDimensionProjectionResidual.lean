import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic
import MMNNTrain.Model.Operators.FiniteSourceRidgeEffectiveDimensionHilbertSchmidt

/-!
The rank-plus-residual ridge trace estimate in finite spectral coordinates.

For a positive finite-rank covariance with eigenvalues `λ i`, let `p i` be the
diagonal weights of an orthogonal projection in an orthonormal eigenbasis.
Then `∑ p i ≤ m` is its rank budget, and `∑ (1 - p i) * λ i` is the
Hilbert--Schmidt residual mass of the covariance outside the projected space.
The file gives both the scalar estimate and its finite-dimensional operator
bridge.  Applications in an infinite-dimensional ambient space must still
justify a finite-rank restriction or a trace-class extension.
-/

namespace MMNNTrain

open Finset
open MeasureTheory

/-- A positive ridge trace is bounded by the projection rank plus its
covariance residual mass divided by the ridge. -/
theorem finiteRidgeSpectrumEffectiveDimension_le_projectionRank_add_residual_div
    {N : ℕ} (eigenvalue projectionWeight : Fin N → ℝ) {rank : ℕ} {ridge : ℝ}
    (hridge : 0 < ridge)
    (heigenvalue : ∀ i, 0 ≤ eigenvalue i)
    (hweight_nonneg : ∀ i, 0 ≤ projectionWeight i)
    (hweight_le_one : ∀ i, projectionWeight i ≤ 1)
    (hrank : (∑ i : Fin N, projectionWeight i) ≤ (rank : ℝ)) :
    (∑ i : Fin N, eigenvalue i / (eigenvalue i + ridge)) ≤
      (rank : ℝ) +
        (∑ i : Fin N, (1 - projectionWeight i) * eigenvalue i) / ridge := by
  have hscalar (i : Fin N) :
      eigenvalue i / (eigenvalue i + ridge) ≤
        projectionWeight i +
          ((1 - projectionWeight i) * eigenvalue i) / ridge := by
    have hden : 0 < eigenvalue i + ridge := add_pos_of_nonneg_of_pos
      (heigenvalue i) hridge
    have hratio_le_one : eigenvalue i / (eigenvalue i + ridge) ≤ 1 :=
      (div_le_iff₀ hden).2 (by nlinarith)
    have hratio_le_ridge :
        eigenvalue i / (eigenvalue i + ridge) ≤ eigenvalue i / ridge := by
      apply (div_le_div_iff₀ hden hridge).2
      nlinarith [sq_nonneg (eigenvalue i)]
    calc
      eigenvalue i / (eigenvalue i + ridge) =
          projectionWeight i * (eigenvalue i / (eigenvalue i + ridge)) +
            (1 - projectionWeight i) * (eigenvalue i / (eigenvalue i + ridge)) := by ring
      _ ≤ projectionWeight i * 1 +
          (1 - projectionWeight i) * (eigenvalue i / ridge) :=
        add_le_add
          (mul_le_mul_of_nonneg_left hratio_le_one (hweight_nonneg i))
          (mul_le_mul_of_nonneg_left hratio_le_ridge
            (sub_nonneg.mpr (hweight_le_one i)))
      _ = projectionWeight i +
          ((1 - projectionWeight i) * eigenvalue i) / ridge := by
        rw [mul_one, ← mul_div_assoc]
  calc
    (∑ i : Fin N, eigenvalue i / (eigenvalue i + ridge)) ≤
        ∑ i : Fin N,
          (projectionWeight i +
            ((1 - projectionWeight i) * eigenvalue i) / ridge) :=
      Finset.sum_le_sum fun i _ ↦ hscalar i
    _ = (∑ i : Fin N, projectionWeight i) +
        (∑ i : Fin N, (1 - projectionWeight i) * eigenvalue i) / ridge := by
      rw [Finset.sum_add_distrib, ← Finset.sum_div]
    _ ≤ (rank : ℝ) +
        (∑ i : Fin N, (1 - projectionWeight i) * eigenvalue i) / ridge :=
      by linarith [hrank]

/-- At half ridge, the spectral effective dimension costs twice the residual
mass divided by the original ridge, as in the manuscript's projection split. -/
theorem finiteRidgeSpectrumEffectiveDimension_half_le_projectionRank_add_two_residual_div
    {N : ℕ} (eigenvalue projectionWeight : Fin N → ℝ) {rank : ℕ} {mu : ℝ}
    (hmu : 0 < mu)
    (heigenvalue : ∀ i, 0 ≤ eigenvalue i)
    (hweight_nonneg : ∀ i, 0 ≤ projectionWeight i)
    (hweight_le_one : ∀ i, projectionWeight i ≤ 1)
    (hrank : (∑ i : Fin N, projectionWeight i) ≤ (rank : ℝ)) :
    (∑ i : Fin N, eigenvalue i / (eigenvalue i + mu / 2)) ≤
      (rank : ℝ) +
        2 * (∑ i : Fin N, (1 - projectionWeight i) * eigenvalue i) / mu := by
  have hhalf : 0 < mu / 2 := by positivity
  calc
    (∑ i : Fin N, eigenvalue i / (eigenvalue i + mu / 2)) ≤
        (rank : ℝ) +
          (∑ i : Fin N, (1 - projectionWeight i) * eigenvalue i) / (mu / 2) :=
      finiteRidgeSpectrumEffectiveDimension_le_projectionRank_add_residual_div
        eigenvalue projectionWeight hhalf heigenvalue hweight_nonneg hweight_le_one hrank
    _ = (rank : ℝ) +
        2 * (∑ i : Fin N, (1 - projectionWeight i) * eigenvalue i) / mu := by
      field_simp [ne_of_gt hmu]

/-- Finite-dimensional positive covariance version of the rank-plus-residual
bound.  The spectral weights are the diagonal entries of the orthogonal
projection in the covariance eigenbasis. -/
theorem finiteDimensionalPositiveCovarianceRidgeTrace_le_projectionResidual
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    (C : E →ₗ[ℝ] E) (hC : C.IsPositive)
    (U : Submodule ℝ E) [U.HasOrthogonalProjection]
    {ridge : ℝ} (hridge : 0 < ridge) :
    (∑ i : Fin (Module.finrank ℝ E),
      hC.isSymmetric.eigenvalues rfl i /
        (hC.isSymmetric.eigenvalues rfl i + ridge)) ≤
      (Module.finrank ℝ U : ℝ) +
        LinearMap.trace ℝ E
          ((Uᗮ.starProjection.toLinearMap).comp
            (C.comp (Uᗮ.starProjection.toLinearMap))) / ridge := by
  let b := hC.isSymmetric.eigenvectorBasis rfl
  let eigenvalue := hC.isSymmetric.eigenvalues rfl
  let P := U.starProjection.toLinearMap
  let Q := Uᗮ.starProjection.toLinearMap
  let projectionWeight : Fin (Module.finrank ℝ E) → ℝ :=
    fun i ↦ inner ℝ (b i) (P (b i))
  have hQIdem : Q.comp Q = Q := by
    exact ContinuousLinearMap.IsIdempotentElem.toLinearMap
      Uᗮ.isIdempotentElem_starProjection
  have hprojection : LinearMap.IsProj U P := by
    refine ⟨?_, ?_⟩
    · intro x
      exact U.starProjection_apply_mem x
    · intro x hx
      exact U.starProjection_eq_self_iff.mpr hx
  have hprojectionTrace :
      LinearMap.trace ℝ E P = (Module.finrank ℝ U : ℝ) := hprojection.trace
  have hweightSum :
      (∑ i : Fin (Module.finrank ℝ E), projectionWeight i) =
        (Module.finrank ℝ U : ℝ) := by
    calc
      (∑ i : Fin (Module.finrank ℝ E), projectionWeight i) =
          LinearMap.trace ℝ E P := by
        simpa only [projectionWeight] using
          (LinearMap.trace_eq_sum_inner P b).symm
      _ = (Module.finrank ℝ U : ℝ) := hprojectionTrace
  have hprojectionWeightNorm (i : Fin (Module.finrank ℝ E)) :
      projectionWeight i = ‖U.starProjection (b i)‖ ^ 2 := by
    dsimp [projectionWeight, P]
    rw [real_inner_comm]
    change inner ℝ (U.starProjection (b i)) (b i) =
      ‖U.orthogonalProjectionOnto (b i)‖ ^ 2
    simpa only [RCLike.re_to_real] using U.re_inner_starProjection_eq_normSq (b i)
  have hweightNonneg (i : Fin (Module.finrank ℝ E)) : 0 ≤ projectionWeight i := by
    rw [hprojectionWeightNorm]
    positivity
  have hweightLeOne (i : Fin (Module.finrank ℝ E)) : projectionWeight i ≤ 1 := by
    rw [hprojectionWeightNorm]
    have hnorm : ‖U.starProjection (b i)‖ ≤ ‖b i‖ :=
      U.norm_starProjection_apply_le (b i)
    have hnormSq := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hnorm
    simpa using hnormSq
  have hQinner (i : Fin (Module.finrank ℝ E)) :
      inner ℝ (b i) (Q (b i)) = 1 - projectionWeight i := by
    have hsplit := congrArg (fun x : E ↦ inner ℝ (b i) x)
      (U.starProjection_add_starProjection_orthogonal (b i))
    rw [inner_add_right, b.inner_eq_one] at hsplit
    dsimp [projectionWeight, P, Q] at hsplit ⊢
    linarith
  have hresidual :
      LinearMap.trace ℝ E (Q.comp (C.comp Q)) =
        ∑ i : Fin (Module.finrank ℝ E),
          (1 - projectionWeight i) * eigenvalue i := by
    calc
      LinearMap.trace ℝ E (Q.comp (C.comp Q)) =
          LinearMap.trace ℝ E (C.comp Q) := by
        calc
          LinearMap.trace ℝ E (Q.comp (C.comp Q)) =
              LinearMap.trace ℝ E ((C.comp Q).comp Q) :=
            (LinearMap.trace_mul_comm ℝ (C.comp Q) Q).symm
          _ = LinearMap.trace ℝ E (C.comp (Q.comp Q)) := by
            rw [LinearMap.comp_assoc]
          _ = LinearMap.trace ℝ E (C.comp Q) := by rw [hQIdem]
      _ = ∑ i : Fin (Module.finrank ℝ E),
          (1 - projectionWeight i) * eigenvalue i := by
        rw [LinearMap.trace_eq_sum_inner _ b]
        apply Finset.sum_congr rfl
        intro i hi
        have heigen : C (b i) = eigenvalue i • b i := by
          dsimp [eigenvalue, b]
          exact hC.isSymmetric.apply_eigenvectorBasis rfl i
        calc
          inner ℝ (b i) (C (Q (b i))) =
              inner ℝ (C (b i)) (Q (b i)) := (hC.isSymmetric _ _).symm
          _ = inner ℝ (eigenvalue i • b i) (Q (b i)) := by rw [heigen]
          _ = eigenvalue i * inner ℝ (b i) (Q (b i)) := by
            rw [real_inner_smul_left]
          _ = eigenvalue i * (1 - projectionWeight i) := by rw [hQinner]
          _ = (1 - projectionWeight i) * eigenvalue i := by ring
  have heigenvalue (i : Fin (Module.finrank ℝ E)) : 0 ≤ eigenvalue i := by
    dsimp [eigenvalue]
    exact hC.nonneg_eigenvalues rfl i
  have hcore :=
    finiteRidgeSpectrumEffectiveDimension_le_projectionRank_add_residual_div
      eigenvalue projectionWeight hridge heigenvalue hweightNonneg hweightLeOne
      (le_of_eq hweightSum)
  calc
    (∑ i : Fin (Module.finrank ℝ E),
        hC.isSymmetric.eigenvalues rfl i /
          (hC.isSymmetric.eigenvalues rfl i + ridge)) ≤
        (Module.finrank ℝ U : ℝ) +
          (∑ i : Fin (Module.finrank ℝ E),
            (1 - projectionWeight i) * eigenvalue i) / ridge := by
      simpa only [eigenvalue, projectionWeight] using hcore
    _ = (Module.finrank ℝ U : ℝ) +
        LinearMap.trace ℝ E (Q.comp (C.comp Q)) / ridge := by rw [← hresidual]

/-- A finite-dimensional feature map identifies compressed covariance trace
with the squared Hilbert--Schmidt residual, expressed in an orthonormal source
basis. -/
theorem finiteDimensionalFactorProjectionResidual_eq_hilbertSchmidtSq
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] [FiniteDimensional ℝ F]
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ F)
    (X : F →L[ℝ] E) (U : Submodule ℝ E) [U.HasOrthogonalProjection] :
    LinearMap.trace ℝ E
        ((Uᗮ.starProjection.toLinearMap).comp
          ((X.comp X.adjoint).toLinearMap.comp (Uᗮ.starProjection.toLinearMap))) =
      ∑ j : Fin m, ‖Uᗮ.starProjection (X (b j))‖ ^ 2 := by
  let Q := Uᗮ.starProjection
  let Y := Q.comp X
  have hQself : Q.adjoint = Q := (isSelfAdjoint_starProjection (Uᗮ)).adjoint_eq
  have hfactor : Q.comp ((X.comp X.adjoint).comp Q) = Y.comp Y.adjoint := by
    calc
      Q.comp ((X.comp X.adjoint).comp Q) = (Q.comp X).comp (X.adjoint.comp Q) := by
        simp only [ContinuousLinearMap.comp_assoc]
      _ = (Q.comp X).comp (Q.comp X).adjoint := by
        rw [ContinuousLinearMap.adjoint_comp, hQself]
      _ = Y.comp Y.adjoint := rfl
  calc
    LinearMap.trace ℝ E
        ((Uᗮ.starProjection.toLinearMap).comp
          ((X.comp X.adjoint).toLinearMap.comp (Uᗮ.starProjection.toLinearMap))) =
        LinearMap.trace ℝ E (Y.comp Y.adjoint).toLinearMap := by
      have hmap := congrArg ContinuousLinearMap.toLinearMap hfactor
      simpa only [Q, Y, ContinuousLinearMap.toLinearMap_comp] using
        congrArg (LinearMap.trace ℝ E) hmap
    _ = LinearMap.trace ℝ F (Y.adjoint.comp Y).toLinearMap :=
      (LinearMap.trace_comp_comm' Y.toLinearMap Y.adjoint.toLinearMap).symm
    _ = ∑ j : Fin m, ‖Y (b j)‖ ^ 2 := by
      rw [LinearMap.trace_eq_sum_inner _ b]
      apply Finset.sum_congr rfl
      intro j hj
      change inner ℝ (b j) (Y.adjoint (Y (b j))) = ‖Y (b j)‖ ^ 2
      rw [ContinuousLinearMap.adjoint_inner_right]
      exact real_inner_self_eq_norm_sq _

/-- Combined feature-factor form: a finite-dimensional covariance admitting
`C = X X†` pays only its orthogonal projection rank and the squared
Hilbert--Schmidt residual of `X`. -/
theorem finiteDimensionalFactorCovarianceRidgeTrace_le_hilbertSchmidtResidual
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] [FiniteDimensional ℝ F]
    (C : E →ₗ[ℝ] E) (hC : C.IsPositive)
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ F)
    (X : F →L[ℝ] E)
    (hfactor : C = (X.comp X.adjoint).toLinearMap)
    (U : Submodule ℝ E) [U.HasOrthogonalProjection]
    {ridge : ℝ} (hridge : 0 < ridge) :
    (∑ i : Fin (Module.finrank ℝ E),
      hC.isSymmetric.eigenvalues rfl i /
        (hC.isSymmetric.eigenvalues rfl i + ridge)) ≤
      (Module.finrank ℝ U : ℝ) +
        (∑ j : Fin m, ‖Uᗮ.starProjection (X (b j))‖ ^ 2) / ridge := by
  calc
    (∑ i : Fin (Module.finrank ℝ E),
        hC.isSymmetric.eigenvalues rfl i /
          (hC.isSymmetric.eigenvalues rfl i + ridge)) ≤
        (Module.finrank ℝ U : ℝ) +
          LinearMap.trace ℝ E
            ((Uᗮ.starProjection.toLinearMap).comp
              (C.comp (Uᗮ.starProjection.toLinearMap))) / ridge := by
      exact finiteDimensionalPositiveCovarianceRidgeTrace_le_projectionResidual
        C hC U hridge
    _ = (Module.finrank ℝ U : ℝ) +
        (∑ j : Fin m, ‖Uᗮ.starProjection (X (b j))‖ ^ 2) / ridge := by
      rw [hfactor,
        finiteDimensionalFactorProjectionResidual_eq_hilbertSchmidtSq b X U]

/-- The source subspace generated by pulling an output projection back along
the adjoint of a finite-source feature map. -/
noncomputable def finiteSourceTargetProjectionAdjointRange
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : E →L[ℝ] H) (U : Submodule ℝ H) [U.HasOrthogonalProjection] :
    Submodule ℝ E :=
  LinearMap.range ((T.adjoint).toLinearMap.comp U.starProjection.toLinearMap)

/-- Pulling a finite-rank output projection back by the adjoint cannot
increase rank.  The output Hilbert space itself need not be finite
dimensional. -/
theorem finiteSourceTargetProjectionAdjointRange_finrank_le
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : E →L[ℝ] H) (U : Submodule ℝ H) [U.HasOrthogonalProjection]
    [FiniteDimensional ℝ U] :
    Module.finrank ℝ (finiteSourceTargetProjectionAdjointRange T U) ≤
      Module.finrank ℝ U := by
  change Module.finrank ℝ
      (LinearMap.range ((T.adjoint).toLinearMap.comp U.starProjection.toLinearMap)) ≤ _
  calc
    Module.finrank ℝ
        (LinearMap.range ((T.adjoint).toLinearMap.comp U.starProjection.toLinearMap)) =
        Module.finrank ℝ (U.map (T.adjoint).toLinearMap) := by
          rw [LinearMap.range_comp, Submodule.range_starProjection]
    _ ≤ Module.finrank ℝ U := Submodule.finrank_map_le _ _

/-- The adjoint-pulled source projection captures the part of the feature map
seen by an output projection.  Its source-side Hilbert--Schmidt residual is
bounded by the output-side residual.  This estimate is valid for an
infinite-dimensional output Hilbert space. -/
theorem finiteSourceTargetProjectionAdjointRange_hilbertSchmidtResidual_le
    {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (T : InitialAmplitudeEuclideanSpace n →L[ℝ] H)
    (U : Submodule ℝ H) [U.HasOrthogonalProjection] :
    euclideanBasisHilbertSchmidtNorm
        (T.comp (finiteSourceTargetProjectionAdjointRange T U)ᗮ.starProjection) ^ 2 ≤
      euclideanBasisHilbertSchmidtNorm
        ((ContinuousLinearMap.id ℝ H - U.starProjection).comp T) ^ 2 := by
  let V := finiteSourceTargetProjectionAdjointRange T U
  let _ : CompleteSpace V := FiniteDimensional.complete ℝ V
  letI : V.HasOrthogonalProjection := inferInstance
  let Q := Vᗮ.starProjection
  have himage (y : H) (hy : y ∈ U) : T.adjoint y ∈ V := by
    have hproj : U.starProjection y = y := U.starProjection_eq_self_iff.mpr hy
    have hmem : T.adjoint (U.starProjection y) ∈ V := by
      change T.adjoint (U.starProjection y) ∈
        LinearMap.range ((T.adjoint).toLinearMap.comp U.starProjection.toLinearMap)
      exact LinearMap.mem_range_self _ y
    simpa only [hproj] using hmem
  have hvanish (x : InitialAmplitudeEuclideanSpace n) :
      U.starProjection (T (Q x)) = 0 := by
    have hQmem : Q x ∈ Vᗮ := by
      exact Submodule.starProjection_apply_mem _ _
    have hperp : T (Q x) ∈ Uᗮ := by
      rw [U.mem_orthogonal']
      intro y hy
      calc
        inner ℝ (T (Q x)) y = inner ℝ (Q x) (T.adjoint y) :=
          (ContinuousLinearMap.adjoint_inner_right T (Q x) y).symm
        _ = 0 := (V.mem_orthogonal' (Q x)).mp hQmem (T.adjoint y) (himage y hy)
    have hzero : U.orthogonalProjectionOnto (T (Q x)) = 0 :=
      U.orthogonalProjectionOnto_eq_zero_iff.mpr hperp
    have hzero' : (U.orthogonalProjectionOnto (T (Q x)) : H) = 0 :=
      congrArg Subtype.val hzero
    simpa only [Submodule.starProjection_apply] using hzero'
  have hfactor : T.comp Q =
      ((ContinuousLinearMap.id ℝ H - U.starProjection).comp T).comp Q := by
    ext x
    change T (Q x) = T (Q x) - U.starProjection (T (Q x))
    rw [hvanish, sub_zero]
  have hnorm := euclideanBasisHilbertSchmidtNorm_comp_le_of_forall_norm_le
    ((ContinuousLinearMap.id ℝ H - U.starProjection).comp T) Q
    (fun x ↦ Vᗮ.norm_starProjection_apply_le x)
  have hleft_nonneg : 0 ≤ euclideanBasisHilbertSchmidtNorm
      (((ContinuousLinearMap.id ℝ H - U.starProjection).comp T).comp Q) := by
    unfold euclideanBasisHilbertSchmidtNorm
    exact norm_nonneg _
  have hright_nonneg : 0 ≤ euclideanBasisHilbertSchmidtNorm
      ((ContinuousLinearMap.id ℝ H - U.starProjection).comp T) := by
    unfold euclideanBasisHilbertSchmidtNorm
    exact norm_nonneg _
  have hsq := (sq_le_sq₀ hleft_nonneg hright_nonneg).mpr hnorm
  calc
    euclideanBasisHilbertSchmidtNorm (T.comp Q) ^ 2 =
        euclideanBasisHilbertSchmidtNorm
          (((ContinuousLinearMap.id ℝ H - U.starProjection).comp T).comp Q) ^ 2 := by
      rw [hfactor]
    _ ≤ euclideanBasisHilbertSchmidtNorm
        ((ContinuousLinearMap.id ℝ H - U.starProjection).comp T) ^ 2 := hsq

/-- Output-projection form of the finite-source ridge split.  First pull the
rank-`U` output projection back to the source via `range(T† P)`, then use the
finite-dimensional positive-covariance split there.  In particular, this
does not assume the target Hilbert space is finite dimensional. -/
theorem finiteSourceTargetProjectionRidgeSpectrum_le_rank_add_residual
    {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (T : InitialAmplitudeEuclideanSpace n →L[ℝ] H)
    (U : Submodule ℝ H) [U.HasOrthogonalProjection] [FiniteDimensional ℝ U]
    (C : InitialAmplitudeEuclideanSpace n →ₗ[ℝ] InitialAmplitudeEuclideanSpace n)
    (hC : C.IsPositive)
    (hCfactor : C = (T.adjoint).toLinearMap.comp T.toLinearMap)
    {ridge : ℝ} (hridge : 0 < ridge) :
    (∑ i : Fin (Module.finrank ℝ (InitialAmplitudeEuclideanSpace n)),
      hC.isSymmetric.eigenvalues rfl i /
        (hC.isSymmetric.eigenvalues rfl i + ridge)) ≤
      (Module.finrank ℝ U : ℝ) +
        euclideanBasisHilbertSchmidtNorm
          ((ContinuousLinearMap.id ℝ H - U.starProjection).comp T) ^ 2 / ridge := by
  let V := finiteSourceTargetProjectionAdjointRange T U
  let _ : CompleteSpace V := FiniteDimensional.complete ℝ V
  letI : V.HasOrthogonalProjection := inferInstance
  let Q := Vᗮ.starProjection
  let QL := Q.toLinearMap
  have hresidual :
      LinearMap.trace ℝ (InitialAmplitudeEuclideanSpace n)
          (QL.comp (C.comp QL)) =
        euclideanBasisHilbertSchmidtNorm (T.comp Q) ^ 2 := by
    rw [euclideanBasisHilbertSchmidtNorm_sq]
    rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin n) ℝ)]
    apply Finset.sum_congr rfl
    intro i hi
    change inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ i)
        (Q (C (Q (EuclideanSpace.basisFun (Fin n) ℝ i)))) = _
    calc
      inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ i)
          (Q (C (Q (EuclideanSpace.basisFun (Fin n) ℝ i)))) =
          inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ i)
            (Q (T.adjoint (T (Q (EuclideanSpace.basisFun (Fin n) ℝ i))))) := by
        simp only [hCfactor, LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
      _ = inner ℝ (Q (EuclideanSpace.basisFun (Fin n) ℝ i))
          (T.adjoint (T (Q (EuclideanSpace.basisFun (Fin n) ℝ i)))) :=
        (Submodule.inner_starProjection_left_eq_right (Vᗮ)
          (EuclideanSpace.basisFun (Fin n) ℝ i)
          (T.adjoint (T (Q (EuclideanSpace.basisFun (Fin n) ℝ i))))).symm
      _ = inner ℝ (T (Q (EuclideanSpace.basisFun (Fin n) ℝ i)))
          (T (Q (EuclideanSpace.basisFun (Fin n) ℝ i))) :=
        ContinuousLinearMap.adjoint_inner_right T
          (Q (EuclideanSpace.basisFun (Fin n) ℝ i))
          (T (Q (EuclideanSpace.basisFun (Fin n) ℝ i)))
      _ = ‖T (Q (EuclideanSpace.basisFun (Fin n) ℝ i))‖ ^ 2 :=
        real_inner_self_eq_norm_sq _
  have hsplit := finiteDimensionalPositiveCovarianceRidgeTrace_le_projectionResidual
    C hC V hridge
  have hsplit' :
      (∑ i : Fin (Module.finrank ℝ (InitialAmplitudeEuclideanSpace n)),
        hC.isSymmetric.eigenvalues rfl i /
          (hC.isSymmetric.eigenvalues rfl i + ridge)) ≤
        (Module.finrank ℝ V : ℝ) +
          euclideanBasisHilbertSchmidtNorm (T.comp Q) ^ 2 / ridge := by
    simpa only [Q, QL, V, hresidual] using hsplit
  have hrank := finiteSourceTargetProjectionAdjointRange_finrank_le T U
  have hrankReal : (Module.finrank ℝ V : ℝ) ≤ Module.finrank ℝ U := by
    exact_mod_cast hrank
  have hresidualNorm := finiteSourceTargetProjectionAdjointRange_hilbertSchmidtResidual_le T U
  have hresidualSq :
      euclideanBasisHilbertSchmidtNorm (T.comp Q) ^ 2 ≤
        euclideanBasisHilbertSchmidtNorm
          ((ContinuousLinearMap.id ℝ H - U.starProjection).comp T) ^ 2 := by
    simpa only [Q, V] using hresidualNorm
  calc
    (∑ i : Fin (Module.finrank ℝ (InitialAmplitudeEuclideanSpace n)),
        hC.isSymmetric.eigenvalues rfl i /
          (hC.isSymmetric.eigenvalues rfl i + ridge)) ≤
        (Module.finrank ℝ V : ℝ) +
          euclideanBasisHilbertSchmidtNorm (T.comp Q) ^ 2 / ridge := hsplit'
    _ ≤ (Module.finrank ℝ U : ℝ) +
        euclideanBasisHilbertSchmidtNorm
          ((ContinuousLinearMap.id ℝ H - U.starProjection).comp T) ^ 2 / ridge := by
      exact add_le_add hrankReal
        (div_le_div_of_nonneg_right hresidualSq hridge.le)

/-- The concrete source-Gram effective dimension is the spectral trace of
`T† T (T† T + μ I)⁻¹`.  This identifies the existing manuscript quantity
with the eigenvalue sum used by the finite-dimensional ridge split. -/
theorem finiteSourceRidgeEffectiveDimension_eq_gramEigenvalueSum
    {n : ℕ} (T : InitialAmplitudeEuclideanSpace n →L[ℝ]
      Lp ℝ 2 normalizedIntervalMeasure)
    (C : InitialAmplitudeEuclideanSpace n →ₗ[ℝ] InitialAmplitudeEuclideanSpace n)
    (hC : C.IsPositive)
    (hCfactor : C = (T.adjoint).toLinearMap.comp T.toLinearMap)
    {mu : ℝ} (hmu : 0 < mu) :
    finiteSourceRidgeEffectiveDimension T mu hmu =
      ∑ i : Fin (Module.finrank ℝ (InitialAmplitudeEuclideanSpace n)),
        hC.isSymmetric.eigenvalues rfl i /
          (hC.isSymmetric.eigenvalues rfl i + mu) := by
  let m := Module.finrank ℝ (InitialAmplitudeEuclideanSpace n)
  let b := hC.isSymmetric.eigenvectorBasis rfl
  let eigenvalue := hC.isSymmetric.eigenvalues rfl
  have heigen (i : Fin m) : C (b i) = eigenvalue i • b i := by
    dsimp [eigenvalue, b]
    exact hC.isSymmetric.apply_eigenvectorBasis rfl i
  have heigen_nonneg (i : Fin m) : 0 ≤ eigenvalue i := by
    dsimp [eigenvalue]
    exact hC.nonneg_eigenvalues rfl i
  have hsolve (i : Fin m) :
      C (finiteRankGramResolvent T mu hmu (b i)) +
        mu • finiteRankGramResolvent T mu hmu (b i) = b i := by
    rw [hCfactor]
    change T.adjoint (T (finiteRankGramResolvent T mu hmu (b i))) +
      mu • finiteRankGramResolvent T mu hmu (b i) = b i
    exact finiteRankGramResolvent_apply T hmu (b i)
  have hinnerEigen (i : Fin m) :
      inner ℝ (b i) (C (finiteRankGramResolvent T mu hmu (b i))) =
        eigenvalue i * inner ℝ (b i) (finiteRankGramResolvent T mu hmu (b i)) := by
    calc
      inner ℝ (b i) (C (finiteRankGramResolvent T mu hmu (b i))) =
          inner ℝ (C (b i)) (finiteRankGramResolvent T mu hmu (b i)) :=
        (hC.isSymmetric _ _).symm
      _ = inner ℝ (eigenvalue i • b i)
          (finiteRankGramResolvent T mu hmu (b i)) := by rw [heigen]
      _ = eigenvalue i * inner ℝ (b i) (finiteRankGramResolvent T mu hmu (b i)) := by
        rw [real_inner_smul_left]
  have hresolventInner (i : Fin m) :
      inner ℝ (b i) (finiteRankGramResolvent T mu hmu (b i)) =
        (eigenvalue i + mu)⁻¹ := by
    have hsolveInner :
        inner ℝ (b i) (C (finiteRankGramResolvent T mu hmu (b i))) +
          mu * inner ℝ (b i) (finiteRankGramResolvent T mu hmu (b i)) = 1 := by
      have hh := congrArg (fun x : InitialAmplitudeEuclideanSpace n ↦ inner ℝ (b i) x)
        (hsolve i)
      simpa only [inner_add_right, real_inner_smul_right, b.inner_eq_one] using hh
    have hdenom : 0 < eigenvalue i + mu :=
      add_pos_of_nonneg_of_pos (heigen_nonneg i) hmu
    have hmul :
        (eigenvalue i + mu) *
            inner ℝ (b i) (finiteRankGramResolvent T mu hmu (b i)) = 1 := by
      calc
        (eigenvalue i + mu) *
            inner ℝ (b i) (finiteRankGramResolvent T mu hmu (b i)) =
            eigenvalue i * inner ℝ (b i) (finiteRankGramResolvent T mu hmu (b i)) +
              mu * inner ℝ (b i) (finiteRankGramResolvent T mu hmu (b i)) := by ring
        _ = inner ℝ (b i) (C (finiteRankGramResolvent T mu hmu (b i))) +
            mu * inner ℝ (b i) (finiteRankGramResolvent T mu hmu (b i)) := by
          rw [← hinnerEigen]
        _ = 1 := hsolveInner
    field_simp [ne_of_gt hdenom]
    nlinarith [hmul]
  have hEDtrace :
      finiteSourceRidgeEffectiveDimension T mu hmu =
        LinearMap.trace ℝ (InitialAmplitudeEuclideanSpace n)
          (C.comp (finiteRankGramResolvent T mu hmu).toLinearMap) := by
    unfold finiteSourceRidgeEffectiveDimension
    calc
      (∑ k : Fin n, inner ℝ
          (T (finiteRankGramResolvent T mu hmu
            (EuclideanSpace.basisFun (Fin n) ℝ k)))
          (T (EuclideanSpace.basisFun (Fin n) ℝ k))) =
        ∑ k : Fin n, inner ℝ
          (finiteRankGramResolvent T mu hmu (EuclideanSpace.basisFun (Fin n) ℝ k))
          (C (EuclideanSpace.basisFun (Fin n) ℝ k)) := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [hCfactor]
        exact (ContinuousLinearMap.adjoint_inner_right T
          (finiteRankGramResolvent T mu hmu (EuclideanSpace.basisFun (Fin n) ℝ k))
          (T (EuclideanSpace.basisFun (Fin n) ℝ k))).symm
      _ = ∑ k : Fin n, inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ k)
          (C (finiteRankGramResolvent T mu hmu
            (EuclideanSpace.basisFun (Fin n) ℝ k))) := by
        apply Finset.sum_congr rfl
        intro k hk
        calc
          inner ℝ (finiteRankGramResolvent T mu hmu
              (EuclideanSpace.basisFun (Fin n) ℝ k))
              (C (EuclideanSpace.basisFun (Fin n) ℝ k)) =
              inner ℝ (C (finiteRankGramResolvent T mu hmu
                (EuclideanSpace.basisFun (Fin n) ℝ k)))
                (EuclideanSpace.basisFun (Fin n) ℝ k) := (hC.isSymmetric _ _).symm
          _ = inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ k)
              (C (finiteRankGramResolvent T mu hmu
                (EuclideanSpace.basisFun (Fin n) ℝ k))) := real_inner_comm _ _
      _ = LinearMap.trace ℝ (InitialAmplitudeEuclideanSpace n)
          (C.comp (finiteRankGramResolvent T mu hmu).toLinearMap) := by
        symm
        simpa only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe] using
          (LinearMap.trace_eq_sum_inner
            (C.comp (finiteRankGramResolvent T mu hmu).toLinearMap)
            (EuclideanSpace.basisFun (Fin n) ℝ))
  calc
    finiteSourceRidgeEffectiveDimension T mu hmu =
        LinearMap.trace ℝ (InitialAmplitudeEuclideanSpace n)
          (C.comp (finiteRankGramResolvent T mu hmu).toLinearMap) := hEDtrace
    _ = ∑ i : Fin m,
        inner ℝ (b i) (C (finiteRankGramResolvent T mu hmu (b i))) := by
      simpa only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe] using
        (LinearMap.trace_eq_sum_inner
          (C.comp (finiteRankGramResolvent T mu hmu).toLinearMap) b)
    _ = ∑ i : Fin m, eigenvalue i / (eigenvalue i + mu) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hinnerEigen, hresolventInner, div_eq_mul_inv]
    _ = ∑ i : Fin m,
        hC.isSymmetric.eigenvalues rfl i /
          (hC.isSymmetric.eigenvalues rfl i + mu) := by
      rfl

end MMNNTrain
