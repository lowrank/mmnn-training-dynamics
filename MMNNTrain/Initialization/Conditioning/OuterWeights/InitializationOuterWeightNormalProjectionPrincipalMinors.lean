import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightNormalProjectionCoordinatePositiveVolume
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
Principal-minor route to a quantitative normal-coordinate volume floor.

The compactified common-section covariance route needs a uniform lower bound
for one five-coordinate Gram determinant. Its economic finite-dimensional
input is the principal-minor identity for an idempotent projection: the
determinant of `id + t • P` depends only on the rank of `P`. The following
lemma packages that fact using Mathlib's `IsProj.eq_conj_prodMap`, so later
work need not repeat a spectral-theorem argument for every conditioning
environment.

The remaining step in this file's intended route is polynomial, rather than
pointwise: transfer the identity to `det (1 + X • P)` and apply
`Matrix.coeff_det_one_add_X_smul_eq_sum_minors` at degree five. For the
normal projector the resulting sum is `choose (finrank Vᗮ) 5`; positivity of
all Gram principal minors then gives a fixed five-coordinate volume floor.
-/

namespace MMNNTrain

open scoped BigOperators

set_option maxHeartbeats 1000000

noncomputable section

/-- An idempotent projection has the determinant polynomial of the identity
on its range and the zero map on its kernel. This scalar specialization is
the finite-dimensional algebraic core of the normal five-volume argument. -/
theorem LinearMap.det_id_add_smul_of_isProj
    {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (p : Submodule ℝ E) {f : E →ₗ[ℝ] E} (hf : LinearMap.IsProj p f) (t : ℝ) :
    LinearMap.det (LinearMap.id + t • f) = (1 + t) ^ Module.finrank ℝ p := by
  classical
  let e : (p × LinearMap.ker f) ≃ₗ[ℝ] E :=
    p.prodEquivOfIsCompl (LinearMap.ker f) hf.isCompl
  have hconj : f = e.conj (LinearMap.prodMap LinearMap.id 0) := by
    simpa only [e] using hf.eq_conj_prodMap
  have hsum : LinearMap.id + t • e.conj (LinearMap.prodMap LinearMap.id 0) =
      e.conj (LinearMap.prodMap ((1 + t) • LinearMap.id) LinearMap.id) := by
    rw [LinearEquiv.conj_apply, LinearEquiv.conj_apply]
    ext z
    have hz : z = e (e.symm z) := (e.apply_symm_apply z).symm
    rw [hz]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.prodMap_apply]
    simp only [e.symm_apply_apply]
    rw [← e.map_smul, ← e.map_add]
    congr 1
    ext <;> simp [add_smul]
  rw [hconj, hsum, LinearEquiv.conj_apply]
  calc
    LinearMap.det ((e : (p × LinearMap.ker f) →ₗ[ℝ] E) ∘ₗ
        (LinearMap.prodMap ((1 + t) • LinearMap.id) LinearMap.id) ∘ₗ e.symm) =
        LinearMap.det (LinearMap.prodMap ((1 + t) • LinearMap.id) LinearMap.id) := by
      exact LinearMap.det_conj
        (LinearMap.prodMap ((1 + t) • LinearMap.id) LinearMap.id) e
    _ = (1 + t) ^ Module.finrank ℝ p := by
      rw [LinearMap.det_prodMap]
      simp [LinearMap.det_smul]

/-- Coordinate-matrix form of the projection determinant identity. -/
theorem determinant_one_add_smul_of_projection
    {r : ℕ} (P : Matrix (Fin r) (Fin r) ℝ)
    (p : Submodule ℝ (Fin r → ℝ))
    (hP : LinearMap.IsProj p P.toLin') (t : ℝ) :
    Matrix.det (1 + t • P) = (1 + t) ^ Module.finrank ℝ p := by
  calc
    Matrix.det (1 + t • P) =
        Matrix.det (LinearMap.toMatrix' (LinearMap.id + t • P.toLin')) := by
          congr 1
          simp
    _ = LinearMap.det (LinearMap.id + t • P.toLin') :=
      LinearMap.det_toMatrix' _
    _ = (1 + t) ^ Module.finrank ℝ p :=
      LinearMap.det_id_add_smul_of_isProj p hP t

/-- The full principal-minor polynomial of a finite-dimensional projection
depends only on the dimension of its range. -/
theorem determinant_one_add_X_smul_of_projection
    {r : ℕ} (P : Matrix (Fin r) (Fin r) ℝ)
    (p : Submodule ℝ (Fin r → ℝ))
    (hP : LinearMap.IsProj p P.toLin') :
    Matrix.det ((1 : Matrix (Fin r) (Fin r) (Polynomial ℝ)) +
      (Polynomial.X : Polynomial ℝ) •
      P.map (Polynomial.C : ℝ →+* Polynomial ℝ)) =
      ((1 : Polynomial ℝ) + Polynomial.X) ^ Module.finrank ℝ p := by
  apply Polynomial.eq_of_infinite_eval_eq _ _
  refine Set.infinite_univ.mono ?_
  intro (t : ℝ) _
  simpa [eval_det, ← Matrix.smul_eq_mul_diagonal] using
    determinant_one_add_smul_of_projection P p hP t

/-- The degree-five principal minors of a projection sum to the binomial
coefficient determined by the rank of its range. -/
theorem sum_five_principal_minors_of_projection
    {r : ℕ} (P : Matrix (Fin r) (Fin r) ℝ)
    (p : Submodule ℝ (Fin r → ℝ))
    (hP : LinearMap.IsProj p P.toLin') :
    ∑ s ∈ Finset.univ.powersetCard 5,
      (P.submatrix (Subtype.val : s → Fin r) (Subtype.val : s → Fin r)).det =
        (Nat.choose (Module.finrank ℝ p) 5 : ℝ) := by
  rw [← Matrix.coeff_det_one_add_X_smul_eq_sum_minors,
    determinant_one_add_X_smul_of_projection P p hP]
  exact Polynomial.coeff_one_add_X_pow ℝ (Module.finrank ℝ p) 5

/-- Some five-coordinate principal minor of a projection is at least the
average principal-minor mass. This is purely finite and does not require an
adaptive coordinate choice after conditioning. -/
theorem exists_five_principal_minor_mul_choose_ge_of_projection
    {r : ℕ} (P : Matrix (Fin r) (Fin r) ℝ)
    (p : Submodule ℝ (Fin r → ℝ))
    (hP : LinearMap.IsProj p P.toLin') (hr : 5 ≤ r) :
    ∃ s ∈ Finset.univ.powersetCard 5,
      (Nat.choose (Module.finrank ℝ p) 5 : ℝ) ≤
        (Nat.choose r 5 : ℝ) *
          (P.submatrix (Subtype.val : s → Fin r) (Subtype.val : s → Fin r)).det := by
  classical
  let U : Finset (Finset (Fin r)) := Finset.univ.powersetCard 5
  let F : Finset (Fin r) → ℝ := fun s ↦
    (P.submatrix (Subtype.val : s → Fin r) (Subtype.val : s → Fin r)).det
  let S : ℝ := Nat.choose (Module.finrank ℝ p) 5
  let N : ℝ := Nat.choose r 5
  have hU : U.Nonempty := by
    dsimp only [U]
    exact Finset.powersetCard_nonempty.mpr (by simpa using hr)
  have hsum : ∑ s ∈ U, F s = S := by
    simpa only [U, F, S] using sum_five_principal_minors_of_projection P p hP
  by_contra h
  push_neg at h
  have hstrict : (∑ s ∈ U, N * F s) < ∑ _s ∈ U, S := by
    apply Finset.sum_lt_sum_of_nonempty hU
    intro s hs
    exact h s (by simpa only [U] using hs)
  have hleft : (∑ s ∈ U, N * F s) = N * S := by
    rw [← Finset.mul_sum, hsum]
  have hright : (∑ _s ∈ U, S) = N * S := by
    simp only [U, N, Finset.sum_const, Finset.card_powersetCard,
      nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  rw [hleft, hright] at hstrict
  exact lt_irrefl _ hstrict

/-- The elementary five-factor estimate behind the normal-volume constant.
Writing `d = 5 + k`, compare every factor of `(2 * d - 5).descFactorial 5`
with twice the matching factor of `d.descFactorial 5` and cancel `5!`. -/
theorem Nat.choose_two_mul_sub_five_le_32_choose (d : ℕ) (hd : 5 ≤ d) :
    Nat.choose (2 * d - 5) 5 ≤ 32 * Nat.choose d 5 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  have hleft₁ : 2 * k + 5 - 4 = 2 * k + 1 := by omega
  have hleft₂ : 2 * k + 5 - 3 = 2 * k + 2 := by omega
  have hleft₃ : 2 * k + 5 - 2 = 2 * k + 3 := by omega
  have hleft₄ : 2 * k + 5 - 1 = 2 * k + 4 := by omega
  have hright₁ : k + 5 - 4 = k + 1 := by omega
  have hright₂ : k + 5 - 3 = k + 2 := by omega
  have hright₃ : k + 5 - 2 = k + 3 := by omega
  have hright₄ : k + 5 - 1 = k + 4 := by omega
  have hproduct :
      (2 * k + 1) * (2 * k + 2) * (2 * k + 3) * (2 * k + 4) * (2 * k + 5) ≤
        (2 * (k + 1)) * (2 * (k + 2)) * (2 * (k + 3)) * (2 * (k + 4)) *
          (2 * (k + 5)) := by
    gcongr <;> omega
  have hdesc : (2 * k + 5).descFactorial 5 ≤ 32 * (k + 5).descFactorial 5 := by
    calc
      (2 * k + 5).descFactorial 5 =
          (2 * k + 1) * (2 * k + 2) * (2 * k + 3) * (2 * k + 4) * (2 * k + 5) := by
            simp [Nat.descFactorial, hleft₁, hleft₂, hleft₃, hleft₄]
            ring
      _ ≤ (2 * (k + 1)) * (2 * (k + 2)) * (2 * (k + 3)) * (2 * (k + 4)) *
          (2 * (k + 5)) := hproduct
      _ = 32 * (k + 5).descFactorial 5 := by
        simp [Nat.descFactorial, hright₁, hright₂, hright₃, hright₄]
        ring
  have hindex : 2 * (5 + k) - 5 = 2 * k + 5 := by omega
  rw [hindex]
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.factorial_pos 5)
  calc
    Nat.factorial 5 * Nat.choose (2 * k + 5) 5 = (2 * k + 5).descFactorial 5 :=
      (Nat.descFactorial_eq_factorial_mul_choose _ _).symm
    _ ≤ 32 * (k + 5).descFactorial 5 := by
      exact hdesc
    _ = Nat.factorial 5 * (32 * Nat.choose (5 + k) 5) := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      rw [Nat.add_comm k 5]
      ring

/-- If the ambient dimension is at most twice a five-margin normal rank, the
five-subset count loses at most the factor `32`. -/
theorem Nat.choose_le_32_choose_of_add_five_le_two_mul
    (r d : ℕ) (hr : 5 ≤ r) (hmargin : r + 5 ≤ 2 * d) :
    Nat.choose r 5 ≤ 32 * Nat.choose d 5 := by
  have hd : 5 ≤ d := by omega
  have hupper : r ≤ 2 * d - 5 := by omega
  calc
    Nat.choose r 5 ≤ Nat.choose (2 * d - 5) 5 := Nat.choose_le_choose 5 hupper
    _ ≤ 32 * Nat.choose d 5 := Nat.choose_two_mul_sub_five_le_32_choose d hd

/-- In standard Euclidean coordinates, the normal matrix is a projection onto
the coordinate image of `Vᗮ`. This is the bridge from the generic
principal-minor identity to the hidden-Taylor normal complement. -/
theorem outerWeightNormalProjectionMatrix_isProj
    (r : ℕ) (V : Submodule ℝ (OuterWeightRowEuclideanSpace r)) :
    LinearMap.IsProj ((Vᗮ).map (EuclideanSpace.equiv (Fin r) ℝ).toLinearMap)
      (outerWeightNormalProjectionMatrix r V).toLin' := by
  let _ : CompleteSpace (Vᗮ) := FiniteDimensional.complete ℝ (Vᗮ)
  change LinearMap.IsProj ((Vᗮ).map (EuclideanSpace.equiv (Fin r) ℝ).toLinearMap)
    (LinearMap.toMatrix'
      ((EuclideanSpace.equiv (Fin r) ℝ).toLinearMap.comp
        ((outerWeightNormalProjection r V).toLinearMap.comp
          (EuclideanSpace.equiv (Fin r) ℝ).symm.toLinearMap))).toLin'
  rw [Matrix.toLin'_toMatrix']
  constructor
  · intro x
    refine ⟨outerWeightNormalProjection r V
      ((EuclideanSpace.equiv (Fin r) ℝ).symm x), ?_, rfl⟩
    change (Vᗮ).starProjection _ ∈ Vᗮ
    exact Submodule.starProjection_apply_mem _ _
  · rintro _ ⟨x, hx, rfl⟩
    change (EuclideanSpace.equiv (Fin r) ℝ)
      ((Vᗮ).starProjection x) = (EuclideanSpace.equiv (Fin r) ℝ) x
    rw [Submodule.starProjection_eq_self_iff.mpr hx]

/-- The coordinate image of the normal complement has the same finite rank
as the normal complement itself. -/
theorem finrank_outerWeightNormalProjectionCoordinateRange
    (r : ℕ) (V : Submodule ℝ (OuterWeightRowEuclideanSpace r)) :
    Module.finrank ℝ ((Vᗮ).map (EuclideanSpace.equiv (Fin r) ℝ).toLinearMap) =
      Module.finrank ℝ Vᗮ := by
  apply LinearEquiv.finrank_map_eq

/-- An entry of the normal coordinate matrix is the corresponding entry of
the Gram matrix of the projected Euclidean coordinate vectors. -/
theorem outerWeightNormalProjectionMatrix_apply_eq_normalCoordinateGram
    (r : ℕ) (V : Submodule ℝ (OuterWeightRowEuclideanSpace r)) (i j : Fin r) :
    outerWeightNormalProjectionMatrix r V i j =
      inner ℝ
        (outerWeightNormalProjection r V (EuclideanSpace.basisFun (Fin r) ℝ i))
        (outerWeightNormalProjection r V (EuclideanSpace.basisFun (Fin r) ℝ j)) := by
  let _ : CompleteSpace (Vᗮ) := FiniteDimensional.complete ℝ (Vᗮ)
  let b : Fin r → OuterWeightRowEuclideanSpace r := EuclideanSpace.basisFun (Fin r) ℝ
  have hcoordinate : (EuclideanSpace.equiv (Fin r) ℝ) (b j) = Pi.single j 1 := by
    change (EuclideanSpace.equiv (Fin r) ℝ)
      ((EuclideanSpace.basisFun (Fin r) ℝ) j) = Pi.single j 1
    rw [EuclideanSpace.basisFun_apply]
    rfl
  have hcolumn := outerWeightNormalProjectionMatrix_mulVec r V (Pi.single j 1)
  have hcolumn' :
      (outerWeightNormalProjectionMatrix r V).mulVec (Pi.single j 1) =
        (EuclideanSpace.equiv (Fin r) ℝ)
          (outerWeightNormalProjection r V (b j)) := by
    calc
      (outerWeightNormalProjectionMatrix r V).mulVec (Pi.single j 1) =
          (outerWeightNormalProjectionMatrix r V).mulVec
            ((EuclideanSpace.equiv (Fin r) ℝ) (b j)) := by
              simpa only [hcoordinate] using
                (rfl : (outerWeightNormalProjectionMatrix r V).mulVec (Pi.single j 1) =
                  (outerWeightNormalProjectionMatrix r V).mulVec (Pi.single j 1))
      _ = (EuclideanSpace.equiv (Fin r) ℝ)
          (outerWeightNormalProjection r V
            ((EuclideanSpace.equiv (Fin r) ℝ).symm (Pi.single j 1))) := by
              rw [hcoordinate]
              exact hcolumn
      _ = (EuclideanSpace.equiv (Fin r) ℝ)
          (outerWeightNormalProjection r V (b j)) := by
            have hsymm : (EuclideanSpace.equiv (Fin r) ℝ).symm (Pi.single j 1) = b j := by
              rw [← hcoordinate]
              exact (EuclideanSpace.equiv (Fin r) ℝ).symm_apply_apply _
            rw [hsymm]
  rw [Matrix.mulVec_single_one] at hcolumn'
  have hentry : outerWeightNormalProjectionMatrix r V i j =
      inner ℝ (b i) (outerWeightNormalProjection r V (b j)) := by
    calc
      outerWeightNormalProjectionMatrix r V i j =
          ((EuclideanSpace.equiv (Fin r) ℝ)
            (outerWeightNormalProjection r V (b j))) i := congrFun hcolumn' i
      _ = inner ℝ (b i) (outerWeightNormalProjection r V (b j)) := by
        rw [EuclideanSpace.basisFun_inner]
        rfl
  have hfixed : (Vᗮ).starProjection ((Vᗮ).starProjection (b j)) =
      (Vᗮ).starProjection (b j) := by
    rw [Submodule.starProjection_eq_self_iff]
    exact Submodule.starProjection_apply_mem _ _
  have hselfAdjoint := Submodule.inner_starProjection_left_eq_right (Vᗮ)
    (b i) ((Vᗮ).starProjection (b j))
  change outerWeightNormalProjectionMatrix r V i j =
    inner ℝ ((Vᗮ).starProjection (b i)) ((Vᗮ).starProjection (b j))
  rw [hentry]
  simp only [outerWeightNormalProjection]
  simpa only [hfixed] using hselfAdjoint.symm

/-- Every principal submatrix of the normal coordinate matrix is the Gram
matrix of the corresponding family of projected coordinate vectors. -/
theorem outerWeightNormalProjectionMatrix_submatrix_eq_normalCoordinateGram
    (r : ℕ) (V : Submodule ℝ (OuterWeightRowEuclideanSpace r))
    (s : Finset (Fin r)) :
    (outerWeightNormalProjectionMatrix r V).submatrix
      (Subtype.val : s → Fin r) (Subtype.val : s → Fin r) =
      Matrix.gram ℝ (fun i : s ↦ outerWeightNormalProjection r V
        (EuclideanSpace.basisFun (Fin r) ℝ i)) := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.gram]
  exact outerWeightNormalProjectionMatrix_apply_eq_normalCoordinateGram r V i j

/-- Reindexing a five-element principal coordinate set by `Fin 5` turns its
principal minor into the determinant of the corresponding normal Gram. -/
theorem outerWeightNormalCoordinateGram_det_eq_principalMinor
    (r : ℕ) (V : Submodule ℝ (OuterWeightRowEuclideanSpace r))
    (s : Finset (Fin r)) (hs : s.card = 5) :
    (Matrix.gram ℝ (fun i : Fin 5 ↦ outerWeightNormalProjection r V
      (EuclideanSpace.basisFun (Fin r) ℝ (s.orderEmbOfFin hs i)))).det =
      ((outerWeightNormalProjectionMatrix r V).submatrix
        (Subtype.val : s → Fin r) (Subtype.val : s → Fin r)).det := by
  let e : Fin 5 ≃ s := (s.orderIsoOfFin hs).toEquiv
  have he (i : Fin 5) : (↑(e i) : Fin r) = s.orderEmbOfFin hs i := by
    rfl
  calc
    (Matrix.gram ℝ (fun i : Fin 5 ↦ outerWeightNormalProjection r V
      (EuclideanSpace.basisFun (Fin r) ℝ (s.orderEmbOfFin hs i)))).det =
        (Matrix.reindex e.symm e.symm ((outerWeightNormalProjectionMatrix r V).submatrix
          (Subtype.val : s → Fin r) (Subtype.val : s → Fin r))).det := by
            congr 1
            ext i j
            change inner ℝ
              (outerWeightNormalProjection r V
                (EuclideanSpace.basisFun (Fin r) ℝ (s.orderEmbOfFin hs i)))
              (outerWeightNormalProjection r V
                (EuclideanSpace.basisFun (Fin r) ℝ (s.orderEmbOfFin hs j))) =
                outerWeightNormalProjectionMatrix r V (↑(e i) : Fin r) (↑(e j) : Fin r)
            rw [← he i, ← he j]
            exact (outerWeightNormalProjectionMatrix_apply_eq_normalCoordinateGram r V
              (↑(e i) : Fin r) (↑(e j) : Fin r)).symm
    _ = ((outerWeightNormalProjectionMatrix r V).submatrix
      (Subtype.val : s → Fin r) (Subtype.val : s → Fin r)).det :=
        Matrix.det_reindex_self e.symm _

/-- The five-coordinate principal minors of the normal projection matrix
have total mass `choose (finrank Vᗮ) 5`. This is the exact finite identity
behind a uniform normal-coordinate volume floor. -/
theorem sum_five_principal_minors_outerWeightNormalProjectionMatrix
    (r : ℕ) (V : Submodule ℝ (OuterWeightRowEuclideanSpace r)) :
    ∑ s ∈ Finset.univ.powersetCard 5,
      ((outerWeightNormalProjectionMatrix r V).submatrix
        (Subtype.val : s → Fin r) (Subtype.val : s → Fin r)).det =
        (Nat.choose (Module.finrank ℝ Vᗮ) 5 : ℝ) := by
  rw [sum_five_principal_minors_of_projection
    (outerWeightNormalProjectionMatrix r V)
    ((Vᗮ).map (EuclideanSpace.equiv (Fin r) ℝ).toLinearMap)
    (outerWeightNormalProjectionMatrix_isProj r V),
    finrank_outerWeightNormalProjectionCoordinateRange]

/-- Above the ambient five-coordinate threshold, an injective coordinate
tuple captures at least the exact principal-minor average normal volume. -/
theorem exists_injective_outerWeightNormalCoordinates_mul_choose_ge
    (r : ℕ) (V : Submodule ℝ (OuterWeightRowEuclideanSpace r)) (hr : 5 ≤ r) :
    ∃ a : Fin 5 → Fin r, Function.Injective a ∧
      (Nat.choose (Module.finrank ℝ Vᗮ) 5 : ℝ) ≤ (Nat.choose r 5 : ℝ) *
        (Matrix.gram ℝ (fun i ↦ outerWeightNormalProjection r V
          (EuclideanSpace.basisFun (Fin r) ℝ (a i)))).det := by
  obtain ⟨s, hs, hminor⟩ := exists_five_principal_minor_mul_choose_ge_of_projection
    (outerWeightNormalProjectionMatrix r V)
    ((Vᗮ).map (EuclideanSpace.equiv (Fin r) ℝ).toLinearMap)
    (outerWeightNormalProjectionMatrix_isProj r V) hr
  have hcard : s.card = 5 := (Finset.mem_powersetCard.mp hs).2
  refine ⟨s.orderEmbOfFin hcard, (s.orderEmbOfFin hcard).injective, ?_⟩
  rw [outerWeightNormalCoordinateGram_det_eq_principalMinor r V s hcard]
  simpa only [finrank_outerWeightNormalProjectionCoordinateRange] using hminor

/-- The exact average selector and the five-factor binomial estimate give a
fixed normal-coordinate Gram determinant floor of `1 / 32`. -/
theorem exists_injective_outerWeightNormalCoordinates_one_div_32_le
    (r : ℕ) (V : Submodule ℝ (OuterWeightRowEuclideanSpace r)) (hr : 5 ≤ r)
    (hmargin : r + 5 ≤ 2 * Module.finrank ℝ Vᗮ) :
    ∃ a : Fin 5 → Fin r, Function.Injective a ∧ (1 / 32 : ℝ) ≤
      (Matrix.gram ℝ (fun i ↦ outerWeightNormalProjection r V
        (EuclideanSpace.basisFun (Fin r) ℝ (a i)))).det := by
  obtain ⟨a, ha, haverage⟩ :=
    exists_injective_outerWeightNormalCoordinates_mul_choose_ge r V hr
  refine ⟨a, ha, ?_⟩
  have hchooseNat : Nat.choose r 5 ≤ 32 * Nat.choose (Module.finrank ℝ Vᗮ) 5 :=
    Nat.choose_le_32_choose_of_add_five_le_two_mul r (Module.finrank ℝ Vᗮ) hr hmargin
  have hchoose : (Nat.choose r 5 : ℝ) ≤ 32 * (Nat.choose (Module.finrank ℝ Vᗮ) 5 : ℝ) := by
    exact_mod_cast hchooseNat
  have hdenom : 0 < (Nat.choose r 5 : ℝ) := by
    exact_mod_cast Nat.choose_pos hr
  have hratio : (1 / 32 : ℝ) ≤
      (Nat.choose (Module.finrank ℝ Vᗮ) 5 : ℝ) / (Nat.choose r 5 : ℝ) := by
    apply (le_div_iff₀ hdenom).2
    nlinarith
  have haverage' : (Nat.choose (Module.finrank ℝ Vᗮ) 5 : ℝ) /
      (Nat.choose r 5 : ℝ) ≤
        (Matrix.gram ℝ (fun i ↦ outerWeightNormalProjection r V
          (EuclideanSpace.basisFun (Fin r) ℝ (a i)))).det := by
    apply (div_le_iff₀ hdenom).2
    simpa only [mul_comm] using haverage
  exact hratio.trans haverage'

/-- At the manuscript rank threshold, the hidden-Taylor normal complement has
a fixed five-coordinate Gram determinant at least `1 / 32`. -/
theorem exists_injective_outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinates_one_div_32_le
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (hrank : 2 * (M + 3) < r) :
    ∃ a : Fin 5 → Fin r, Function.Injective a ∧ (1 / 32 : ℝ) ≤
      (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateGram n r M e a).det := by
  let V := outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e
  have hphase : Module.finrank ℝ V ≤ M + 1 := by
    simpa only [V] using finrank_outerWeightMatrixEnvironmentHiddenTaylorSubspace_le n r M e
  have hnormal : r - (M + 1) ≤ Module.finrank ℝ Vᗮ :=
    finrank_orthogonal_ge_sub_of_finrank_le r (M + 1) V hphase
  have hr : 5 ≤ r := by omega
  have hmargin : r + 5 ≤ 2 * Module.finrank ℝ Vᗮ := by omega
  obtain ⟨a, ha, hdet⟩ :=
    exists_injective_outerWeightNormalCoordinates_one_div_32_le r V hr hmargin
  refine ⟨a, ha, ?_⟩
  simpa only [outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateGram, V] using hdet

/-- The existing measurable normal-volume charts cover every exposed
environment at the explicit threshold `1 / 32`. -/
theorem
    univ_subset_iUnion_hiddenTaylorNormalVolumeChart_one_div_32
    (n r M : ℕ) (hrank : 2 * (M + 3) < r) :
    (Set.univ : Set (OuterWeightMatrixEnvironment n r)) ⊆
      ⋃ a : Fin 5 → Fin r,
        outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateVolumeChart n r M a (1 / 32) := by
  intro e _
  obtain ⟨a, _ha, hdet⟩ :=
    exists_injective_outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinates_one_div_32_le
      n r M e hrank
  apply Set.mem_iUnion.2
  refine ⟨a, ?_⟩
  exact hdet

end

end MMNNTrain
