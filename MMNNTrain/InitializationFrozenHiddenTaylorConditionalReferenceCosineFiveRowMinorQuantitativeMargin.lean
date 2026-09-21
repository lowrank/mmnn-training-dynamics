import MMNNTrain.FiniteFiveGramEigenvalueLowerBound
import MMNNTrain.FiniteRankCodomainGramIntertwining
import MMNNTrain.InitializationFrozenHiddenTaylorConditionalReferenceCosineFiveRowMinor

/-!
The quantitative determinant-to-singular-margin bridge for one selected
reference-cosine five-row minor.

A positive determinant floor and trace ceiling for the literal row Gram give
an explicit fifth singular-value floor.  This is finite-dimensional algebra:
it introduces neither compactness nor a probability estimate.
-/

namespace MMNNTrain

noncomputable section

/-- The selected reference-cosine row Gram is positive semidefinite. -/
theorem frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram_posSemidef
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (v : ℝ → ℝ)
    (hv : Continuous v)
    (s : Fin 5 → Fin n) :
    (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
      (n := n) (r := r) (M := M) e v hv s).PosSemidef := by
  unfold frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose
      (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix
        (n := n) (r := r) (M := M) e v hv s)

/-- The selected reference-cosine map followed by its adjoint is exactly its
literal row-Gram Euclidean realization. -/
theorem frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMap_comp_adjoint_eq_Gram
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (v : ℝ → ℝ) (hv : Continuous v)
    (s : Fin 5 → Fin n) :
    frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMap
        (n := n) (r := r) (M := M) e v hv s ∘ₗ
      (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMap
        (n := n) (r := r) (M := M) e v hv s).adjoint =
      (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
        (n := n) (r := r) (M := M) e v hv s).toEuclideanLin := by
  rw [frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMap,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  rw [← Matrix.toLpLin_mul, Matrix.conjTranspose_eq_transpose_of_trivial]
  rfl

/-- The finite determinant/trace estimate gives a common lower bound on all
row-Gram eigenvalues of the selected reference-cosine minor. -/
theorem frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram_eigenvalue_lower_of_det_trace
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (v : ℝ → ℝ) (hv : Continuous v)
    (s : Fin 5 → Fin n) {delta traceCap : ℝ}
    (hdet : delta ≤ (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
      (n := n) (r := r) (M := M) e v hv s).det)
    (htrace : (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
      (n := n) (r := r) (M := M) e v hv s).trace ≤ traceCap)
    (htraceCap : 0 < traceCap) (i : Fin 5) :
    delta / traceCap ^ 4 ≤
      (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram_posSemidef
        (M := M) e v hv s).isHermitian.eigenvalues i := by
  exact Matrix.eigenvalue_lower_fin_five_of_posSemidef_det_lower_trace_upper
    (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
      (n := n) (r := r) (M := M) e v hv s)
    (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram_posSemidef e v hv s)
    hdet htrace htraceCap i

private theorem inner_matrix_toEuclideanLin_self_eq_dotProduct
    (G : Matrix (Fin 5) (Fin 5) ℝ) (y : EuclideanSpace ℝ (Fin 5)) :
    inner ℝ y (G.toEuclideanLin y) =
      dotProduct (fun i ↦ y i) (G.mulVec fun i ↦ y i) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply]
  simp only [star_trivial]
  change G.mulVec y.ofLp ⬝ᵥ y.ofLp = y.ofLp ⬝ᵥ G.mulVec y.ofLp
  rw [dotProduct_comm]

private theorem matrix_quadratic_lower_toEuclideanLin
    (G : Matrix (Fin 5) (Fin 5) ℝ) (hG : G.PosSemidef) {delta traceCap : ℝ}
    (hdet : delta ≤ G.det) (htrace : G.trace ≤ traceCap) (htraceCap : 0 < traceCap)
    (y : EuclideanSpace ℝ (Fin 5)) :
    (delta / traceCap ^ 4) * ‖y‖ ^ 2 ≤ inner ℝ y (G.toEuclideanLin y) := by
  have hquadratic := Matrix.quadratic_lower_fin_five_of_posSemidef_det_lower_trace_upper
    G hG hdet htrace htraceCap (fun i ↦ y i)
  rw [inner_matrix_toEuclideanLin_self_eq_dotProduct]
  calc
    (delta / traceCap ^ 4) * ‖y‖ ^ 2 =
        (delta / traceCap ^ 4) * ∑ i, (y i) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
    _ = (delta / traceCap ^ 4) * dotProduct (fun i ↦ y i) (fun i ↦ y i) := by
      simp only [dotProduct, pow_two]
    _ ≤ dotProduct (fun i ↦ y i) (G.mulVec fun i ↦ y i) := hquadratic

/-- A positive row-Gram determinant floor and trace ceiling give the explicit
fifth singular-value margin for the selected reference-cosine minor. -/
theorem
frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMap_singularValue_four_lower_of_det_trace
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (v : ℝ → ℝ) (hv : Continuous v)
    (s : Fin 5 → Fin n) {delta traceCap sigma : ℝ} (hdelta : 0 < delta)
    (hdet : delta ≤ (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
      (n := n) (r := r) (M := M) e v hv s).det)
    (htrace : (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
      (n := n) (r := r) (M := M) e v hv s).trace ≤ traceCap)
    (htraceCap : 0 < traceCap) (hsigma : 0 < sigma)
    (hsigmaSq : sigma ^ 2 ≤ delta / traceCap ^ 4) :
    sigma ≤ LinearMap.singularValues
      (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMap
        (n := n) (r := r) (M := M) e v hv s) 4 := by
  let L : InitialAmplitudeEuclideanSpace n →ₗ[ℝ] EuclideanSpace ℝ (Fin 5) :=
    frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMap
      (n := n) (r := r) (M := M) e v hv s
  let G : Matrix (Fin 5) (Fin 5) ℝ :=
    frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
      (n := n) (r := r) (M := M) e v hv s
  have hdetPos : 0 < G.det := lt_of_lt_of_le hdelta hdet
  have hsingularPos : 0 < L.singularValues 4 := by
    simpa only [L, G] using
      frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMap_singularValue_four_pos_of_det_pos
        e v hv s hdetPos
  have hrange : 4 < Module.finrank ℝ L.range :=
    L.singularValues_pos_iff_lt_finrank_range.mp hsingularPos
  have hdim : 5 ≤ Module.finrank ℝ (InitialAmplitudeEuclideanSpace n) :=
    Nat.succ_le_iff.mpr (hrange.trans_le (LinearMap.finrank_range_le L))
  let x : InitialAmplitudeEuclideanSpace n :=
    L.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl (Fin.castLE hdim (4 : Fin 5))
  have hx : (L.adjoint ∘ₗ L) x = L.singularValues 4 ^ 2 • x := by
    dsimp [x]
    change (L.adjoint ∘ₗ L)
        (L.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl (Fin.castLE hdim (4 : Fin 5))) =
      L.singularValues 4 ^ 2 •
        L.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl (Fin.castLE hdim (4 : Fin 5))
    rw [L.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis rfl]
    rw [← L.sq_singularValues_fin rfl]
    simp only [Fin.val_castLE]
    simp [RCLike.ofReal_real_eq_id]
  have hxne : x ≠ 0 := by
    dsimp [x]
    exact L.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl |>.orthonormal.ne_zero _
  have hsingularSqPos : 0 < L.singularValues 4 ^ 2 := sq_pos_of_pos hsingularPos
  have hyne : L x ≠ 0 :=
    map_ne_zero_of_adjoint_comp_self_eigenvector_of_pos L hsingularSqPos hxne hx
  have hcodomainEigen : (L ∘ₗ L.adjoint) (L x) = L.singularValues 4 ^ 2 • L x :=
    map_adjoint_comp_self_eigenvector_to_self_comp_adjoint L hx
  have hGram : L ∘ₗ L.adjoint = G.toEuclideanLin := by
    simpa only [L, G] using
      frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMap_comp_adjoint_eq_Gram
        e v hv s
  have hquadratic : (delta / traceCap ^ 4) * ‖L x‖ ^ 2 ≤
      inner ℝ (L x) (G.toEuclideanLin (L x)) := by
    apply matrix_quadratic_lower_toEuclideanLin G
    · simpa only [G] using
        frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram_posSemidef e v hv s
    · simpa only [G] using hdet
    · simpa only [G] using htrace
    · exact htraceCap
  have hsingularSq : delta / traceCap ^ 4 ≤ L.singularValues 4 ^ 2 := by
    have hnormPos : 0 < ‖L x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hyne)
    apply le_of_mul_le_mul_right _ hnormPos
    calc
      (delta / traceCap ^ 4) * ‖L x‖ ^ 2 ≤ inner ℝ (L x) (G.toEuclideanLin (L x)) :=
        hquadratic
      _ = inner ℝ (L x) ((L ∘ₗ L.adjoint) (L x)) := by rw [hGram]
      _ = inner ℝ (L x) (L.singularValues 4 ^ 2 • L x) := by rw [hcodomainEigen]
      _ = L.singularValues 4 ^ 2 * ‖L x‖ ^ 2 := by
        rw [inner_smul_right, real_inner_self_eq_norm_sq]
  apply (sq_le_sq₀ hsigma.le (L.singularValues_nonneg 4)).mp
  exact hsigmaSq.trans hsingularSq

end

end MMNNTrain
