import MMNNTrain.Scaffold.LinearAlgebra.FiniteFiveGramEigenvalueLowerBound
import MMNNTrain.Scaffold.LinearAlgebra.FiniteRankCodomainGramIntertwining
import MMNNTrain.Paper.SurrogateFiveNondegeneracy

/-!
The quantitative determinant-to-singular-value bridge for the exact
cosine-kernel-adapted analysis map.

The adapted Gram is a literal row Gram.  Unit bounds on the input tests and
the frozen sine section give trace at most five, so a determinant floor
`delta` yields the explicit fifth singular-value floor `sqrt (delta / 5^4)`.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The exact adapted row Gram is positive semidefinite. -/
theorem frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram_posSemidef
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r)
    (v : ℝ → ℝ) (hv : Continuous v)
    (phi : Fin 5 → Lp ℝ 2 normalizedIntervalMeasure) :
    (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
      (n := n) (r := r) (M := M) e v hv phi).PosSemidef := by
  unfold frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose
      (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMatrix
        (n := n) (r := r) (M := M) e v hv phi)

/-- The adapted analysis map followed by its adjoint is its row Gram. -/
theorem frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMap_comp_adjoint_eq_Gram
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r)
    (v : ℝ → ℝ) (hv : Continuous v)
    (phi : Fin 5 → Lp ℝ 2 normalizedIntervalMeasure) :
    frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMap
        (n := n) (r := r) (M := M) e v hv phi ∘ₗ
      (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMap
        (n := n) (r := r) (M := M) e v hv phi).adjoint =
      (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
        (n := n) (r := r) (M := M) e v hv phi).toEuclideanLin := by
  rw [frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMap,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  rw [← Matrix.toLpLin_mul, Matrix.conjTranspose_eq_transpose_of_trivial]
  rfl

/-- A unit input test and unit section give the standard normalized entry
bound for the adapted analysis matrix. -/
theorem abs_frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMatrix_le_inv_sqrt
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (v : ℝ → ℝ) (hv : Continuous v)
    (phi : Fin 5 → Lp ℝ 2 normalizedIntervalMeasure)
    (hphi : ∀ i, ‖phi i‖ ≤ 1)
    (hsection : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |v x| ≤ 1)
    (i : Fin 5) (k : Fin n) :
    |frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMatrix
      (n := n) (r := r) (M := M) e v hv phi i k| ≤ (Real.sqrt (n : ℝ))⁻¹ := by
  let f := frozenHiddenTaylorConditionalCosineCovariance n r M e (phi i)
  let g := frozenHiddenTaylorConditionalSineSectionL2 n r M e v hv k
  have hf : ‖f‖ ≤ 1 := by
    calc
      ‖f‖ ≤ ‖frozenHiddenTaylorConditionalCosineCovariance n r M e‖ * ‖phi i‖ :=
        (frozenHiddenTaylorConditionalCosineCovariance n r M e).le_opNorm _
      _ ≤ 1 * 1 := mul_le_mul
        (norm_frozenHiddenTaylorConditionalCosineCovariance_le_one hn r M e)
        (hphi i) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hg : ‖g‖ ≤ 1 :=
    frozenHiddenTaylorConditionalSineSectionL2_norm_le_of_bound
      n r M e v hv (by norm_num) hsection k
  have hinner : |inner ℝ f g| ≤ 1 := by
    calc
      |inner ℝ f g| ≤ ‖f‖ * ‖g‖ := abs_real_inner_le_norm _ _
      _ ≤ 1 * 1 := mul_le_mul hf hg (norm_nonneg _) zero_le_one
      _ = 1 := by norm_num
  have hsqrt : 0 ≤ Real.sqrt (1 / 3 : ℝ) := Real.sqrt_nonneg _
  have hsqrt_le : Real.sqrt (1 / 3 : ℝ) ≤ 1 := by
    rw [Real.sqrt_le_one]
    norm_num
  have hinv : 0 ≤ (Real.sqrt (n : ℝ))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  change |Real.sqrt (1 / 3 : ℝ) * (Real.sqrt (n : ℝ))⁻¹ * inner ℝ f g| ≤ _
  rw [abs_mul, abs_mul, abs_of_nonneg hsqrt, abs_of_nonneg hinv]
  calc
    Real.sqrt (1 / 3 : ℝ) * (Real.sqrt (n : ℝ))⁻¹ * |inner ℝ f g| =
        (Real.sqrt (1 / 3 : ℝ) * |inner ℝ f g|) *
          (Real.sqrt (n : ℝ))⁻¹ := by ring
    _ ≤ (1 * 1) * (Real.sqrt (n : ℝ))⁻¹ := by gcongr
    _ = (Real.sqrt (n : ℝ))⁻¹ := by ring

/-- Every diagonal entry of the adapted row Gram is at most one under unit
test and section bounds. -/
theorem frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram_diagonal_le_one
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (v : ℝ → ℝ) (hv : Continuous v)
    (phi : Fin 5 → Lp ℝ 2 normalizedIntervalMeasure)
    (hphi : ∀ i, ‖phi i‖ ≤ 1)
    (hsection : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |v x| ≤ 1)
    (i : Fin 5) :
    frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
      (n := n) (r := r) (M := M) e v hv phi i i ≤ 1 := by
  let A := frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMatrix
    (n := n) (r := r) (M := M) e v hv phi
  have hnreal : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hentry (k : Fin n) : |A i k| ≤ (Real.sqrt (n : ℝ))⁻¹ := by
    dsimp only [A]
    exact abs_frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMatrix_le_inv_sqrt
      hn e v hv phi hphi hsection i k
  have hterm (k : Fin n) : A i k * A i k ≤ (n : ℝ)⁻¹ := by
    calc
      A i k * A i k = |A i k| ^ 2 := by rw [sq_abs]; ring
      _ ≤ ((Real.sqrt (n : ℝ))⁻¹) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (hentry k) 2
      _ = (n : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt hnreal.le]
  change (∑ k, A i k * A i k) ≤ 1
  calc
    ∑ k, A i k * A i k ≤ ∑ _ : Fin n, (n : ℝ)⁻¹ :=
      Finset.sum_le_sum fun k _ ↦ hterm k
    _ = (n : ℝ) * (n : ℝ)⁻¹ := by simp
    _ = 1 := mul_inv_cancel₀ (ne_of_gt hnreal)

/-- Unit input tests and a unit section give the fixed trace cap five for the
adapted Gram. -/
theorem trace_frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram_le_five
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (v : ℝ → ℝ) (hv : Continuous v)
    (phi : Fin 5 → Lp ℝ 2 normalizedIntervalMeasure)
    (hphi : ∀ i, ‖phi i‖ ≤ 1)
    (hsection : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |v x| ≤ 1) :
    Matrix.trace (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
      (n := n) (r := r) (M := M) e v hv phi) ≤ 5 := by
  let G := frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
    (n := n) (r := r) (M := M) e v hv phi
  have hdiagonal (i : Fin 5) : G i i ≤ 1 := by
    dsimp only [G]
    exact frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram_diagonal_le_one
      hn e v hv phi hphi hsection i
  change (∑ i : Fin 5, G i i) ≤ 5
  calc
    ∑ i : Fin 5, G i i ≤ ∑ _ : Fin 5, 1 :=
      Finset.sum_le_sum fun i _ ↦ hdiagonal i
    _ = 5 := by norm_num

private theorem adapted_inner_matrix_toEuclideanLin_self_eq_dotProduct
    (G : Matrix (Fin 5) (Fin 5) ℝ) (y : EuclideanSpace ℝ (Fin 5)) :
    inner ℝ y (G.toEuclideanLin y) =
      dotProduct (fun i ↦ y i) (G.mulVec fun i ↦ y i) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply]
  simp only [star_trivial]
  change G.mulVec y.ofLp ⬝ᵥ y.ofLp = y.ofLp ⬝ᵥ G.mulVec y.ofLp
  rw [dotProduct_comm]

private theorem adapted_matrix_quadratic_lower_toEuclideanLin
    (G : Matrix (Fin 5) (Fin 5) ℝ) (hG : G.PosSemidef) {delta : ℝ}
    (hdet : delta ≤ G.det) (htrace : G.trace ≤ 5)
    (y : EuclideanSpace ℝ (Fin 5)) :
    (delta / 5 ^ 4) * ‖y‖ ^ 2 ≤ inner ℝ y (G.toEuclideanLin y) := by
  have hquadratic := Matrix.quadratic_lower_fin_five_of_posSemidef_det_lower_trace_upper
    G hG hdet htrace (by norm_num) (fun i ↦ y i)
  rw [adapted_inner_matrix_toEuclideanLin_self_eq_dotProduct]
  calc
    (delta / 5 ^ 4) * ‖y‖ ^ 2 =
        (delta / 5 ^ 4) * ∑ i, (y i) ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq]
    _ = (delta / 5 ^ 4) * dotProduct (fun i ↦ y i) (fun i ↦ y i) := by
      simp only [dotProduct, pow_two]
    _ ≤ dotProduct (fun i ↦ y i) (G.mulVec fun i ↦ y i) := hquadratic

/-- A determinant floor for the unit-bounded adapted Gram gives the explicit
fifth singular-value margin with denominator `5^4`. -/
theorem
frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMap_singularValue_four_lower_of_det
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (v : ℝ → ℝ) (hv : Continuous v)
    (phi : Fin 5 → Lp ℝ 2 normalizedIntervalMeasure)
    (hphi : ∀ i, ‖phi i‖ ≤ 1)
    (hsection : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |v x| ≤ 1)
    {delta sigma : ℝ} (hdelta : 0 < delta)
    (hdet : delta ≤ (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
      (n := n) (r := r) (M := M) e v hv phi).det)
    (hsigma : 0 < sigma) (hsigmaSq : sigma ^ 2 ≤ delta / 5 ^ 4) :
    sigma ≤ LinearMap.singularValues
      (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMap
        (n := n) (r := r) (M := M) e v hv phi) 4 := by
  let L : InitialAmplitudeEuclideanSpace n →ₗ[ℝ] EuclideanSpace ℝ (Fin 5) :=
    frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMap
      (n := n) (r := r) (M := M) e v hv phi
  let G : Matrix (Fin 5) (Fin 5) ℝ :=
    frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
      (n := n) (r := r) (M := M) e v hv phi
  have hdetPos : 0 < G.det := lt_of_lt_of_le hdelta hdet
  have hsingularPos : 0 < L.singularValues 4 := by
    simpa only [L, G] using
      frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMap_singularValue_four_pos_of_det_pos
        e v hv phi hdetPos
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
      frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMap_comp_adjoint_eq_Gram
        e v hv phi
  have htrace : G.trace ≤ 5 := by
    simpa only [G] using
      trace_frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram_le_five
        hn e v hv phi hphi hsection
  have hquadratic : (delta / 5 ^ 4) * ‖L x‖ ^ 2 ≤
      inner ℝ (L x) (G.toEuclideanLin (L x)) := by
    apply adapted_matrix_quadratic_lower_toEuclideanLin G
    · simpa only [G] using
        frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram_posSemidef e v hv phi
    · simpa only [G] using hdet
    · exact htrace
  have hsingularSq : delta / 5 ^ 4 ≤ L.singularValues 4 ^ 2 := by
    have hnormPos : 0 < ‖L x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hyne)
    apply le_of_mul_le_mul_right _ hnormPos
    calc
      (delta / 5 ^ 4) * ‖L x‖ ^ 2 ≤ inner ℝ (L x) (G.toEuclideanLin (L x)) :=
        hquadratic
      _ = inner ℝ (L x) ((L ∘ₗ L.adjoint) (L x)) := by rw [hGram]
      _ = inner ℝ (L x) (L.singularValues 4 ^ 2 • L x) := by rw [hcodomainEigen]
      _ = L.singularValues 4 ^ 2 * ‖L x‖ ^ 2 := by
        rw [inner_smul_right, real_inner_self_eq_norm_sq]
  apply (sq_le_sq₀ hsigma.le (L.singularValues_nonneg 4)).mp
  exact hsigmaSq.trans hsingularSq

/-- The preceding quantitative margin specialized to the five orthonormal
trigonometric tests used in the main argument. -/
theorem
frozenHiddenTaylorConditionalCosineKernelAdaptedFiveAnalysisMap_singularValue_four_lower_of_det
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (v : ℝ → ℝ) (hv : Continuous v)
    (hsection : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |v x| ≤ 1)
    {delta sigma : ℝ} (hdelta : 0 < delta)
    (hdet : delta ≤ (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
      (n := n) (r := r) (M := M) e v hv trigonometricFiveTests).det)
    (hsigma : 0 < sigma) (hsigmaSq : sigma ^ 2 ≤ delta / 5 ^ 4) :
    sigma ≤ LinearMap.singularValues
      (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMap
        (n := n) (r := r) (M := M) e v hv trigonometricFiveTests) 4 := by
  apply
    frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMap_singularValue_four_lower_of_det
      hn e v hv trigonometricFiveTests
      (fun i ↦ (orthonormal_trigonometricFiveTests.norm_eq_one i).le)
      hsection hdelta hdet hsigma hsigmaSq

end

end MMNNTrain
