import MMNNTrain.FiniteMatrixGramProjectorExact
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
Finite column selectors for variable-rank real matrices.  Indexing a selected
column family by a finite tuple avoids dependent finite-set coercions.
-/

namespace MMNNTrain

noncomputable section

/-- The matrix formed from an ordered finite tuple of columns. -/
def selectedColumns {r n q : ℕ} (T : Matrix (Fin r) (Fin n) ℝ)
    (a : Fin q → Fin n) : Matrix (Fin r) (Fin q) ℝ :=
  T.submatrix id a

/-- A rectangular real Gram determinant is nonzero exactly when its columns are independent. -/
theorem matrixGramDet_ne_zero_iff_linearIndependent_cols {r q : ℕ}
    (B : Matrix (Fin r) (Fin q) ℝ) :
    ((B.transpose * B).det ≠ 0 ↔ LinearIndependent ℝ B.col) := by
  let e : (Fin r → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin r) :=
    (WithLp.linearEquiv 2 ℝ (Fin r → ℝ)).symm.toLinearMap
  have hColumns : B.transpose = B.col := by rfl
  have hGram : Matrix.gram ℝ (fun j ↦ e (B.col j)) = B.transpose * B := by
    ext i j
    rw [← hColumns]
    simpa [e] using (inner_matrix_col_col B B i j)
  have hIndependent : LinearIndependent ℝ (fun j ↦ e (B.col j)) ↔ LinearIndependent ℝ B.col := by
    change LinearIndependent ℝ (e ∘ B.col) ↔ LinearIndependent ℝ B.col
    exact e.linearIndependent_iff_of_injOn (WithLp.toLp_injective 2).injOn
  rw [← hGram, Matrix.det_gram_ne_zero_iff_linearIndependent]
  exact hIndependent

/-- A finite ordered column tuple has full Gram rank and cannot be extended by any source column. -/
def ValidGramSelection {r n q : ℕ} (T : Matrix (Fin r) (Fin n) ℝ)
    (a : Fin q → Fin n) : Prop :=
  ((selectedColumns T a).transpose * selectedColumns T a).det ≠ 0 ∧
    ∀ j : Fin n,
      ((selectedColumns T (Fin.snoc a j)).transpose * selectedColumns T (Fin.snoc a j)).det = 0

/-- Selecting a fixed finite tuple of columns preserves measurability. -/
theorem measurable_selectedColumns {E : Type*} [MeasurableSpace E] {r n q : ℕ}
    (T : E → Matrix (Fin r) (Fin n) ℝ) (hT : Measurable T) (a : Fin q → Fin n) :
    Measurable fun e ↦ selectedColumns (T e) a := by
  refine measurable_pi_lambda _ fun i ↦ measurable_pi_lambda _ fun j ↦ ?_
  exact hT.eval_matrix (i := i) (j := a j)

/-- The measurable nonzero-Gram set associated with one ordered column tuple. -/
def matrixGramSelectionNonsingularSet {E : Type*} {r n q : ℕ}
    (T : E → Matrix (Fin r) (Fin n) ℝ) (a : Fin q → Fin n) : Set E :=
  matrixGramNonsingularSet r q (fun e ↦ selectedColumns (T e) a)

/-- A fixed selected-column Gram stratum is measurable. -/
theorem measurableSet_matrixGramSelectionNonsingularSet {E : Type*} [MeasurableSpace E]
    {r n q : ℕ} (T : E → Matrix (Fin r) (Fin n) ℝ) (hT : Measurable T)
    (a : Fin q → Fin n) :
    MeasurableSet (matrixGramSelectionNonsingularSet T a) :=
  measurableSet_matrixGramNonsingularSet r q _ (measurable_selectedColumns T hT a)

/-- The stratum on which an ordered column tuple is maximal for Gram nonsingularity. -/
def matrixGramSelectionStratum {E : Type*} {r n q : ℕ}
    (T : E → Matrix (Fin r) (Fin n) ℝ) (a : Fin q → Fin n) : Set E :=
  matrixGramSelectionNonsingularSet T a ∩
    ⋂ j : Fin n, (matrixGramSelectionNonsingularSet T (Fin.snoc a j))ᶜ

/-- Every fixed maximal-Gram selection stratum is measurable. -/
theorem measurableSet_matrixGramSelectionStratum {E : Type*} [MeasurableSpace E]
    {r n q : ℕ} (T : E → Matrix (Fin r) (Fin n) ℝ) (hT : Measurable T)
    (a : Fin q → Fin n) :
    MeasurableSet (matrixGramSelectionStratum T a) := by
  exact (measurableSet_matrixGramSelectionNonsingularSet T hT a).inter <|
    MeasurableSet.iInter fun j ↦ (measurableSet_matrixGramSelectionNonsingularSet T hT _).compl

/-- Membership in a maximal-Gram stratum is the corresponding pointwise selection property. -/
theorem mem_matrixGramSelectionStratum_iff {E : Type*} {r n q : ℕ}
    (T : E → Matrix (Fin r) (Fin n) ℝ) (a : Fin q → Fin n) (e : E) :
    e ∈ matrixGramSelectionStratum T a ↔ ValidGramSelection (T e) a := by
  simp [matrixGramSelectionStratum, matrixGramSelectionNonsingularSet, matrixGramNonsingularSet,
    ValidGramSelection]

/-- Appending one source column appends the corresponding selected-column family. -/
theorem selectedColumns_snoc_col {r n q : ℕ} (T : Matrix (Fin r) (Fin n) ℝ)
    (a : Fin q → Fin n) (j : Fin n) :
    (selectedColumns T (Fin.snoc a j)).col = Fin.snoc (selectedColumns T a).col (T.col j) := by
  funext i
  refine Fin.lastCases ?_ (fun k ↦ ?_) i
  · ext l
    simp [selectedColumns]
  · ext l
    simp [selectedColumns]

/-- A valid selected Gram family spans every source column. -/
theorem ValidGramSelection.mem_span_selectedColumns {r n q : ℕ} {T : Matrix (Fin r) (Fin n) ℝ}
    {a : Fin q → Fin n} (h : ValidGramSelection T a) (j : Fin n) :
    T.col j ∈ Submodule.span ℝ (Set.range (selectedColumns T a).col) := by
  by_contra hj
  have hIndependent : LinearIndependent ℝ (selectedColumns T a).col :=
    matrixGramDet_ne_zero_iff_linearIndependent_cols _ |>.mp h.1
  have hSnocIndependent :
      LinearIndependent ℝ (Fin.snoc (selectedColumns T a).col (T.col j)) :=
    linearIndependent_finSnoc.mpr ⟨hIndependent, hj⟩
  have hAppended : LinearIndependent ℝ (selectedColumns T (Fin.snoc a j)).col := by
    rw [selectedColumns_snoc_col]
    exact hSnocIndependent
  exact (matrixGramDet_ne_zero_iff_linearIndependent_cols _ |>.mpr hAppended) (h.2 j)

/-- A valid selected Gram family has exactly the column span of the original matrix. -/
theorem ValidGramSelection.span_selectedColumns_eq {r n q : ℕ}
    {T : Matrix (Fin r) (Fin n) ℝ} {a : Fin q → Fin n} (h : ValidGramSelection T a) :
    Submodule.span ℝ (Set.range (selectedColumns T a).col) =
      Submodule.span ℝ (Set.range T.col) := by
  apply le_antisymm
  · refine Submodule.span_le.2 fun x hx ↦ ?_
    obtain ⟨i, rfl⟩ := hx
    exact Submodule.subset_span ⟨a i, rfl⟩
  · refine Submodule.span_le.2 fun x hx ↦ ?_
    obtain ⟨j, rfl⟩ := hx
    exact h.mem_span_selectedColumns j

/-- The Euclidean matrix map has the image of the raw column span as its range. -/
theorem range_toEuclideanLin_eq_map_span_cols {r q : ℕ} (B : Matrix (Fin r) (Fin q) ℝ) :
    LinearMap.range B.toEuclideanLin =
      (Submodule.span ℝ (Set.range B.col)).map
        (WithLp.linearEquiv 2 ℝ (Fin r → ℝ)).symm.toLinearMap := by
  let e : (Fin r → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin r) :=
    (WithLp.linearEquiv 2 ℝ (Fin r → ℝ)).symm.toLinearMap
  let d : EuclideanSpace ℝ (Fin q) →ₗ[ℝ] Fin q → ℝ :=
    (WithLp.linearEquiv 2 ℝ (Fin q → ℝ)).toLinearMap
  have hB : B.toEuclideanLin = e.comp (B.toLin'.comp d) := by
    ext x
    rfl
  rw [hB, LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _),
    Matrix.range_toLin']

/-- A valid selected family has the same Euclidean range as the original matrix. -/
theorem ValidGramSelection.range_selectedColumns_toEuclideanLin_eq {r n q : ℕ}
    {T : Matrix (Fin r) (Fin n) ℝ} {a : Fin q → Fin n} (h : ValidGramSelection T a) :
    LinearMap.range (selectedColumns T a).toEuclideanLin = LinearMap.range T.toEuclideanLin := by
  rw [range_toEuclideanLin_eq_map_span_cols, range_toEuclideanLin_eq_map_span_cols,
    h.span_selectedColumns_eq]

/-- On a valid selection, the explicit Gram formula is the original column-space projection. -/
theorem ValidGramSelection.matrixGramProjector_selectedColumns_toEuclideanLin_eq
    {r n q : ℕ} {T : Matrix (Fin r) (Fin n) ℝ} {a : Fin q → Fin n}
    (h : ValidGramSelection T a) :
    (matrixGramProjector r q (selectedColumns T a)).toEuclideanLin =
      (LinearMap.range T.toEuclideanLin).starProjection := by
  calc
    (matrixGramProjector r q (selectedColumns T a)).toEuclideanLin =
        (LinearMap.range (selectedColumns T a).toEuclideanLin).starProjection :=
      matrixGramProjector_toEuclideanLin_eq_starProjection r q _ h.1.isUnit
    _ = (LinearMap.range T.toEuclideanLin).starProjection := by
      exact congrArg (fun P : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r) ↦
        P.toLinearMap) <|
        (Submodule.starProjection_inj (𝕜 := ℝ)).mpr h.range_selectedColumns_toEuclideanLin_eq

/-- Every finite real matrix has a maximal independent tuple of its own columns. -/
theorem exists_validGramSelection {r n : ℕ} (T : Matrix (Fin r) (Fin n) ℝ) :
    ∃ (q : ℕ) (a : Fin q → Fin n), ValidGramSelection T a := by
  obtain ⟨f, hfmem, hfspan, hfIndependent⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range T.col)
  choose a ha using hfmem
  have hColumns : (selectedColumns T a).col = f := by
    funext i
    change T.col (a i) = f i
    exact ha i
  refine ⟨_, a, ?_, ?_⟩
  · apply (matrixGramDet_ne_zero_iff_linearIndependent_cols _).mpr
    rw [hColumns]
    exact hfIndependent
  · intro j
    by_contra hGram
    have hIndependent :
        LinearIndependent ℝ (selectedColumns T (Fin.snoc a j)).col :=
      matrixGramDet_ne_zero_iff_linearIndependent_cols _ |>.mp hGram
    rw [selectedColumns_snoc_col] at hIndependent
    apply (linearIndependent_finSnoc.mp hIndependent).2
    rw [hColumns, hfspan]
    exact Submodule.subset_span ⟨j, rfl⟩

end

end MMNNTrain
