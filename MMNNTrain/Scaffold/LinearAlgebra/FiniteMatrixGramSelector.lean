import MMNNTrain.Scaffold.LinearAlgebra.FiniteMatrixGramProjectorExact
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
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

/-- A valid tuple never repeats a source-column index. -/
theorem ValidGramSelection.injective {r n q : ℕ} {T : Matrix (Fin r) (Fin n) ℝ}
    {a : Fin q → Fin n} (h : ValidGramSelection T a) : Function.Injective a := by
  intro i k hik
  apply (matrixGramDet_ne_zero_iff_linearIndependent_cols _ |>.mp h.1).injective
  change T.col (a i) = T.col (a k)
  rw [hik]

/-- The size of a valid tuple is bounded by the number of source columns. -/
theorem ValidGramSelection.card_le_columns {r n q : ℕ} {T : Matrix (Fin r) (Fin n) ℝ}
    {a : Fin q → Fin n} (h : ValidGramSelection T a) : q ≤ n :=
  by simpa using Fintype.card_le_of_injective a h.injective

/-- The finite universe of all column tuples whose length is at most `n`. -/
def GramSelectionIndex (n : ℕ) := Σ q : Fin (n + 1), Fin q → Fin n

noncomputable instance (n : ℕ) : Fintype (GramSelectionIndex n) := by
  unfold GramSelectionIndex
  exact Sigma.instFintype

/-- A candidate index is valid when its tuple is a maximal Gram selection. -/
def ValidGramSelectionIndex {r n : ℕ} (T : Matrix (Fin r) (Fin n) ℝ)
    (i : GramSelectionIndex n) : Prop :=
  ValidGramSelection T i.2

/-- Every finite matrix has a valid member of its finite candidate universe. -/
theorem exists_validGramSelectionIndex {r n : ℕ} (T : Matrix (Fin r) (Fin n) ℝ) :
    ∃ i : GramSelectionIndex n, ValidGramSelectionIndex T i := by
  obtain ⟨q, a, h⟩ := exists_validGramSelection T
  exact ⟨⟨⟨q, Nat.lt_succ_of_le h.card_le_columns⟩, a⟩, h⟩

/-- Validity for a fixed finite candidate index is a measurable condition. -/
theorem measurableSet_validGramSelectionIndex {E : Type*} [MeasurableSpace E] {r n : ℕ}
    (T : E → Matrix (Fin r) (Fin n) ℝ) (hT : Measurable T) (i : GramSelectionIndex n) :
    MeasurableSet {e | ValidGramSelectionIndex (T e) i} := by
  have hSet : {e | ValidGramSelectionIndex (T e) i} = matrixGramSelectionStratum T i.2 := by
    ext e
    simpa [ValidGramSelectionIndex] using (mem_matrixGramSelectionStratum_iff T i.2 e).symm
  rw [hSet]
  exact measurableSet_matrixGramSelectionStratum T hT i.2

/-- A target agreeing with measurable functions on a finite measurable cover is measurable. -/
theorem exists_measurable_eq_of_finset_cover {E Y ι : Type*} [MeasurableSpace E]
    [MeasurableSpace Y] [Inhabited Y] (D : Set E) (s : Finset ι) (S : ι → Set E)
    (f : ι → E → Y) (g : E → Y) (hS : ∀ i ∈ s, MeasurableSet (S i))
    (hf : ∀ i ∈ s, Measurable (f i)) (hcover : ∀ e ∈ D, ∃ i ∈ s, e ∈ S i)
    (hagree : ∀ i ∈ s, ∀ e ∈ D, e ∈ S i → f i e = g e) :
    ∃ F : E → Y, Measurable F ∧ ∀ e ∈ D, F e = g e := by
  classical
  induction s using Finset.induction_on generalizing D with
  | empty =>
      refine ⟨fun _ ↦ default, measurable_const, fun e heD ↦ ?_⟩
      obtain ⟨i, hi, _⟩ := hcover e heD
      simp at hi
  | insert a s ha ih =>
      have hSa : MeasurableSet (S a) := hS a (by simp)
      have hfa : Measurable (f a) := hf a (by simp)
      have hSrest : ∀ i ∈ s, MeasurableSet (S i) := fun i hi ↦ hS i (by simp [hi])
      have hfrest : ∀ i ∈ s, Measurable (f i) := fun i hi ↦ hf i (by simp [hi])
      have hcoverRest : ∀ e ∈ D ∩ (S a)ᶜ, ∃ i ∈ s, e ∈ S i := by
        rintro e ⟨heD, heNotA⟩
        obtain ⟨i, hi, hei⟩ := hcover e heD
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact (heNotA hei).elim
        · exact ⟨i, hi, hei⟩
      have hagreeRest :
          ∀ i ∈ s, ∀ e ∈ D ∩ (S a)ᶜ, e ∈ S i → f i e = g e :=
        fun i hi e heD hei ↦ hagree i (by simp [hi]) e heD.1 hei
      obtain ⟨F, hF, hFeq⟩ := ih (D := D ∩ (S a)ᶜ) hSrest hfrest hcoverRest hagreeRest
      refine ⟨fun e ↦ if e ∈ S a then f a e else F e, Measurable.ite hSa hfa hF, ?_⟩
      intro e heD
      by_cases hea : e ∈ S a
      · simpa [hea] using hagree a (by simp) e heD hea
      · simpa [hea] using hFeq e ⟨heD, hea⟩

/-- The total Gram formula associated with one bounded candidate tuple. -/
def indexedMatrixGramProjector {r n : ℕ} (T : Matrix (Fin r) (Fin n) ℝ)
    (i : GramSelectionIndex n) : Matrix (Fin r) (Fin r) ℝ :=
  matrixGramProjector r i.1 (selectedColumns T i.2)

/-- Each fixed bounded candidate supplies a measurable Gram-formula matrix field. -/
theorem measurable_indexedMatrixGramProjector {E : Type*} [MeasurableSpace E] {r n : ℕ}
    (T : E → Matrix (Fin r) (Fin n) ℝ) (hT : Measurable T) (i : GramSelectionIndex n) :
    Measurable fun e ↦ indexedMatrixGramProjector (T e) i :=
  measurable_matrixGramProjector r i.1 _ (measurable_selectedColumns T hT i.2)

/-- A measurable finite Gram selection agrees pointwise with the exact Euclidean projector. -/
theorem exists_measurable_indexedMatrixGramProjector {E : Type*} [MeasurableSpace E]
    {r n : ℕ} (T : E → Matrix (Fin r) (Fin n) ℝ) (hT : Measurable T) :
    ∃ P : E → Matrix (Fin r) (Fin r) ℝ, Measurable P ∧ ∀ e,
      (P e).toEuclideanLin = (LinearMap.range (T e).toEuclideanLin).starProjection := by
  let S : GramSelectionIndex n → Set E := fun i ↦ {e | ValidGramSelectionIndex (T e) i}
  let f : GramSelectionIndex n → E → Matrix (Fin r) (Fin r) ℝ :=
    fun i e ↦ indexedMatrixGramProjector (T e) i
  let g : E → Matrix (Fin r) (Fin r) ℝ :=
    fun e ↦ Matrix.toEuclideanLin.symm (LinearMap.range (T e).toEuclideanLin).starProjection
  obtain ⟨P, hP, hPg⟩ := exists_measurable_eq_of_finset_cover Set.univ Finset.univ S f g
    (fun i _ ↦ by simpa [S] using measurableSet_validGramSelectionIndex T hT i)
    (fun i _ ↦ by simpa [f] using measurable_indexedMatrixGramProjector T hT i)
    (fun e _ ↦ by
      obtain ⟨i, hi⟩ := exists_validGramSelectionIndex (T e)
      exact ⟨i, Finset.mem_univ _, hi⟩)
    (fun i _ e _ hi ↦ by
      apply Matrix.toEuclideanLin.injective
      simpa [S, f, g, indexedMatrixGramProjector] using
        hi.matrixGramProjector_selectedColumns_toEuclideanLin_eq)
  refine ⟨P, hP, ?_⟩
  intro e
  rw [hPg e (by simp)]
  simp [g]

/-- A universal measurable coordinate representative of the column-space projector. -/
theorem exists_measurable_finiteMatrixGramProjector (r n : ℕ) :
    ∃ P : Matrix (Fin r) (Fin n) ℝ → Matrix (Fin r) (Fin r) ℝ, Measurable P ∧ ∀ B,
      (P B).toEuclideanLin = (LinearMap.range B.toEuclideanLin).starProjection := by
  simpa using exists_measurable_indexedMatrixGramProjector
    (fun B : Matrix (Fin r) (Fin n) ℝ ↦ B) measurable_id

/-- A fixed finite, measurable Gram-selector representative of every column-space projection. -/
noncomputable def finiteMatrixGramProjector (r n : ℕ) :
    Matrix (Fin r) (Fin n) ℝ → Matrix (Fin r) (Fin r) ℝ :=
  Classical.choose (exists_measurable_finiteMatrixGramProjector r n)

/-- The fixed selector is measurable. -/
theorem measurable_finiteMatrixGramProjector (r n : ℕ) :
    Measurable (finiteMatrixGramProjector r n) :=
  (Classical.choose_spec (exists_measurable_finiteMatrixGramProjector r n)).1

/-- The fixed selector is exactly the Euclidean orthogonal projection onto the column range. -/
theorem finiteMatrixGramProjector_toEuclideanLin_eq_starProjection (r n : ℕ)
    (B : Matrix (Fin r) (Fin n) ℝ) :
    (finiteMatrixGramProjector r n B).toEuclideanLin =
      (LinearMap.range B.toEuclideanLin).starProjection :=
  (Classical.choose_spec (exists_measurable_finiteMatrixGramProjector r n)).2 B

/-- Applying the fixed selector to a measurable matrix field is measurable. -/
theorem Measurable.finiteMatrixGramProjector {E : Type*} [MeasurableSpace E] {r n : ℕ}
    (T : E → Matrix (Fin r) (Fin n) ℝ) (hT : Measurable T) :
    Measurable fun e ↦ finiteMatrixGramProjector r n (T e) :=
  measurable_finiteMatrixGramProjector r n |>.comp hT

end

end MMNNTrain
