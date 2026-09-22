import MMNNTrain.InitializationReferenceCosineAnchorPopulation

/-! The deterministic anchor-column Gram inside the conditional population matrix. -/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The five selected cosine rows restricted to the exposed anchor columns. -/
def frozenHiddenTaylorConditionalReferenceCosineAnchorColumnMatrix
    {n r M : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (S : Finset (Fin n)) (anchor : S → ℝ × (Fin r → ℝ)) (x y : ℝ)
    (s : Fin 5 → Fin n) : Matrix (Fin 5) S ℝ :=
  fun i k ↦ frozenHiddenTaylorConditionalReferenceCosineAnchorEntry
    (M := M) e S anchor x y s i k

/-- The Gram of the exposed anchor columns. -/
def frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram
    {n r M : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (S : Finset (Fin n)) (anchor : S → ℝ × (Fin r → ℝ)) (x y : ℝ)
    (s : Fin 5 → Fin n) : Matrix (Fin 5) (Fin 5) ℝ :=
  frozenHiddenTaylorConditionalReferenceCosineAnchorColumnMatrix
    (M := M) e S anchor x y s *
    (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnMatrix
      (M := M) e S anchor x y s).transpose

/-- The positive-semidefinite matrix formed by the complementary row expectations. -/
def frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderPopulationMatrix
    {n r M : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (S : Finset (Fin n)) (anchor : S → ℝ × (Fin r → ℝ)) (x y : ℝ)
    (s : Fin 5 → Fin n) : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j ↦ ∑ k : (Finset.univ \ S : Finset (Fin n)),
    (frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderMeasure n r S)[fun rows ↦
      frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderProduct
        (M := M) e S anchor x y s i j k (rows k)]

/-- The conditional population is exactly anchor Gram plus complementary population. -/
theorem frozenHiddenTaylorConditionalReferenceCosineAnchorPopulation_eq_columnGram_add_remainder
    {n r M : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (S : Finset (Fin n)) (anchor : S → ℝ × (Fin r → ℝ)) (x y : ℝ)
    (s : Fin 5 → Fin n) :
    frozenHiddenTaylorConditionalReferenceCosineAnchorPopulationMatrix
        (M := M) e S anchor x y s =
      frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram
        (M := M) e S anchor x y s +
      frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderPopulationMatrix
        (M := M) e S anchor x y s := by
  ext i j
  simp [frozenHiddenTaylorConditionalReferenceCosineAnchorPopulationMatrix,
    frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram,
    frozenHiddenTaylorConditionalReferenceCosineAnchorColumnMatrix,
    frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderPopulationMatrix,
    Matrix.mul_apply]

/-- The anchor-column contribution is a literal Gram and hence positive semidefinite. -/
theorem frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram_posSemidef
    {n r M : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (S : Finset (Fin n)) (anchor : S → ℝ × (Fin r → ℝ)) (x y : ℝ)
    (s : Fin 5 → Fin n) :
    (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram
      (M := M) e S anchor x y s).PosSemidef := by
  simpa only [frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram,
    Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose
      (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnMatrix
        (M := M) e S anchor x y s)

end

end MMNNTrain
