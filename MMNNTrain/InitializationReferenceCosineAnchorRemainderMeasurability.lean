import MMNNTrain.InitializationReferenceCosineAnchorRemainder
import MMNNTrain.InitializationFrozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMeasurability

/-! Measurability and product-fibre independence of complementary minor entries. -/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

theorem measurable_frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderEntry
    {n r M : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (S : Finset (Fin n)) (anchor : S → ℝ × (Fin r → ℝ)) (x y : ℝ)
    (s : Fin 5 → Fin n) (i : Fin 5) (k : (Finset.univ \ S : Finset (Fin n))) :
    Measurable (frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderEntry
      (M := M) e S anchor x y s i k) := by
  apply
    (measurable_frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix_compactified_apply
    (M := M) x y s i k).comp
  have hnonamplitude : Measurable (nonAmplitudeEnvironmentTuple n r) := by
    unfold nonAmplitudeEnvironmentTuple
    exact measurable_pi_lambda _ fun c ↦ measurable_pi_apply (c : InitializationCoordinate n r)
  apply hnonamplitude.comp
  have hconstant : Measurable (fun p : ℝ × (Fin r → ℝ) ↦
      fun _ : (Finset.univ \ S : Finset (Fin n)) ↦ p) :=
    measurable_pi_lambda _ fun _ ↦ measurable_id
  have hassemble : Measurable (fun p : ℝ × (Fin r → ℝ) ↦
      initializationOuterFeatureAnchorRemainderAssemble S anchor (fun _ ↦ p)) :=
    (measurable_uncurry_initializationOuterFeatureAnchorRemainderAssemble S).comp
      (measurable_const.prodMk hconstant)
  exact (measurable_outerFeatureMatrixReassembly n r).comp (measurable_const.prodMk hassemble)

/-- The product of two complementary entries for one Gram coordinate. -/
def frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderProduct
    {n r M : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (S : Finset (Fin n)) (anchor : S → ℝ × (Fin r → ℝ)) (x y : ℝ)
    (s : Fin 5 → Fin n) (i j : Fin 5) (k : (Finset.univ \ S : Finset (Fin n)))
    (p : ℝ × (Fin r → ℝ)) : ℝ :=
  frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderEntry
      (M := M) e S anchor x y s i k p *
    frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderEntry
      (M := M) e S anchor x y s j k p

theorem measurable_frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderProduct
    {n r M : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (S : Finset (Fin n)) (anchor : S → ℝ × (Fin r → ℝ)) (x y : ℝ)
    (s : Fin 5 → Fin n) (i j : Fin 5) (k : (Finset.univ \ S : Finset (Fin n))) :
    Measurable (frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderProduct
      (M := M) e S anchor x y s i j k) :=
  (measurable_frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderEntry
    (M := M) e S anchor x y s i k).mul
    (measurable_frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderEntry
      (M := M) e S anchor x y s j k)

theorem iIndepFun_frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderProduct
    {n r M : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (S : Finset (Fin n)) (anchor : S → ℝ × (Fin r → ℝ)) (x y : ℝ)
    (s : Fin 5 → Fin n) (i j : Fin 5) :
    iIndepFun (fun k rows ↦
      frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderProduct
        (M := M) e S anchor x y s i j k (rows k))
      (Measure.pi fun k : (Finset.univ \ S : Finset (Fin n)) ↦
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k)) := by
  let _ : ∀ k : (Finset.univ \ S : Finset (Fin n)), IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  exact iIndepFun_pi (X := fun k p ↦
    frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderProduct
      (M := M) e S anchor x y s i j k p)
    (fun k ↦ (measurable_frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderProduct
      (M := M) e S anchor x y s i j k).aemeasurable)

end

end MMNNTrain
