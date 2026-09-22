import MMNNTrain.InitializationReferenceCosineAnchorRemainderMeasurability
import MMNNTrain.InitializationFrozenHiddenTaylorConditionalReferenceCosineFiveRowMinorTraceBound

/-! Uniform frequency support and boundedness for complementary Gram summands. -/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The inner-frequency event on the common outer-feature environment. -/
def outerFeatureMatrixEnvironmentInnerFrequencyUnitEvent (n r : ℕ) :
    Set ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) :=
  {e | ∀ q : Fin n, |e ⟨.innerFrequency q, by
    simp [initializationOuterFeatureCoordinates, initializationOuterBiasCoordinates,
      initializationOuterWeightCoordinates]⟩| ≤ 1}

/-- Reassembly preserves the common-environment frequency event exactly. -/
theorem outerFeatureMatrixReassembly_mem_allInnerFrequencyUnitEvent_iff
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (rows : Fin n → ℝ × (Fin r → ℝ)) :
    outerFeatureMatrixReassembly n r e rows ∈ allInnerFrequencyUnitEvent n r ↔
      e ∈ outerFeatureMatrixEnvironmentInnerFrequencyUnitEvent n r := by
  rfl

/-- The induced non-amplitude environment has the same frequency support. -/
theorem nonAmplitudeEnvironmentTuple_outerFeatureMatrixReassembly_mem_frequency_iff
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (rows : Fin n → ℝ × (Fin r → ℝ)) :
    nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows) ∈
        nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r ↔
      e ∈ outerFeatureMatrixEnvironmentInnerFrequencyUnitEvent n r := by
  rw [mem_nonAmplitudeEnvironmentInnerFrequencyUnitEvent_iff]
  exact outerFeatureMatrixReassembly_mem_allInnerFrequencyUnitEvent_iff e rows

/-- On the common frequency event, every complementary literal minor entry is `O(n⁻¹)`. -/
theorem abs_frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderEntry_le_inv
    {n r M : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (he : e ∈ outerFeatureMatrixEnvironmentInnerFrequencyUnitEvent n r)
    (S : Finset (Fin n)) (anchor : S → ℝ × (Fin r → ℝ)) (x y : ℝ)
    (s : Fin 5 → Fin n) (i : Fin 5) (k : (Finset.univ \ S : Finset (Fin n)))
    (p : ℝ × (Fin r → ℝ)) :
    |frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderEntry
      (M := M) e S anchor x y s i k p| ≤ (n : ℝ)⁻¹ := by
  let rows := initializationOuterFeatureAnchorRemainderAssemble S anchor (fun _ ↦ p)
  have hrows : nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows) ∈
      nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r :=
    (nonAmplitudeEnvironmentTuple_outerFeatureMatrixReassembly_mem_frequency_iff e rows).mpr he
  exact abs_referenceCosineFiveRowMinorMatrix_compactifiedChordSection_le_inv hn
    (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows)) x y s hrows i k

/-- Products of complementary entries lie in the symmetric `n⁻²` interval. -/
theorem frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderProduct_mem_Icc_inv_sq
    {n r M : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (he : e ∈ outerFeatureMatrixEnvironmentInnerFrequencyUnitEvent n r)
    (S : Finset (Fin n)) (anchor : S → ℝ × (Fin r → ℝ)) (x y : ℝ)
    (s : Fin 5 → Fin n) (i j : Fin 5) (k : (Finset.univ \ S : Finset (Fin n)))
    (p : ℝ × (Fin r → ℝ)) :
    frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderProduct
        (M := M) e S anchor x y s i j k p ∈
      Set.Icc (-((n : ℝ)⁻¹) ^ 2) (((n : ℝ)⁻¹) ^ 2) := by
  change -((n : ℝ)⁻¹) ^ 2 ≤
      frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderProduct
        (M := M) e S anchor x y s i j k p ∧
    frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderProduct
        (M := M) e S anchor x y s i j k p ≤ ((n : ℝ)⁻¹) ^ 2
  apply abs_le.mp
  rw [show |frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderProduct
      (M := M) e S anchor x y s i j k p| =
      |frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderEntry
        (M := M) e S anchor x y s i k p| *
        |frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderEntry
          (M := M) e S anchor x y s j k p| by
    simp [frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderProduct]]
  calc
    |frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderEntry
        (M := M) e S anchor x y s i k p| *
      |frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderEntry
        (M := M) e S anchor x y s j k p| ≤ (n : ℝ)⁻¹ * (n : ℝ)⁻¹ :=
      mul_le_mul
        (abs_frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderEntry_le_inv
          hn e he S anchor x y s i k p)
        (abs_frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderEntry_le_inv
          hn e he S anchor x y s j k p)
        (abs_nonneg _) (inv_nonneg.mpr (Nat.cast_nonneg n))
    _ = ((n : ℝ)⁻¹) ^ 2 := (pow_two _).symm

end

end MMNNTrain
