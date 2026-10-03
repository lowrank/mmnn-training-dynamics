import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixAnchorRemainderIndependence
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixReassembly

/-!
Reassembly of a complete outer feature matrix from a selected anchor block and
its complementary rows.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- Assemble a complete outer phase/weight row array from a selected anchor
block and its complementary rows. -/
def initializationOuterFeatureAnchorRemainderAssemble {n r : ℕ}
    (S : Finset (Fin n)) (anchor : S → ℝ × (Fin r → ℝ))
    (remainder : (Finset.univ \ S : Finset (Fin n)) → ℝ × (Fin r → ℝ)) :
    Fin n → ℝ × (Fin r → ℝ) := fun k ↦
  if hk : k ∈ S then anchor ⟨k, hk⟩ else
    remainder ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hk⟩⟩

/-- At an anchor index, assembly returns the anchor row. -/
theorem initializationOuterFeatureAnchorRemainderAssemble_apply_of_mem
    {n r : ℕ} (S : Finset (Fin n)) (anchor : S → ℝ × (Fin r → ℝ))
    (remainder : (Finset.univ \ S : Finset (Fin n)) → ℝ × (Fin r → ℝ))
    (k : Fin n) (hk : k ∈ S) :
    initializationOuterFeatureAnchorRemainderAssemble S anchor remainder k = anchor ⟨k, hk⟩ := by
  simp [initializationOuterFeatureAnchorRemainderAssemble, hk]

/-- Outside the anchor block, assembly returns the complementary row. -/
theorem initializationOuterFeatureAnchorRemainderAssemble_apply_of_not_mem
    {n r : ℕ} (S : Finset (Fin n)) (anchor : S → ℝ × (Fin r → ℝ))
    (remainder : (Finset.univ \ S : Finset (Fin n)) → ℝ × (Fin r → ℝ))
    (k : Fin n) (hk : k ∉ S) :
    initializationOuterFeatureAnchorRemainderAssemble S anchor remainder k =
      remainder ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hk⟩⟩ := by
  simp [initializationOuterFeatureAnchorRemainderAssemble, hk]

/-- Projecting an assembled row array onto its anchor block recovers that
block exactly. -/
theorem initializationOuterFeatureAnchorProjection_assemble
    {n r : ℕ} (S : Finset (Fin n)) (anchor : S → ℝ × (Fin r → ℝ))
    (remainder : (Finset.univ \ S : Finset (Fin n)) → ℝ × (Fin r → ℝ)) :
    initializationOuterFeatureAnchorProjection S
      (initializationOuterFeatureAnchorRemainderAssemble S anchor remainder) = anchor := by
  funext k
  exact initializationOuterFeatureAnchorRemainderAssemble_apply_of_mem S anchor remainder k k.2

/-- Projecting an assembled row array onto its complement recovers that
complement exactly. -/
theorem initializationOuterFeatureRemainderProjection_assemble
    {n r : ℕ} (S : Finset (Fin n)) (anchor : S → ℝ × (Fin r → ℝ))
    (remainder : (Finset.univ \ S : Finset (Fin n)) → ℝ × (Fin r → ℝ)) :
    initializationOuterFeatureRemainderProjection S
      (initializationOuterFeatureAnchorRemainderAssemble S anchor remainder) = remainder := by
  funext k
  exact initializationOuterFeatureAnchorRemainderAssemble_apply_of_not_mem S anchor remainder k
    (Finset.mem_sdiff.mp k.2).2

/-- Splitting an initialized complete row array into an anchor and its
complement, then assembling, is exact. -/
theorem initializationOuterFeatureAnchorRemainderAssemble_rows_eq
    {n r : ℕ} (S : Finset (Fin n)) (z : InitializationCoordinate n r → ℝ) :
    initializationOuterFeatureAnchorRemainderAssemble S
      (initializationOuterFeatureAnchorRows n r S z)
      (initializationOuterFeatureRemainderRows n r S z) =
      initializationOuterFeatureMatrix n r z := by
  funext k
  by_cases hk : k ∈ S
  · rw [initializationOuterFeatureAnchorRemainderAssemble_apply_of_mem S
      (initializationOuterFeatureAnchorRows n r S z)
      (initializationOuterFeatureRemainderRows n r S z) k hk]
    rfl
  · rw [initializationOuterFeatureAnchorRemainderAssemble_apply_of_not_mem S
      (initializationOuterFeatureAnchorRows n r S z)
      (initializationOuterFeatureRemainderRows n r S z) k hk]
    rfl

/-- Reassembling the common environment together with the actual anchor and
complementary rows returns the original initialization sample. -/
theorem outerFeatureMatrixReassembly_anchorRemainder_rows_eq
    {n r : ℕ} (S : Finset (Fin n)) (z : InitializationCoordinate n r → ℝ) :
    outerFeatureMatrixReassembly n r (outerFeatureMatrixEnvironmentTuple n r z)
      (initializationOuterFeatureAnchorRemainderAssemble S
        (initializationOuterFeatureAnchorRows n r S z)
        (initializationOuterFeatureRemainderRows n r S z)) = z := by
  rw [initializationOuterFeatureAnchorRemainderAssemble_rows_eq]
  exact outerFeatureMatrixReassembly_environment_rows_eq z

/-- Assembly is measurable jointly in the anchor and complementary row
vectors. -/
theorem measurable_uncurry_initializationOuterFeatureAnchorRemainderAssemble
    {n r : ℕ} (S : Finset (Fin n)) :
    Measurable (fun p : (S → ℝ × (Fin r → ℝ)) ×
      ((Finset.univ \ S : Finset (Fin n)) → ℝ × (Fin r → ℝ)) ↦
      initializationOuterFeatureAnchorRemainderAssemble S p.1 p.2) := by
  unfold initializationOuterFeatureAnchorRemainderAssemble
  refine measurable_pi_lambda _ fun k ↦ ?_
  by_cases hk : k ∈ S
  · simp only [dite_eq_left hk]
    exact (measurable_pi_apply (⟨k, hk⟩ : S)).comp measurable_fst
  · let k' : (Finset.univ \ S : Finset (Fin n)) :=
      ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hk⟩⟩
    simp only [dite_eq_right hk]
    exact (measurable_pi_apply k').comp measurable_snd

end

end MMNNTrain
