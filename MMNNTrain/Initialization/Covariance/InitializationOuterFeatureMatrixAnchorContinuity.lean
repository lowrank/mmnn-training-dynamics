import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixAnchorRemainderReassembly

/-!
Continuity of finite outer-feature reassembly and a zero-complement anchor
block.
-/

namespace MMNNTrain

noncomputable section

/-- Reassembly is continuous in its common environment and complete row array. -/
theorem continuous_uncurry_outerFeatureMatrixReassembly (n r : ℕ) :
    Continuous (fun p : ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) × (Fin n → ℝ × (Fin r → ℝ)) ↦
      outerFeatureMatrixReassembly n r p.1 p.2) := by
  apply continuous_pi
  intro c
  cases c <;> dsimp [outerFeatureMatrixReassembly] <;> fun_prop

/-- Filling the complementary rows by zero gives a continuous complete-row
array as a function of the exposed anchor rows. -/
theorem continuous_initializationOuterFeatureAnchorZeroAssemble
    {n r : ℕ} (S : Finset (Fin n)) :
    Continuous (fun anchor : S → ℝ × (Fin r → ℝ) ↦
      initializationOuterFeatureAnchorRemainderAssemble S anchor (fun _ ↦ (0, 0))) := by
  unfold initializationOuterFeatureAnchorRemainderAssemble
  apply continuous_pi
  intro k
  by_cases hk : k ∈ S
  · simp only [dite_eq_left hk]
    exact continuous_apply _
  · simp only [dite_eq_right hk]
    exact continuous_const

/-- The raw sample obtained from a common environment, exposed anchor rows,
and zero complementary rows depends continuously on those finite inputs. -/
theorem continuous_outerFeatureMatrixAnchorZeroReassembly
    {n r : ℕ} (S : Finset (Fin n)) :
    Continuous (fun p : ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) × (S → ℝ × (Fin r → ℝ)) ↦
      outerFeatureMatrixReassembly n r p.1
        (initializationOuterFeatureAnchorRemainderAssemble S p.2 (fun _ ↦ (0, 0)))) := by
  let g : ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) × (S → ℝ × (Fin r → ℝ)) →
      ((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) × (Fin n → ℝ × (Fin r → ℝ)) :=
    fun p ↦ (p.1, initializationOuterFeatureAnchorRemainderAssemble S p.2 (fun _ ↦ (0, 0)))
  have hg : Continuous g := continuous_fst.prodMk
    ((continuous_initializationOuterFeatureAnchorZeroAssemble S).comp continuous_snd)
  change Continuous ((fun p ↦ outerFeatureMatrixReassembly n r p.1 p.2) ∘ g)
  exact (continuous_uncurry_outerFeatureMatrixReassembly n r).comp hg

end

end MMNNTrain
