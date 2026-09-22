import MMNNTrain.InitializationOuterFeatureMatrixAnchorRemainderReassembly
import MMNNTrain.InitializationRawSupport

/-!
Support of a finite exposed outer-feature anchor block.

This identifies the literal support available to a future anchor-Gram witness
argument.  It is a topological support statement only, not a quantitative
small-ball estimate.
-/

namespace MMNNTrain

open Filter MeasureTheory ProbabilityTheory Set

noncomputable section

/-- The common environment together with a selected block of outer rows. -/
def initializationOuterFeatureEnvironmentAnchorMap (n r : ℕ) (S : Finset (Fin n))
    (z : InitializationCoordinate n r → ℝ) :
    ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) × (S → ℝ × (Fin r → ℝ)) :=
  (outerFeatureMatrixEnvironmentTuple n r z, initializationOuterFeatureAnchorRows n r S z)

/-- The environment-and-anchor projection is continuous in the raw finite
initialization coordinates. -/
theorem continuous_initializationOuterFeatureEnvironmentAnchorMap
    (n r : ℕ) (S : Finset (Fin n)) :
    Continuous (initializationOuterFeatureEnvironmentAnchorMap n r S) := by
  apply Continuous.prodMk
  · unfold outerFeatureMatrixEnvironmentTuple
    exact continuous_pi fun _ ↦ continuous_apply _
  · unfold initializationOuterFeatureAnchorRows initializationOuterFeatureRowPair
    exact continuous_pi fun _ ↦
      (continuous_apply _).prodMk (continuous_pi fun _ ↦ continuous_apply _)

/-- Every common environment with interior compact coordinates, paired with
any anchor rows whose phases are interior to the full-period law, is supported
by the exact initialized environment-and-anchor distribution. -/
theorem mem_support_initializationOuterFeatureEnvironmentAnchorMap
    {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (S : Finset (Fin n))
    {e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ}
    {anchor : S → ℝ × (Fin r → ℝ)}
    (hfrequency : ∀ j, e ⟨.innerFrequency j, by
      simp [initializationOuterFeatureCoordinates, initializationOuterBiasCoordinates,
        initializationOuterWeightCoordinates]⟩ ∈ Set.Ioo (-1 : ℝ) 1)
    (hphase : ∀ j, e ⟨.innerPhase j, by
      simp [initializationOuterFeatureCoordinates, initializationOuterBiasCoordinates,
        initializationOuterWeightCoordinates]⟩ ∈ Set.Ioo (-1 : ℝ) 1)
    (hanchorPhase : ∀ k, (anchor k).1 ∈ Set.Ioo (-Real.pi) Real.pi) :
    (e, anchor) ∈
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureEnvironmentAnchorMap n r S)).support := by
  let remainder : (Finset.univ \ S : Finset (Fin n)) → ℝ × (Fin r → ℝ) := fun _ ↦ (0, 0)
  let rows := initializationOuterFeatureAnchorRemainderAssemble S anchor remainder
  let z := outerFeatureMatrixReassembly n r e rows
  have hz : z ∈ (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).support := by
    apply mem_support_initializationProbabilitySpace hn hr
    · intro j
      exact hfrequency j
    · intro j
      exact hphase j
    · intro k
      by_cases hk : k ∈ S
      · change (initializationOuterFeatureAnchorRemainderAssemble S anchor remainder k).1 ∈
          Set.Ioo (-Real.pi) Real.pi
        rw [initializationOuterFeatureAnchorRemainderAssemble_apply_of_mem S anchor remainder k hk]
        exact hanchorPhase ⟨k, hk⟩
      · change (initializationOuterFeatureAnchorRemainderAssemble S anchor remainder k).1 ∈
          Set.Ioo (-Real.pi) Real.pi
        rw [initializationOuterFeatureAnchorRemainderAssemble_apply_of_not_mem
          S anchor remainder k hk]
        change (0 : ℝ) ∈ Set.Ioo (-Real.pi) Real.pi
        exact ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos⟩
  have hmap := mem_support_map_of_mem_support
    (continuous_initializationOuterFeatureEnvironmentAnchorMap n r S) hz
  have henvironment : outerFeatureMatrixEnvironmentTuple n r z = e :=
    outerFeatureMatrixEnvironmentTuple_outerFeatureMatrixReassembly e rows
  have hanchor : initializationOuterFeatureAnchorRows n r S z = anchor := by
    change initializationOuterFeatureAnchorProjection S
      (initializationOuterFeatureMatrix n r z) = anchor
    rw [show initializationOuterFeatureMatrix n r z = rows by
      exact initializationOuterFeatureMatrix_outerFeatureMatrixReassembly e rows,
      initializationOuterFeatureAnchorProjection_assemble]
  simpa only [initializationOuterFeatureEnvironmentAnchorMap, henvironment, hanchor] using hmap

/-- Every anchor block with interior outer phases lies in the support of its
own initialized row law.  The common environment is deliberately eliminated:
this is the support fact needed for a conditional fiber argument. -/
theorem mem_support_initializationOuterFeatureAnchorRows
    {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (S : Finset (Fin n))
    {anchor : S → ℝ × (Fin r → ℝ)}
    (hanchorPhase : ∀ k, (anchor k).1 ∈ Set.Ioo (-Real.pi) Real.pi) :
    anchor ∈ ((initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureAnchorRows n r S)).support := by
  let e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ := fun _ ↦ 0
  have hfrequency : ∀ j, e ⟨.innerFrequency j, by
      simp [initializationOuterFeatureCoordinates, initializationOuterBiasCoordinates,
        initializationOuterWeightCoordinates]⟩ ∈ Set.Ioo (-1 : ℝ) 1 := by
    intro j
    dsimp only [e]
    norm_num
  have hphase : ∀ j, e ⟨.innerPhase j, by
      simp [initializationOuterFeatureCoordinates, initializationOuterBiasCoordinates,
        initializationOuterWeightCoordinates]⟩ ∈ Set.Ioo (-1 : ℝ) 1 := by
    intro j
    dsimp only [e]
    norm_num
  have hpair := mem_support_initializationOuterFeatureEnvironmentAnchorMap
    (n := n) (r := r) hn hr S hfrequency hphase hanchorPhase
  have hsnd := mem_support_map_of_mem_support (continuous_snd : Continuous (fun p :
      ((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) × (S → ℝ × (Fin r → ℝ)) ↦ p.2)) hpair
  rw [Measure.map_map measurable_snd
    (continuous_initializationOuterFeatureEnvironmentAnchorMap n r S).measurable] at hsnd
  have hcomp :
      (Prod.snd ∘ initializationOuterFeatureEnvironmentAnchorMap n r S) =
        initializationOuterFeatureAnchorRows n r S := by
    funext z
    rfl
  rw [hcomp] at hsnd
  exact hsnd

end

end MMNNTrain
