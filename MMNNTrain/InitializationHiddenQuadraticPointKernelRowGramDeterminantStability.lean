import MMNNTrain.FiniteFiveMatrixDeterminantStability
import MMNNTrain.InitializationHiddenQuadraticPointKernelRowFactorization

/-!
Deterministic determinant transfer for the point-kernel hidden-score row Gram.

The reference matrix is deliberately arbitrary: it can be a fiber mean, a
finite model, or another explicit comparison matrix.  This file only turns a
supplied entrywise stability margin into membership in the literal determinant
event.  It supplies neither a reference margin nor a probability estimate.
-/

namespace MMNNTrain

noncomputable section

/-- An entrywise-stable reference matrix puts the complete-row factorization
of the point-kernel hidden-score Gram in the literal determinant event. -/
theorem mem_literalRowGramDetEvent_of_fiberEntrywiseClose
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (rows : Fin n → ℝ × (Fin r → ℝ)) (target : ℝ → ℝ)
    (fixed : FixedParameters n r) (x : Fin 5 → ℝ) (a : Fin 5 → Fin r)
    (reference rho : Matrix (Fin 5) (Fin 5) ℝ) (d : ℝ)
    (hmargin : ∀ B : Matrix (Fin 5) (Fin 5) ℝ,
      finiteFiveMatrixEntrywiseClose reference B rho → d ≤ B.det)
    (hclose : finiteFiveMatrixEntrywiseClose reference
      (outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram
        e target fixed x a rows) rho) :
    nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows) ∈
      sourceInitialHiddenKickQuadraticLiteralLinearizationRowGramDetEvent target
        (fun j ↦ innerKernel fixed (x j)) a d := by
  change d ≤
    (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target
      (fun j ↦ innerKernel fixed (x j)) a
      (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows))).det
  rw [sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram_outerFeatureMatrixReassembly_eq]
  exact hmargin _ hclose

/-- The preceding transfer applies directly to a raw initialization sample
after exposing its common environment and complete outer rows. -/
theorem mem_literalRowGramDetEvent_of_pointKernelEntrywiseClose
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) (target : ℝ → ℝ)
    (fixed : FixedParameters n r) (x : Fin 5 → ℝ) (a : Fin 5 → Fin r)
    (reference rho : Matrix (Fin 5) (Fin 5) ℝ) (d : ℝ)
    (hmargin : ∀ B : Matrix (Fin 5) (Fin 5) ℝ,
      finiteFiveMatrixEntrywiseClose reference B rho → d ≤ B.det)
    (hclose : finiteFiveMatrixEntrywiseClose reference
      (outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram
        (outerFeatureMatrixEnvironmentTuple n r z) target fixed x a
        (initializationOuterFeatureMatrix n r z)) rho) :
    nonAmplitudeEnvironmentTuple n r z ∈
      sourceInitialHiddenKickQuadraticLiteralLinearizationRowGramDetEvent target
        (fun j ↦ innerKernel fixed (x j)) a d := by
  change d ≤
    (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target
      (fun j ↦ innerKernel fixed (x j)) a (nonAmplitudeEnvironmentTuple n r z)).det
  rw [sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram_eq_outerFeatureMatrixFiber]
  exact hmargin _ hclose

/-- A positive determinant of an arbitrary reference matrix produces positive
entrywise radii whose point-kernel row-Gram neighborhood lies in the explicit
half-determinant event.  The result is deterministic and does not assert that
the row Gram reaches this neighborhood with any probability. -/
theorem exists_positive_radius_for_literalRowGramDetEvent
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : ℝ → ℝ) (fixed : FixedParameters n r) (x : Fin 5 → ℝ)
    (a : Fin 5 → Fin r) (reference : Matrix (Fin 5) (Fin 5) ℝ)
    (href : 0 < reference.det) :
    ∃ rho : Matrix (Fin 5) (Fin 5) ℝ, (∀ i j, 0 < rho i j) ∧
      ∀ rows : Fin n → ℝ × (Fin r → ℝ),
        finiteFiveMatrixEntrywiseClose reference
          (outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram
            e target fixed x a rows) rho →
          nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows) ∈
            sourceInitialHiddenKickQuadraticLiteralLinearizationRowGramDetEvent target
              (fun j ↦ innerKernel fixed (x j)) a (reference.det / 2) := by
  obtain ⟨rho, hrho, hstable⟩ :=
    exists_finiteFiveMatrixEntrywiseClose_det_lower_half_of_det_pos reference href
  refine ⟨rho, hrho, ?_⟩
  intro rows hclose
  exact
    mem_literalRowGramDetEvent_of_fiberEntrywiseClose e rows target fixed x a reference rho
      (reference.det / 2) hstable hclose

end

end MMNNTrain
