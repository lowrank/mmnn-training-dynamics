import MMNNTrain.InitializationOuterFeatureMatrixFiberDirectTaylorEnvironmentTail
import MMNNTrain.InitializationOuterFeatureMatrixFiberDirectTaylorTargetNormCap

/-!
The conditional direct-Taylor four-entry tail with its target cap made explicit.

This removes the last arbitrary deterministic target-norm parameter from the
bounded-environment fiber estimate.  It does not make that environment likely
or replace its random truncated fiber mean by a deterministic reference.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

namespace RealTrigPolynomial

/-- The bounded-environment four-entry tail with the exact centered-target
norm cap supplied automatically. -/
theorem measureReal_outerFeatureFiberDirectTaylor_fourEntryTail_of_environment_row_cap_explicit
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (M : ℕ) {W H ε : ℝ}
    (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hfrequency : ∀ a : Fin n,
      |e ⟨.innerFrequency a, by
        simp [initializationOuterFeatureCoordinates, initializationOuterBiasCoordinates,
          initializationOuterWeightCoordinates]⟩| ≤ 1)
    (hhidden : ∀ a : Fin r, ∀ b : Fin n,
      |e ⟨.hiddenWeight a b, by
        simp [initializationOuterFeatureCoordinates, initializationOuterBiasCoordinates,
          initializationOuterWeightCoordinates]⟩| ≤ H)
    (hε : 0 ≤ ε) :
    (outerFeatureMatrixFiberRowMeasure n r).real
      (finiteTwoGramEntryDeviationBadEvent
        (target.outerFeatureMatrixFiberDirectTaylorRowSumMatrix e M)
        (target.outerFeatureMatrixFiberDirectTaylorOuterWeightTruncatedMeanMatrix e M W) ε) ≤
      8 * outerFeatureMatrixFiberDirectTaylorOuterWeightEnvelopeTailCharge n r W
        (directTaylorEnvironmentSummandCap n r W H M target.centeredTargetL2BasisNormCap) ε := by
  exact measureReal_outerFeatureFiberDirectTaylor_fourEntryTail_of_environment_row_cap
    e target M hW hH hfrequency hhidden
    (fun i ↦ target.norm_centeredTargetL2Basis_le_basisNormCap i) hε

end RealTrigPolynomial

end

end MMNNTrain
