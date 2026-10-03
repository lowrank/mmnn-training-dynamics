import MMNNTrain.Initialization.EntryEvent.InitializationEntryTaylorTail
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberDirectTaylorSummandEnvelope
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberOuterWeightTruncationTail

/-!
Deterministic direct-Taylor envelopes on a good common environment.

The common environment supplies the fixed-frequency and hidden-weight bounds,
while a retained complete outer row supplies the outer-weight bound.  This is
the analytic premise consumed by the already proved truncated Hoeffding tail.
No probability bound for the common-environment hypothesis is asserted here.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- On a common environment with bounded frequencies and hidden weights, a
retained outer-weight row has the deterministic direct-Taylor correlation
envelope required for fiber concentration. -/
theorem outerFeatureMatrixFiberDirectTaylorCorrelationEnvelope_le_of_environment_row_cap
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (M : ℕ) {W H : ℝ}
    (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hfrequency : ∀ a : Fin n,
      |e ⟨.innerFrequency a, by
        simp [initializationOuterFeatureCoordinates, initializationOuterBiasCoordinates,
          initializationOuterWeightCoordinates]⟩| ≤ 1)
    (hhidden : ∀ a : Fin r, ∀ b : Fin n,
      |e ⟨.hiddenWeight a b, by
        simp [initializationOuterFeatureCoordinates, initializationOuterBiasCoordinates,
          initializationOuterWeightCoordinates]⟩| ≤ H)
    (i : Fin 2) (k : Fin n) (p : ℝ × (Fin r → ℝ))
    (hp : p ∈ outerFeatureMatrixFiberOuterWeightRowGoodSet r W) :
    target.outerFeatureMatrixFiberDirectTaylorCorrelationEnvelope e M i k p ≤
      (1 + entryOuterFeatureDerivativeEnvelope n r W H (M + 1) / M.factorial) *
        ‖target.centeredTargetL2Basis i‖ := by
  unfold outerFeatureMatrixFiberDirectTaylorCorrelationEnvelope
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply add_le_add_right
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply outerFeatureDerivativeEnvelope_le_entryOuterFeatureDerivativeEnvelope _ _ hW hH
  · intro a
    change |nonAmplitudeEnvironmentLift n r
      (nonAmplitudeEnvironmentTuple n r
        (outerFeatureMatrixReassembly n r e (outerFeatureMatrixConstantRows p)))
      (.innerFrequency a)| ≤ 1
    have hnot : InitializationCoordinate.innerFrequency a ∉
        initializationOutputAmplitudeCoordinates n r := by
      simp [initializationOutputAmplitudeCoordinates]
    rw [nonAmplitudeEnvironmentLift, dite_eq_right hnot]
    exact hfrequency a
  · intro l a
    have hnotbad : p ∉ outerFeatureMatrixFiberOuterWeightRowBadSet r W := hp
    have hlt : |p.2 a| < W := lt_of_not_ge fun ha ↦
      hnotbad ((mem_outerFeatureMatrixFiberOuterWeightRowBadSet_iff r W p).mpr ⟨a, ha⟩)
    change |nonAmplitudeEnvironmentLift n r
      (nonAmplitudeEnvironmentTuple n r
        (outerFeatureMatrixReassembly n r e (outerFeatureMatrixConstantRows p)))
      (.outerWeight l a)| ≤ W
    have hnot : InitializationCoordinate.outerWeight l a ∉
        initializationOutputAmplitudeCoordinates n r := by
      simp [initializationOutputAmplitudeCoordinates]
    rw [nonAmplitudeEnvironmentLift, dite_eq_right hnot]
    exact hlt.le
  · intro a b
    change |nonAmplitudeEnvironmentLift n r
      (nonAmplitudeEnvironmentTuple n r
        (outerFeatureMatrixReassembly n r e (outerFeatureMatrixConstantRows p)))
      (.hiddenWeight a b)| ≤ H
    have hnot : InitializationCoordinate.hiddenWeight a b ∉
        initializationOutputAmplitudeCoordinates n r := by
      simp [initializationOutputAmplitudeCoordinates]
    rw [nonAmplitudeEnvironmentLift, dite_eq_right hnot]
    exact hhidden a b

end RealTrigPolynomial

end

end MMNNTrain
