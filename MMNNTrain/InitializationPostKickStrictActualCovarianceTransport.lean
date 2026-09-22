import MMNNTrain.InitializationActualTargetGramNonAmplitudeInvariance
import MMNNTrain.InitializationFullEntryEvent
import MMNNTrain.InitializationPostKickStrictReferenceCandidateKickTransport
import MMNNTrain.InitializationPostKickStrictScoreCovariance

/-!
Eventwise assembly of the initial target-Gram determinant, frozen-high
first-kick margin, and actual-versus-frozen covariance comparison.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- On the existing raw target-Gram determinant event, the literal post-kick
covariance has the target-subspace margin obtained by charging both the
frozen-high kick motion and the actual/frozen comparison. -/
theorem initializationPostKickCovariance_lower_on_target_of_referenceDet_event_and_sourceL2
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0)
    (tau expansion : ℝ) (z : InitializationCoordinate n r → ℝ)
    (D H E L : ℝ) {d : ℝ} (hd : 0 ≤ d)
    (hdet : z ∈ initializationOuterFeatureMatrixFiberTargetBasisTestReferenceDetLowerEvent
      target n r d)
    (hD : ‖initialResidualOffsetL2 (nonAmplitudeEnvironmentTuple n r z) target.eval
      target.continuous_eval‖ ≤ D)
    (hH : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2‖ ≤ H)
    (hE : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationActualStrictComplement (n := n) (r := r) M tau z)‖ ≤ E)
    (hL : 0 ≤ L)
    (hrow : ∀ k : Fin n, ∑ i, |(decodeInitialization z).1.outerWeight k i| ≤ L)
    (f : Lp ℝ 2 normalizedIntervalMeasure) (hf : f ∈ target.targetL2Subspace) :
    (d / ((1 + target.centeredTargetL2Energy) * max 1 target.centeredTargetL2Energy) -
        2 * (L * (Real.sqrt (r : ℝ) * |expansion| * (2 * H * (D + H)))) -
        2 * (L * (Real.sqrt (r : ℝ) * |expansion| * (2 * E * (D + 2 * H + E))))) *
        ‖f‖ ^ 2 ≤
      inner ℝ (initializationPostFirstKickOutputFeatureCovariance target
        (etaKick n r expansion) z f) f := by
  have hdetLift : d ≤
      (target.initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix n r
        (nonAmplitudeEnvironmentLift n r (nonAmplitudeEnvironmentTuple n r z))).det :=
    target.targetBasisTestReferenceDetLowerEvent_nonAmplitudeActualGram_det_le z hdet
  have hfrozen :=
    target.initializationPostFirstKickStrictFrozenHighCovariance_lower_on_target_of_zeroStep_det_and_sourceL2
      hn (nonAmplitudeEnvironmentTuple n r z)
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2
      expansion D H L hd hdetLift hD hH hL hrow f hf
  have hcomparison :=
    initializationPostKickCovariance_etaKick_sub_frozenHigh_le_of_sourceL2_bounds
      target hn tau expansion z D H E L hD hH hE hL hrow
  apply quadratic_lower_at_vector_sub_opNorm
    (initializationPostFirstKickStrictFrozenHighOutputFeatureCovariance target
      (etaKick n r expansion) (nonAmplitudeEnvironmentTuple n r z)
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2)
    (initializationPostFirstKickOutputFeatureCovariance target (etaKick n r expansion) z)
    (d / ((1 + target.centeredTargetL2Energy) * max 1 target.centeredTargetL2Energy) -
      2 * (L * (Real.sqrt (r : ℝ) * |expansion| * (2 * H * (D + H)))))
    (2 * (L * (Real.sqrt (r : ℝ) * |expansion| * (2 * E * (D + 2 * H + E))))) f
  · exact hfrozen
  · rw [norm_sub_rev]
    exact hcomparison

/-- The full-entry coordinate cap supplies the row envelope required by the
previous covariance transport theorem.  This specialization exposes the
literal `(r : ℝ) * W` choice and removes one repeated interface premise. -/
theorem initializationPostKickCovariance_lower_on_target_of_referenceDet_event_and_fullEntry
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0)
    (tau expansion : ℝ) (z : InitializationCoordinate n r → ℝ)
    (D highBound E B A W H : ℝ) {d : ℝ} (hd : 0 ≤ d)
    (hdet : z ∈ initializationOuterFeatureMatrixFiberTargetBasisTestReferenceDetLowerEvent
      target n r d)
    (hfull : z ∈ fullEntryEvent n r B A W H)
    (hD : ‖initialResidualOffsetL2 (nonAmplitudeEnvironmentTuple n r z) target.eval
      target.continuous_eval‖ ≤ D)
    (hhigh : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2‖ ≤ highBound)
    (hE : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationActualStrictComplement (n := n) (r := r) M tau z)‖ ≤ E)
    (hW : 0 ≤ W)
    (f : Lp ℝ 2 normalizedIntervalMeasure) (hf : f ∈ target.targetL2Subspace) :
    (d / ((1 + target.centeredTargetL2Energy) * max 1 target.centeredTargetL2Energy) -
        2 * (((r : ℝ) * W) *
          (Real.sqrt (r : ℝ) * |expansion| * (2 * highBound * (D + highBound)))) -
        2 * (((r : ℝ) * W) *
          (Real.sqrt (r : ℝ) * |expansion| * (2 * E * (D + 2 * highBound + E))))) *
        ‖f‖ ^ 2 ≤
      inner ℝ (initializationPostFirstKickOutputFeatureCovariance target
        (etaKick n r expansion) z f) f := by
  exact initializationPostKickCovariance_lower_on_target_of_referenceDet_event_and_sourceL2
    target hn tau expansion z D highBound E ((r : ℝ) * W) hd hdet hD hhigh hE
    (mul_nonneg (Nat.cast_nonneg _) hW)
    (fun k ↦ fullEntryEvent_decoded_outerWeight_row_sum_le B A W H z hfull k) f hf

end RealTrigPolynomial

end

end MMNNTrain
