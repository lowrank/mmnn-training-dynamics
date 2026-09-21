import MMNNTrain.InitializationActualTargetGramNonAmplitudeInvariance
import MMNNTrain.InitializationDirectTaylorH10CovarianceTransport
import MMNNTrain.InitializationPostKickStrictReferenceCandidateKickTransport

/-!
The direct-Taylor strict-split version of the literal first-kick target-margin
transport.  It combines the zero-step determinant certificate with the native
direct-Taylor high/complement covariance comparison.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

private abbrev frozenHighCovarianceMargin_of_det_sourceL2 :=
  initializationPostFirstKickStrictFrozenHighCovariance_lower_on_target_of_zeroStep_det_and_sourceL2

/-- A raw target-Gram determinant lower bound and direct-Taylor source radii
give a target-local lower form for the actual first-kick covariance. -/
theorem initializationPostKickCovariance_lower_on_target_of_referenceDet_event_and_directTaylorH10
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0)
    (tau expansion : ℝ) (z : InitializationCoordinate n r → ℝ)
    (D H E L : ℝ) {d : ℝ} (hd : 0 ≤ d)
    (hdet : z ∈ initializationOuterFeatureMatrixFiberTargetBasisTestReferenceDetLowerEvent
      target n r d)
    (hD : ‖initialResidualOffsetL2 (nonAmplitudeEnvironmentTuple n r z) target.eval
      target.continuous_eval‖ ≤ D)
    (hH : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationDirectTaylorH10StrictEnvironmentHigh n r M tau z).2‖ ≤ H)
    (hE : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationDirectTaylorH10StrictComplement n r M tau z)‖ ≤ E)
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
    frozenHighCovarianceMargin_of_det_sourceL2 target
      hn (nonAmplitudeEnvironmentTuple n r z)
      (initializationDirectTaylorH10StrictEnvironmentHigh n r M tau z).2
      expansion D H L hd hdetLift hD hH hL hrow f hf
  have hcomparison :=
    initializationPostKickCovariance_etaKick_sub_directTaylorH10FrozenHigh_le_of_sourceL2
      target hn tau expansion z D H E L hD hH hE hL hrow
  apply quadratic_lower_at_vector_sub_opNorm
    (initializationPostFirstKickStrictFrozenHighOutputFeatureCovariance target
      (etaKick n r expansion) (nonAmplitudeEnvironmentTuple n r z)
      (initializationDirectTaylorH10StrictEnvironmentHigh n r M tau z).2)
    (initializationPostFirstKickOutputFeatureCovariance target (etaKick n r expansion) z)
    (d / ((1 + target.centeredTargetL2Energy) * max 1 target.centeredTargetL2Energy) -
      2 * (L * (Real.sqrt (r : ℝ) * |expansion| * (2 * H * (D + H)))))
    (2 * (L * (Real.sqrt (r : ℝ) * |expansion| * (2 * E * (D + 2 * H + E))))) f
  · exact hfrozen
  · rw [norm_sub_rev]
    exact hcomparison

end RealTrigPolynomial

end

end MMNNTrain
