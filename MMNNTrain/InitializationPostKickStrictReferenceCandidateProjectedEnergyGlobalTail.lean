import MMNNTrain.FiniteSourceRidgeQuadraticMeasurability
import MMNNTrain.InitializationActualStrictComplementRidgeEnergyGlobalTail
import MMNNTrain.InitializationPostKickStrictReferenceCandidateProjectedEnergyTail
import MMNNTrain.InitializationFrozenHighScalarContinuity

/-!
The global strict-complement ridge-energy tail for the literal frozen-high
first-kick candidate.  Its only former global premise was pair-energy
measurability.  Finite source dimension reduces that premise to the already
continuous candidate feature columns and a measurable finite Gram inverse.

This is a concentration statement for the candidate reference field only.  It
does not compare the actual first kick to that field, reconstruct the literal
residual, or transport a covariance lower bound along gradient descent.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- The exposed frozen-high candidate's covariance-resolvent energy is Borel
in the environment/high pair and strict-complement source input. -/
theorem measurable_initializationPostFirstKickStrictReferenceCandidate_covarianceResolventEnergy
    (target : RealTrigPolynomial) {n r : ℕ} (eta : ℝ) {mu : ℝ} (hmu : 0 < mu) :
    Measurable (fun p :
      (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) ×
        InitialAmplitudeEuclideanSpace n ↦
      inner ℝ
        (finiteRankCovarianceResolvent
          (initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta p.1.1 p.1.2)
          mu hmu
          (initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta p.1.1 p.1.2
            p.2))
        (initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta p.1.1 p.1.2
          p.2)) := by
  apply measurable_uncurry_finiteRankCovarianceResolvent_rangeEnergy
    (fun eh ↦ initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta eh.1 eh.2)
    hmu
  intro k
  exact measurable_initializationPostFirstKickStrictReferenceCandidateFeatureMap_apply
    target eta (EuclideanSpace.basisFun (Fin n) ℝ k)

/-- The literal candidate now satisfies the global strict-complement
covariance-resolvent energy tail.  The exponent is the exact uniform
finite-source Chernoff charge `-mu * threshold / 2 + 1 / 3`. -/
theorem
  initializationPostFirstKickStrictReferenceCandidate_globalEnergyTail
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0) (eta tau : ℝ)
    {mu : ℝ} (hmu : 0 < mu) (threshold : ℝ) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationActualStrictComplementCovarianceResolventEnergyEvent
        (fun e high ↦
          initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e high)
        tau mu hmu threshold) ≤
      ENNReal.ofReal (Real.exp (-(mu * threshold / 2) + mu * mu⁻¹ / 3)) := by
  apply measure_initializationActualStrictComplementCovarianceResolventEnergyEvent_le_exp
    (fun e high ↦
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e high)
    tau hmu threshold mu mu⁻¹ hn hmu.le
  · exact
      measurable_initializationPostFirstKickStrictReferenceCandidate_covarianceResolventEnergy
        target eta hmu
  · intro e high
    exact initializationPostFirstKickStrictReferenceCandidate_strictComplement_trace_le_inv
      target hn eta e high tau hmu
  · exact initializationPostFirstKickStrictReferenceCandidate_inv_trace_half_domain hmu

end

end MMNNTrain
