import MMNNTrain.InitializationCauchyActualReferenceRawPL
import MMNNTrain.InitializationNearIdentityTwoRowTargetBasisTestWitness

/-!
The raw Cauchy initial PL bridge with the deterministic reference positivity
discharged by the two-row near-identity witness.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- Positive centered target energy removes the reference-determinant input
from the raw Cauchy initial PL bridge at widths `2 + m` and ranks `1 + s`. -/
theorem populationGradient_pl_of_rowEnergy_and_centeredTargetEnergy
    (target : RealTrigPolynomial) (m s : ℕ)
    (henergy : 0 < target.centeredTargetL2Energy)
    (z : InitializationCoordinate (2 + m) (1 + s) → ℝ) (N : ℕ)
    (nodeBound energyBound biasBound ε σ : ℝ) (hN : 0 < N) (hσ : 0 ≤ σ)
    (M : ℕ) (tolerance epsilon : ℝ)
    (hcertificate :
      InitializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureDirectTaylorExplicitTailDegreeCertificate
        (2 + m) (1 + s) N energyBound ε σ M tolerance)
    (hthreshold : 0 < target.directTaylorActualReferenceDeterminantThreshold
      (2 + m) (1 + s)
      ((initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
        target (2 + m) (1 + s)).det / 2)
      tolerance epsilon)
    (relativeError : ℝ) (hrelativeError_nonneg : 0 ≤ relativeError)
    (hrelativeError : relativeError < 1)
    (hcoefficient : 0 ≤
      target.directTaylorActualReferenceDeterminantThreshold (2 + m) (1 + s)
        ((initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
          target (2 + m) (1 + s)).det / 2) tolerance epsilon /
        ((1 + tolerance) ^ 2 * (1 + target.centeredTargetL2Energy) *
          max 1 target.centeredTargetL2Energy) - (2 * tolerance + tolerance ^ 2))
    (hresidual :
      ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2 target.continuous_eval -
          target.targetL2StarProjection
            (residualL2 (decodeInitialization z).1 (decodeInitialization z).2
              target.continuous_eval)‖ ≤
        relativeError * ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval‖)
    (hz : z ∈ initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent
        (2 + m) (1 + s) 7 N nodeBound energyBound biasBound ε σ ∩
      (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReferenceBadEvent
        target (2 + m) (1 + s) epsilon)ᶜ) :
    ((2 + m : ℕ) : ℝ) *
        (2 * ((target.directTaylorActualReferenceDeterminantThreshold (2 + m) (1 + s)
          ((initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
            target (2 + m) (1 + s)).det / 2) tolerance epsilon /
          ((1 + tolerance) ^ 2 * (1 + target.centeredTargetL2Energy) *
            max 1 target.centeredTargetL2Energy) - (2 * tolerance + tolerance ^ 2)) *
          (1 - relativeError) ^ 2 - 2 * relativeError)) *
        populationLoss (decodeInitialization z).1 (decodeInitialization z).2 target.eval ≤
      trainableNormSq
        (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval) := by
  have hreference : 0 <
      (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
        target (2 + m) (1 + s)).det :=
    target.det_targetBasisTestPopulationReference_pos_of_centeredTargetL2Energy_pos m s henergy
  exact target.populationGradient_pl_of_rowEnergy_and_actualReference
    (n := 2 + m) (r := 1 + s) (by omega) z N nodeBound energyBound biasBound ε σ hN hσ M
    tolerance epsilon
    ((initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
      target (2 + m) (1 + s)).det / 2)
    hcertificate (by linarith) hthreshold.le relativeError hrelativeError_nonneg hrelativeError
    hcoefficient hresidual hz

end RealTrigPolynomial

end

end MMNNTrain
