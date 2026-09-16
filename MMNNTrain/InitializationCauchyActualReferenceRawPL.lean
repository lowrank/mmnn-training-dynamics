import MMNNTrain.InitializationCauchyActualReferenceDeterminantEvent
import MMNNTrain.TargetDirectTaylorCompressionResidual

/-!
The direct raw route from the Cauchy/reference determinant event to initial
target-relative PL.  It uses the finite uncut direct-Taylor compression, not
the one-way high-sector comparison.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- On the Cauchy/reference determinant event, a relative target-residual
estimate gives the literal initialized population-gradient PL inequality. -/
theorem populationGradient_pl_of_rowEnergy_and_actualReference
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0)
    (z : InitializationCoordinate n r → ℝ) (N : ℕ)
    (nodeBound energyBound biasBound ε σ : ℝ) (hN : 0 < N) (hσ : 0 ≤ σ)
    (M : ℕ) (tolerance epsilon d : ℝ)
    (hcertificate :
      InitializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureDirectTaylorExplicitTailDegreeCertificate
        n r N energyBound ε σ M tolerance)
    (hdet : d ≤
      (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r).det)
    (hthreshold : 0 ≤ target.directTaylorActualReferenceDeterminantThreshold
      n r d tolerance epsilon)
    (relativeError : ℝ) (hrelativeError_nonneg : 0 ≤ relativeError)
    (hrelativeError : relativeError < 1)
    (hcoefficient : 0 ≤
      target.directTaylorActualReferenceDeterminantThreshold n r d tolerance epsilon /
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
        n r 7 N nodeBound energyBound biasBound ε σ ∩
      (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReferenceBadEvent
        target n r epsilon)ᶜ) :
    (n : ℝ) *
        (2 * ((target.directTaylorActualReferenceDeterminantThreshold n r d tolerance epsilon /
          ((1 + tolerance) ^ 2 * (1 + target.centeredTargetL2Energy) *
            max 1 target.centeredTargetL2Energy) - (2 * tolerance + tolerance ^ 2)) *
          (1 - relativeError) ^ 2 - 2 * relativeError)) *
        populationLoss (decodeInitialization z).1 (decodeInitialization z).2 target.eval ≤
      trainableNormSq
        (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval) := by
  have hsource : ‖sourceInitialAmplitudeDirectTaylorEuclideanError
      (nonAmplitudeEnvironmentTuple n r z) M‖ ≤ tolerance :=
    initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent_opNorm_sourceInitialAmplitudeDirectTaylorEuclideanError_le_of_explicitTailDegreeCertificate
      N nodeBound energyBound biasBound ε σ z hN hz.1 M tolerance hn hσ hcertificate
  have hraw := target.mem_directTaylorDetLower_of_rowEnergy_and_actualReference
    hn z N nodeBound energyBound biasBound ε σ hN hσ M tolerance epsilon d
    hcertificate hdet hz
  change target.directTaylorActualReferenceDeterminantThreshold n r d tolerance epsilon ≤
    (target.directTaylorCompressionTargetGram (nonAmplitudeEnvironmentTuple n r z) M).det at hraw
  have htrace := target.directTaylorCompressionTargetGram_trace_le_of_error
    hn (nonAmplitudeEnvironmentTuple n r z) M hsource
  have htolerance : 0 ≤ tolerance := (norm_nonneg _).trans hsource
  have hT : 0 < (1 + tolerance) ^ 2 * (1 + target.centeredTargetL2Energy) := by
    have hsum : 0 < 1 + tolerance := by linarith
    have henergy := target.centeredTargetL2Energy_nonneg
    positivity
  exact target.populationGradient_pl_of_targetProjection_relativeResidual_ofRawTaylorDet
    hn z M hsource hthreshold hraw htrace hT relativeError hrelativeError_nonneg
    hrelativeError hcoefficient hresidual

end RealTrigPolynomial

end

end MMNNTrain
