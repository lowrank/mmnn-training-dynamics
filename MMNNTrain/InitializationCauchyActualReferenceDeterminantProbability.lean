import MMNNTrain.InitializationCauchyActualReferenceDeterminantEvent
import MMNNTrain.MeasureRealIntersectionTailLowerBound

/-!
The probability ledger for the Cauchy source event intersected with the
bounded actual-Gram reference event.  Its two input charges remain explicit.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- A row-energy Cauchy lower probability and an actual-reference upper tail
bound give a lower probability for the raw direct-Taylor determinant event. -/
theorem measureReal_preimage_directTaylorDetLower_lower_of_rowEnergy_and_actualReference
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0)
    (N : ℕ) (nodeBound energyBound biasBound ε σ : ℝ)
    (hN : 0 < N) (hσ : 0 ≤ σ) (M : ℕ) (tolerance epsilon d : ℝ)
    (hcertificate :
      InitializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureDirectTaylorExplicitTailDegreeCertificate
        n r N energyBound ε σ M tolerance)
    (hdet : d ≤
      (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r).det)
    {lower failure : ℝ}
    (hrow : lower ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent
          n r 7 N nodeBound energyBound biasBound ε σ))
    (href :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReferenceBadEvent
          target n r epsilon) ≤ failure) :
    lower - failure ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        ((nonAmplitudeEnvironmentTuple n r) ⁻¹'
          target.directTaylorCompressionTargetGramDetLowerEvent M
            (target.directTaylorActualReferenceDeterminantThreshold
              n r d tolerance epsilon)) := by
  let good := initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent
    n r 7 N nodeBound energyBound biasBound ε σ
  let bad := initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReferenceBadEvent
    target n r epsilon
  have hinter := measureReal_inter_compl_lower_of_measure_le
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
    good bad hrow href
  calc
    lower - failure ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          (good ∩ badᶜ) := hinter
    _ ≤ (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        ((nonAmplitudeEnvironmentTuple n r) ⁻¹'
          target.directTaylorCompressionTargetGramDetLowerEvent M
            (target.directTaylorActualReferenceDeterminantThreshold
              n r d tolerance epsilon)) := by
      apply measureReal_mono
      intro z hz
      exact target.mem_directTaylorDetLower_of_rowEnergy_and_actualReference
        hn z N nodeBound energyBound biasBound ε σ hN hσ M tolerance epsilon d
        hcertificate hdet hz
      exact measure_ne_top _ _

end RealTrigPolynomial

end

end MMNNTrain
