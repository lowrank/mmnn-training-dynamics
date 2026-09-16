import MMNNTrain.InitializationActualTargetGramDeterminantTransfer
import MMNNTrain.InitializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureDirectTaylorExplicitTail
import MMNNTrain.InitializationOuterFeatureMatrixFiberTargetBasisTestReferenceDeterminantTail

/-!
The joint deterministic event for the Cauchy source approximation and the
bounded actual-Gram reference approximation.  Its conclusion is the literal
raw direct-Taylor determinant event.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- The literal determinant threshold obtained from the population reference,
actual-reference error, and source-covariance direct-Taylor error. -/
def directTaylorActualReferenceDeterminantThreshold
    (target : RealTrigPolynomial) (n r : ℕ) (d tolerance epsilon : ℝ) : ℝ :=
  d - (|(initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
    target n r) 0 0| * target.directTaylorActualCovarianceEntryError tolerance epsilon 1 1 +
    |(initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
      target n r) 1 1| * target.directTaylorActualCovarianceEntryError tolerance epsilon 0 0 +
    target.directTaylorActualCovarianceEntryError tolerance epsilon 0 0 *
      target.directTaylorActualCovarianceEntryError tolerance epsilon 1 1 +
    |(initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
      target n r) 0 1| * target.directTaylorActualCovarianceEntryError tolerance epsilon 1 0 +
    |(initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
      target n r) 1 0| * target.directTaylorActualCovarianceEntryError tolerance epsilon 0 1 +
    target.directTaylorActualCovarianceEntryError tolerance epsilon 0 1 *
      target.directTaylorActualCovarianceEntryError tolerance epsilon 1 0)

/-- On the row-energy Cauchy event and outside the actual-Gram reference bad
event, the raw direct-Taylor determinant has the exact covariance-transfer
lower threshold. -/
theorem mem_directTaylorDetLower_of_rowEnergy_and_actualReference
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0)
    (z : InitializationCoordinate n r → ℝ) (N : ℕ)
    (nodeBound energyBound biasBound ε σ : ℝ) (hN : 0 < N) (hσ : 0 ≤ σ)
    (M : ℕ) (tolerance epsilon d : ℝ)
    (hcertificate :
      InitializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureDirectTaylorExplicitTailDegreeCertificate
        n r N energyBound ε σ M tolerance)
    (hdet : d ≤
      (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r).det)
    (hz : z ∈ initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent
        n r 7 N nodeBound energyBound biasBound ε σ ∩
      (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReferenceBadEvent
        target n r epsilon)ᶜ) :
    nonAmplitudeEnvironmentTuple n r z ∈
      target.directTaylorCompressionTargetGramDetLowerEvent M
        (target.directTaylorActualReferenceDeterminantThreshold
          n r d tolerance epsilon) := by
  have hsource : ‖sourceInitialAmplitudeDirectTaylorEuclideanError
      (nonAmplitudeEnvironmentTuple n r z) M‖ ≤ tolerance :=
    initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent_opNorm_sourceInitialAmplitudeDirectTaylorEuclideanError_le_of_explicitTailDegreeCertificate
      N nodeBound energyBound biasBound ε σ z hN hz.1 M tolerance hn hσ hcertificate
  have hgood := (not_mem_finiteTwoGramEntryDeviationBadEvent_iff
    (fun y ↦ target.outerFeatureMatrixFiberTargetBasisTestGramRowSumMatrix
      (outerFeatureMatrixEnvironmentTuple n r y) (initializationOuterFeatureMatrix n r y))
    (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r)
    epsilon z).mp hz.2
  have href : ∀ i j,
      |target.initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix n r z i j -
          initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r i j| ≤
        epsilon := by
    intro i j
    change |target.outerFeatureMatrixFiberTargetBasisTestGramRowSumMatrix
        (outerFeatureMatrixEnvironmentTuple n r z)
        (initializationOuterFeatureMatrix n r z) i j -
        initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r i j| ≤
      epsilon
    exact hgood i j
  unfold directTaylorCompressionTargetGramDetLowerEvent
  exact target.directTaylorCompressionTargetGram_det_lower_of_actualReference_and_error
    hn z M hsource
    (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r) hdet href

end RealTrigPolynomial

end

end MMNNTrain
