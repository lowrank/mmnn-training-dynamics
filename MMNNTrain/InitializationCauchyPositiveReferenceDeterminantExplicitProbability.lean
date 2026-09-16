import MMNNTrain.InitializationCauchyPositiveReferenceDeterminantProbability

/-!
The fully displayed Cauchy and actual-reference charges for the positive
population-reference direct-Taylor determinant ledger.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- The finite hidden/lattice/row-energy failure charge of the radius-seven
Cauchy event. -/
def cauchyRowEnergyFailure
    (n r N : ℕ) (nodeBound energyBound biasBound ε σ : ℝ) : ℝ :=
  (initializationComplexDiskLatticeEnergyFailureBudget n r 7 N nodeBound energyBound).toReal +
    2 * (r : ℝ) * Real.exp (-biasBound ^ 2 / (2 * (trainableVariance n : ℝ))) +
    (n : ℝ) * (complexDiskLatticeMesh 7 N).card *
      (4 * Real.exp (-(ε / 2) ^ 2 / (2 *
        ((initializationComplexDiskLatticeFullHiddenEnvelope
          n 7 N nodeBound energyBound biasBound) ^ 2 / 3)))) +
    2 * (n : ℝ) * (r : ℝ) * Real.exp (-(3 * σ / 2))

/-- The four-entry actual-reference failure charge at reference tolerance
`epsilon + rho`. -/
def targetBasisTestPopulationReferenceFailure
    (target : RealTrigPolynomial) (n r N : ℕ)
    (profileEpsilon deviation tau epsilon : ℝ) : ℝ :=
  8 * Real.exp (-epsilon ^ 2 / (2 * ∑ _k : Fin n,
    boundedIntervalSubgaussianVariance
      (-target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n)
      (target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n))) +
    (∑ x ∈ compactifiedChordSourceGrid N, ∑ y : compactifiedChordSourceGrid N,
      initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCharge
        n r x y profileEpsilon deviation +
      2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2)))

/-- Positive target energy and the two existing finite tail estimates give one
literal lower probability for the raw direct-Taylor determinant event. -/
theorem measureReal_preimage_directTaylorDetLower_lower_of_explicitTails
    (target : RealTrigPolynomial) (m s N : ℕ)
    (henergy : 0 < target.centeredTargetL2Energy)
    (nodeBound energyBound biasBound sourceEpsilon σ : ℝ)
    (hN : 0 < N) (hnodeBound : 0 < nodeBound) (henergyBound : 0 ≤ energyBound)
    (hbiasBound : 0 ≤ biasBound) (hsourceEpsilon : 0 ≤ sourceEpsilon) (hσ : 0 ≤ σ)
    (M : ℕ) (tolerance : ℝ)
    (hcertificate :
      InitializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureDirectTaylorExplicitTailDegreeCertificate
        (2 + m) (1 + s) N energyBound sourceEpsilon σ M tolerance)
    (k : Fin (2 + m)) (profileEpsilon deviation tau epsilon rho : ℝ)
    (hprofileEpsilon : 0 ≤ profileEpsilon) (hdeviation : 0 ≤ deviation)
    (hdeviation_lt_reference : ∀ x ∈ compactifiedChordSourceGrid N,
      ∀ y ∈ compactifiedChordSourceGrid N,
        deviation < initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel
          (2 + m) (1 + s) x y)
    (hbudget : target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 *
      (deviation + initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
        (2 + m) (1 + s) N tau) ≤ rho)
    (htau : 0 ≤ tau) (hepsilon : 0 ≤ epsilon) :
    1 - cauchyRowEnergyFailure (2 + m) (1 + s) N
        nodeBound energyBound biasBound sourceEpsilon σ -
      target.targetBasisTestPopulationReferenceFailure (2 + m) (1 + s) N
        profileEpsilon deviation tau epsilon ≤
      (initializationProbabilitySpace (2 + m) (1 + s) :
        Measure (InitializationCoordinate (2 + m) (1 + s) → ℝ)).real
        ((nonAmplitudeEnvironmentTuple (2 + m) (1 + s)) ⁻¹'
          target.directTaylorCompressionTargetGramDetLowerEvent M
            (target.directTaylorActualReferenceDeterminantThreshold
              (2 + m) (1 + s)
              ((initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
                target (2 + m) (1 + s)).det / 2)
              tolerance (epsilon + rho))) := by
  apply target.measureReal_preimage_directTaylorDetLower_lower_of_rowEnergy_and_centeredTargetEnergy
    m s henergy N nodeBound energyBound biasBound sourceEpsilon σ hN hσ M tolerance
    (epsilon + rho) hcertificate
  · simpa only [cauchyRowEnergyFailure, sub_sub] using
      initialization_complexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent_measureReal_lower
        (2 + m) (1 + s) 7 nodeBound energyBound biasBound N (by omega) (by omega)
        (by norm_num) hN hnodeBound henergyBound hbiasBound hsourceEpsilon hσ
  · simpa only [targetBasisTestPopulationReferenceFailure] using
      measureReal_targetBasisTestPopulationReferenceBadEvent_le
        k (by omega) (by omega) hN target profileEpsilon deviation tau epsilon rho
        hprofileEpsilon hdeviation hdeviation_lt_reference hbudget htau hepsilon

end RealTrigPolynomial

end

end MMNNTrain
