import MMNNTrain.InitializationCauchyRelativeBandHiddenEnergyFailureBudget

/-!
The diagonal width-rank calibration is translated directly into the index
convention of the Cauchy direct-Taylor determinant theorem.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- A calibrated diagonal `(t,t)` relative-band package feeds the Cauchy
determinant theorem without a manual conversion to `(2+m,1+s)`. -/
theorem measureReal_diagonalDirectTaylorDetLower_lower_of_calibratedFailure
    (target : RealTrigPolynomial) {t N : ℕ}
    (ht : 5 ≤ t) (henergy : 0 < target.centeredTargetL2Energy)
    (nodeBound energyBound biasBound sourceEpsilon sigma : ℝ)
    (hN : 0 < N) (hnodeBound : 0 < nodeBound) (henergyBound : 0 ≤ energyBound)
    (hbiasBound : 0 ≤ biasBound) (hsourceEpsilon : 0 ≤ sourceEpsilon) (hsigma : 0 ≤ sigma)
    (M : ℕ) (tolerance : ℝ)
    (hcertificate :
      InitializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureDirectTaylorExplicitTailDegreeCertificate
        t t N energyBound sourceEpsilon sigma M tolerance)
    (delta eta epsilon rho failureBudget q : ℝ)
    (hdelta : 0 ≤ delta) (hdelta_lt_one : delta < 1)
    (hdelta_rank : 2 / (9 * (t : ℝ) + 2) ≤ delta)
    (heta : 0 ≤ eta) (hepsilon : 0 ≤ epsilon)
    (hfailureBudget : 0 < failureBudget)
    (hfailureBudget_le : failureBudget ≤ 4 * (t : ℝ) * (t : ℝ))
    (hbudget : target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 *
      (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
          t delta eta +
        initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
          t t N
          (initializationAllHiddenWeightRowEnergyThreshold t t failureBudget)) ≤ rho)
    (hfailure : target.targetBasisTestPopulationReferenceRelativeBandHiddenEnergyFailure
      t t N delta eta epsilon failureBudget < q) :
    1 - cauchyRowEnergyFailure t t N
        nodeBound energyBound biasBound sourceEpsilon sigma - q ≤
      (initializationProbabilitySpace t t :
        Measure (InitializationCoordinate t t → ℝ)).real
        ((nonAmplitudeEnvironmentTuple t t) ⁻¹'
          target.directTaylorCompressionTargetGramDetLowerEvent M
            (target.directTaylorActualReferenceDeterminantThreshold t t
              ((initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
                target t t).det / 2)
              tolerance (epsilon + rho))) := by
  let m : ℕ := t - 2
  let s : ℕ := t - 1
  have htwo : 2 + m = t := by
    dsimp only [m]
    omega
  have hone : 1 + s = t := by
    dsimp only [s]
    omega
  let k : Fin (2 + m) := ⟨0, by omega⟩
  have hcertificate' :
      InitializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureDirectTaylorExplicitTailDegreeCertificate
        (2 + m) (1 + s) N energyBound sourceEpsilon sigma M tolerance := by
    simpa only [htwo, hone] using hcertificate
  have hbase := target.measureReal_preimage_directTaylorDetLower_lower_of_relativeBandHiddenEnergyFailure_lt
    m s N henergy nodeBound energyBound biasBound sourceEpsilon sigma hN hnodeBound henergyBound
      hbiasBound hsourceEpsilon hsigma M tolerance hcertificate' k delta eta epsilon rho
      failureBudget q hdelta hdelta_lt_one (by simpa only [hone] using hdelta_rank) heta
      hepsilon hfailureBudget (by simpa only [htwo, hone] using hfailureBudget_le)
      (by simpa only [htwo, hone] using hbudget) (by simpa only [htwo, hone] using hfailure)
  have htwoNat : 2 + (t - 2) = t := by omega
  have honeNat : 1 + (t - 1) = t := by omega
  dsimp only [m, s] at hbase
  rw [htwoNat, honeNat] at hbase
  exact hbase

end RealTrigPolynomial

end

end MMNNTrain
