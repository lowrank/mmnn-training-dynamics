import MMNNTrain.InitializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureDirectTaylorCovarianceProbability
import MMNNTrain.RowEnergyCauchyLogDegreeResidual

/-!
The row-energy initialization ledger at its named scalar logarithmic degree.
The analytic high-sector lower form remains an explicit premise; this module
only eliminates the separate Cauchy residual premise.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The finite row-energy ledger and covariance handoff at the named degree.
The supplied `hlower` is still the unresolved raw high-sector lower form. -/
theorem rowEnergy_logDegree_measureReal_and_covarianceLower
    (n r : ℕ) (hn : n ≠ 0) (hr : r ≠ 0)
    (nodeBound energyBound biasBound : ℝ) (N : ℕ)
    (hN : 0 < N) (hnodeBound : 0 < nodeBound)
    (henergyBound : 0 ≤ energyBound) (hbiasBound : 0 ≤ biasBound)
    {ε σ : ℝ} (hε : 0 ≤ ε) (hσ : 0 ≤ σ)
    (tolerance : ℝ) (htolerance : 0 < tolerance) {τ κ : ℝ} (hτ : 0 < τ)
    (hlower : ∀ z ∈ initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent
        n r 7 N nodeBound energyBound biasBound ε σ,
      ∀ f : Lp ℝ 2 normalizedIntervalMeasure,
        κ * ‖f‖ ^ 2 ≤
          inner ℝ (rawInitializationOutputFeatureDirectTaylorHighCovariance z
            (initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureDirectTaylorLogDegree
              n r N energyBound ε σ tolerance) τ f) f) :
    1 - (initializationComplexDiskLatticeEnergyFailureBudget
      n r 7 N nodeBound energyBound).toReal -
        2 * (r : ℝ) * Real.exp (-biasBound ^ 2 /
          (2 * (trainableVariance n : ℝ))) -
        (n : ℝ) * (complexDiskLatticeMesh 7 N).card *
          (4 * Real.exp (-(ε / 2) ^ 2 /
            (2 * ((initializationComplexDiskLatticeFullHiddenEnvelope
              n 7 N nodeBound energyBound biasBound) ^ 2 / 3)))) -
        2 * (n : ℝ) * (r : ℝ) * Real.exp (-(3 * σ / 2)) ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent
          n r 7 N nodeBound energyBound biasBound ε σ) ∧
      ∀ z ∈ initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent
          n r 7 N nodeBound energyBound biasBound ε σ,
        ∀ f : Lp ℝ 2 normalizedIntervalMeasure,
          (κ - (2 * (tolerance + τ) + (tolerance + τ) ^ 2)) * ‖f‖ ^ 2 ≤
            inner ℝ (normalizedOutputFeatureCovariance (decodeInitialization z).1
              (decodeInitialization z).2 f) f := by
  let M :=
    initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureDirectTaylorLogDegree
      n r N energyBound ε σ tolerance
  have hcertificate :
      InitializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureDirectTaylorExplicitTailDegreeCertificate
        n r N energyBound ε σ M tolerance := by
    simpa only [M] using
      initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureDirectTaylorExplicitTailDegreeCertificate_of_logDegree
        n r N energyBound ε σ tolerance hσ htolerance
  have hresidual : ((2 : ℝ)⁻¹) ^ (M + 1) *
      initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10ResidualEnvelopeHSNorm
        n r N energyBound ε σ M ≤ tolerance := by
    simpa only [M] using
      rowEnergyCauchyResidual_logDegree_le n r N energyBound ε σ tolerance hn hσ htolerance
  have hlowerM : ∀ z ∈ initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent
      n r 7 N nodeBound energyBound biasBound ε σ,
      ∀ f : Lp ℝ 2 normalizedIntervalMeasure,
        κ * ‖f‖ ^ 2 ≤
          inner ℝ (rawInitializationOutputFeatureDirectTaylorHighCovariance z M τ f) f := by
    simpa only [M] using hlower
  simpa only [M] using
    initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent_measureReal_and_covarianceLower_of_residual
      n r hn hr nodeBound energyBound biasBound N hN hnodeBound henergyBound hbiasBound hε hσ
      M hcertificate.1 hresidual hτ hlowerM

end

end MMNNTrain
