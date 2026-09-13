import MMNNTrain.InitializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureDirectTaylorCovarianceLowerTransfer
import MMNNTrain.InitializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent
import MMNNTrain.OuterCovariancePL
import MMNNTrain.TargetRegularity

/-!
The literal finite probability ledger combined with the conditional
row-energy covariance lower-form handoff.  The high-sector lower form and
the factored residual inequality remain explicit hypotheses.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- If a direct-Taylor high covariance has the stated lower form throughout
the row-energy event, then the event retains its finite initialization ledger
and the raw covariance has the perturbed lower form at every point of it.
This is a conditional interface, not a proof of the high-sector lower form. -/
theorem initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent_measureReal_and_covarianceLower_of_residual
    (n r : ℕ) (hn : n ≠ 0) (hr : r ≠ 0)
    (nodeBound energyBound biasBound : ℝ) (N : ℕ)
    (hN : 0 < N) (hnodeBound : 0 < nodeBound)
    (henergyBound : 0 ≤ energyBound) (hbiasBound : 0 ≤ biasBound)
    {ε σ : ℝ} (hε : 0 ≤ ε) (hσ : 0 ≤ σ)
    (M : ℕ) (hM : 10 ≤ M) {δ τ κ : ℝ}
    (hresidual : ((2 : ℝ)⁻¹) ^ (M + 1) *
        initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10ResidualEnvelopeHSNorm
          n r N energyBound ε σ M ≤ δ)
    (hτ : 0 < τ)
    (hlower : ∀ z ∈ initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent
        n r 7 N nodeBound energyBound biasBound ε σ,
      ∀ f : Lp ℝ 2 normalizedIntervalMeasure,
        κ * ‖f‖ ^ 2 ≤
          inner ℝ (rawInitializationOutputFeatureDirectTaylorHighCovariance z M τ f) f) :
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
          (κ - (2 * (δ + τ) + (δ + τ) ^ 2)) * ‖f‖ ^ 2 ≤
            inner ℝ (normalizedOutputFeatureCovariance (decodeInitialization z).1
              (decodeInitialization z).2 f) f := by
  refine ⟨?_, ?_⟩
  · exact
      initialization_complexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent_measureReal_lower
        n r 7 nodeBound energyBound biasBound N hn hr (by norm_num) hN hnodeBound
        henergyBound hbiasBound hε hσ
  · intro z hz f
    exact
      initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent_normalizedOutputFeatureCovariance_quadratic_lower_of_residual
        hn N nodeBound energyBound biasBound ε σ z hN hz M hM hresidual hτ
        (hlower z hz) f

/-- The row-energy event's probability ledger and a supplied global
high-sector covariance lower form give the concrete initialized PL inequality
at every accepted sample.  The high-sector lower form is still the unresolved
analytic input; this theorem only removes the repeated covariance-to-gradient
conversion. -/
theorem initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent_measureReal_and_PL
    (n r : ℕ) (hn : n ≠ 0) (hr : r ≠ 0)
    (nodeBound energyBound biasBound : ℝ) (N : ℕ)
    (hN : 0 < N) (hnodeBound : 0 < nodeBound)
    (henergyBound : 0 ≤ energyBound) (hbiasBound : 0 ≤ biasBound)
    {ε σ : ℝ} (hε : 0 ≤ ε) (hσ : 0 ≤ σ)
    (M : ℕ) (hM : 10 ≤ M) {δ τ κ : ℝ}
    (hresidual : ((2 : ℝ)⁻¹) ^ (M + 1) *
        initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10ResidualEnvelopeHSNorm
          n r N energyBound ε σ M ≤ δ)
    (hτ : 0 < τ)
    (hlower : ∀ z ∈ initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent
        n r 7 N nodeBound energyBound biasBound ε σ,
      ∀ f : Lp ℝ 2 normalizedIntervalMeasure,
        κ * ‖f‖ ^ 2 ≤
          inner ℝ (rawInitializationOutputFeatureDirectTaylorHighCovariance z M τ f) f)
    (target : RealTrigPolynomial) :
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
        (n : ℝ) * (2 * (κ - (2 * (δ + τ) + (δ + τ) ^ 2))) *
          populationLoss (decodeInitialization z).1 (decodeInitialization z).2 target.eval ≤
        trainableNormSq
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval) := by
  have hgood :=
    initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent_measureReal_and_covarianceLower_of_residual
      n r hn hr nodeBound energyBound biasBound N hN hnodeBound henergyBound hbiasBound hε hσ
      M hM hresidual hτ hlower
  refine ⟨hgood.1, ?_⟩
  intro z hz
  apply populationGradient_pl_of_normalizedOutputFeatureCovariance_energy_lower
    (decodeInitialization z).1 (decodeInitialization z).2 target.continuous_eval
    (2 * (κ - (2 * (δ + τ) + (δ + τ) ^ 2))) hn
  have hquadratic := hgood.2 z hz
    (residualL2 (decodeInitialization z).1 (decodeInitialization z).2 target.continuous_eval)
  rw [← real_inner_self_eq_norm_sq,
    residualL2_inner_self_eq_two_populationLoss
      (decodeInitialization z).1 (decodeInitialization z).2 target.continuous_eval] at hquadratic
  calc
    2 * (κ - (2 * (δ + τ) + (δ + τ) ^ 2)) *
        populationLoss (decodeInitialization z).1 (decodeInitialization z).2 target.eval =
        (κ - (2 * (δ + τ) + (δ + τ) ^ 2)) *
          (2 * populationLoss (decodeInitialization z).1 (decodeInitialization z).2 target.eval) := by
            ring
    _ ≤ _ := hquadratic

end

end MMNNTrain
