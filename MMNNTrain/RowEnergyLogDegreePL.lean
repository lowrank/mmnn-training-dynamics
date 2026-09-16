import MMNNTrain.RowEnergyLogDegreeCovarianceProbability

/-!
The initialized population PL consequence of the row-energy logarithmic-degree
ledger.  It remains conditional on the unresolved high-sector covariance lower
form and makes no positive-time or first-hitting assertion.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- At the named degree, the row-energy ledger and a supplied high-sector
lower form give the concrete initialized population PL inequality. -/
theorem rowEnergy_logDegree_measureReal_and_PL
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
              n r N energyBound ε σ tolerance) τ f) f)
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
        (n : ℝ) * (2 * (κ - (2 * (tolerance + τ) + (tolerance + τ) ^ 2))) *
          populationLoss (decodeInitialization z).1 (decodeInitialization z).2 target.eval ≤
        trainableNormSq
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval) := by
  have hgood := rowEnergy_logDegree_measureReal_and_covarianceLower
    n r hn hr nodeBound energyBound biasBound N hN hnodeBound henergyBound hbiasBound hε hσ
    tolerance htolerance hτ hlower
  refine ⟨hgood.1, ?_⟩
  intro z hz
  apply populationGradient_pl_of_normalizedOutputFeatureCovariance_energy_lower
    (decodeInitialization z).1 (decodeInitialization z).2 target.continuous_eval
    (2 * (κ - (2 * (tolerance + τ) + (tolerance + τ) ^ 2))) hn
  have hquadratic := hgood.2 z hz
    (residualL2 (decodeInitialization z).1 (decodeInitialization z).2 target.continuous_eval)
  rw [← real_inner_self_eq_norm_sq,
    residualL2_inner_self_eq_two_populationLoss
      (decodeInitialization z).1 (decodeInitialization z).2 target.continuous_eval] at hquadratic
  calc
    2 * (κ - (2 * (tolerance + τ) + (tolerance + τ) ^ 2)) *
        populationLoss (decodeInitialization z).1 (decodeInitialization z).2 target.eval =
        (κ - (2 * (tolerance + τ) + (tolerance + τ) ^ 2)) *
          (2 * populationLoss (decodeInitialization z).1 (decodeInitialization z).2 target.eval) := by
            ring
    _ ≤ _ := hquadratic

end

end MMNNTrain
