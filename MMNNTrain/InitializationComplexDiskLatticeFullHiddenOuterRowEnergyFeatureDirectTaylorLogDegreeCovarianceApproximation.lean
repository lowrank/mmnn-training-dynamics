import MMNNTrain.InitializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureDirectTaylorDegreeCovarianceApproximation
import MMNNTrain.InitializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureDirectTaylorLogDegree

/-!
The raw covariance approximation at the named fixed-parameter row-energy
logarithmic degree.  This instantiates only a deterministic degree
certificate and does not establish a covariance lower form.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- At the named row-energy scalar logarithmic degree, the literal
row-energy event gives raw covariance high-sector proximity and the finite
range-rank budget. -/
theorem initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent_logDegree_covarianceApproximation_and_range
    {n r : ℕ} (hn : n ≠ 0) (N : ℕ) (nodeBound energyBound biasBound ε σ : ℝ)
    (z : InitializationCoordinate n r → ℝ) (hN : 0 < N)
    (hz : z ∈ initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent
      n r 7 N nodeBound energyBound biasBound ε σ)
    (tolerance : ℝ) (hσ : 0 ≤ σ) (htolerance : 0 < tolerance)
    {τ : ℝ} (hτ : 0 < τ) :
    ‖normalizedOutputFeatureCovariance (decodeInitialization z).1
        (decodeInitialization z).2 -
        rawInitializationOutputFeatureDirectTaylorHighCovariance z
          (initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureDirectTaylorLogDegree
            n r N energyBound ε σ tolerance) τ‖ ≤
      2 * (tolerance + τ) + (tolerance + τ) ^ 2 ∧
    Module.finrank ℝ
        (rawInitializationOutputFeatureDirectTaylorHighCovariance z
          (initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureDirectTaylorLogDegree
            n r N energyBound ε σ tolerance) τ).range ≤
      (r + 1) *
        (initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureDirectTaylorLogDegree
          n r N energyBound ε σ tolerance + 1) := by
  exact
    initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent_covarianceApproximation_and_range_of_explicitTailDegreeCertificate
      hn N nodeBound energyBound biasBound ε σ z hN hz
      (initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureDirectTaylorLogDegree
        n r N energyBound ε σ tolerance)
      tolerance hσ
      (initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureDirectTaylorExplicitTailDegreeCertificate_of_logDegree
        n r N energyBound ε σ tolerance hσ htolerance)
      hτ

end

end MMNNTrain
