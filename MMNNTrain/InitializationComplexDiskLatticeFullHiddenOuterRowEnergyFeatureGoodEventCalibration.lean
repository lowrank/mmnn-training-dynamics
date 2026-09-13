import MMNNTrain.InitializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent
import MMNNTrain.InitializationOuterWeightRowEnergyTailCalibration

/-!
Calibration of the feature-level outer-row-energy disk event.

This module performs exactly one substitution: the scalar all-row-energy
threshold is chosen so that its already-proved finite-union tail charge is
`δ / 2`.  The hidden, lattice, bias, and output charges deliberately remain
literal.  In particular, this is neither a final `1 - δ` statement nor a
mesh/degree compatibility theorem.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- At the calibrated all-row-energy threshold, the feature-level disk event
has the same literal hidden/lattice/bias/output ledger as before, with its
row-energy charge displayed as `δ / 2`. -/
theorem initialization_complexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent_measureReal_lower_rowEnergyCalibrated
    (n r : ℕ) (R nodeBound energyBound biasBound : ℝ) (N : ℕ)
    (hn : n ≠ 0) (hr : r ≠ 0)
    (hR : 0 < R) (hN : 0 < N) (hnodeBound : 0 < nodeBound)
    (henergyBound : 0 ≤ energyBound) (hbiasBound : 0 ≤ biasBound)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hδle : δ ≤ 4 * (n : ℝ) * (r : ℝ)) :
    1 - (initializationComplexDiskLatticeEnergyFailureBudget
      n r R N nodeBound energyBound).toReal -
        2 * (r : ℝ) * Real.exp (-biasBound ^ 2 /
          (2 * (trainableVariance n : ℝ))) -
        (n : ℝ) * (complexDiskLatticeMesh R N).card *
          (4 * Real.exp (-(ε / 2) ^ 2 /
            (2 * ((initializationComplexDiskLatticeFullHiddenEnvelope
              n R N nodeBound energyBound biasBound) ^ 2 / 3)))) -
        δ / 2 ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent
          n r R N nodeBound energyBound biasBound ε
            (initializationAllOuterWeightRowEnergyThreshold n r δ)) := by
  have hσ : 0 ≤ initializationAllOuterWeightRowEnergyThreshold n r δ :=
    initializationAllOuterWeight_rowEnergyThreshold_nonneg n r hn hr hδ hδle
  have hledger :=
    initialization_complexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent_measureReal_lower
      n r R nodeBound energyBound biasBound N hn hr hR hN hnodeBound henergyBound
      hbiasBound hε hσ
  rw [initializationAllOuterWeight_rowEnergyTail_charge_eq_half_failureBudget
    n r hn hr hδ] at hledger
  exact hledger

end

end MMNNTrain
