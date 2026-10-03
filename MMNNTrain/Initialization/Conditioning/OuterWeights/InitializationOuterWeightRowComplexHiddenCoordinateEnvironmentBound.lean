import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexDiskLatticeFullHiddenGoodEvent
import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexDiskLatticeFullHiddenOuterEnvelope
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightRowComplexHiddenCoordinateCoefficient

/-!
The complementary-environment event on which every hidden-coordinate
coefficient of one removed outer-weight row is uniformly bounded on a
specified complex disk.  This is only the deterministic and measurable
bridge from the full-hidden initialization event; it neither estimates the
environment event nor integrates a conditional outer-row tail.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The event on a removed outer-weight-row environment on which every
complex hidden-coordinate coefficient at the fixed point `ζ` has norm at
most `H`. -/
def outerWeightRowComplexHiddenCoordinateEnvironmentBoundEvent
    (n r : ℕ) (k : Fin n) (ζ : ℂ) (H : ℝ) :
    Set ((Finset.univ \ initializationOuterWeightRowCoordinates n r k :
      Finset (InitializationCoordinate n r)) → ℝ) :=
  {e | ∀ i, ‖outerWeightRowComplexHiddenCoordinateCoefficient n r k ζ e i‖ ≤ H}

/-- The complementary-environment hidden-coordinate bound event is
measurable. -/
theorem measurableSet_outerWeightRowComplexHiddenCoordinateEnvironmentBoundEvent
    (n r : ℕ) (k : Fin n) (ζ : ℂ) (H : ℝ) :
    MeasurableSet
      (outerWeightRowComplexHiddenCoordinateEnvironmentBoundEvent n r k ζ H) := by
  change MeasurableSet {e | ∀ i,
    ‖outerWeightRowComplexHiddenCoordinateCoefficient n r k ζ e i‖ ≤ H}
  rw [show {e | ∀ i,
      ‖outerWeightRowComplexHiddenCoordinateCoefficient n r k ζ e i‖ ≤ H} =
      ⋂ i : Fin r, {e |
        ‖outerWeightRowComplexHiddenCoordinateCoefficient n r k ζ e i‖ ≤ H} by
      ext e
      simp]
  apply MeasurableSet.iInter
  intro i
  exact measurableSet_le
    (continuous_norm.measurable.comp
      ((measurable_pi_apply i).comp
        (measurable_outerWeightRowComplexHiddenCoordinateCoefficient n r k ζ)))
    measurable_const

/-- An actual sample in the full-hidden disk-lattice good event induces an
environment in which all the coefficients of every removed outer-weight row
are bounded on the radius-`R` complex disk by the explicit full-hidden
envelope. -/
theorem mem_outerWeightRowComplexHiddenCoordinateEnvironmentBoundEvent_of_mem_initializationComplexDiskLatticeFullHiddenGoodEvent
    {n r : ℕ} (R nodeBound energyBound biasBound : ℝ) (N : ℕ)
    {z : InitializationCoordinate n r → ℝ}
    (hR : 0 < R) (hN : 0 < N)
    (hz : z ∈ initializationComplexDiskLatticeFullHiddenGoodEvent
      n r R N nodeBound energyBound biasBound)
    (k : Fin n) {ζ : ℂ} (hζ : ‖ζ‖ ≤ R) :
    outerWeightRowEnvironmentTuple n r k z ∈
      outerWeightRowComplexHiddenCoordinateEnvironmentBoundEvent n r k ζ
        (initializationComplexDiskLatticeFullHiddenEnvelope
          n R N nodeBound energyBound biasBound) := by
  intro i
  rw [outerWeightRowComplexHiddenCoordinateCoefficient_apply_environment]
  simpa only [initializationComplexDiskLatticeFullHiddenEnvelope] using
    initializationComplexDiskLatticeFullHiddenGoodEvent_complexHiddenCoordinate_bound
      R nodeBound energyBound biasBound N hR hN hz i hζ

end

end MMNNTrain
