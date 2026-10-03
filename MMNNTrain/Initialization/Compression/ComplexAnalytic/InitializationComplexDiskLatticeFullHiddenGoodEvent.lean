import MMNNTrain.Initialization.EntryEvent.InitializationAllHiddenBiasTail
import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexDiskLatticeEnergyGoodEvent
import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexHiddenBiasDecomposition
import MMNNTrain.Scaffold.Probability.Conditioning.MeasureRealIntersectionTailLowerBound

/-!
The complex disk-lattice initialization event with hidden biases restored.

This event controls the full hidden coordinate on one specified complex disk.
It does not supply an outer-feature event, a Cauchy/Taylor rate, or a training
trajectory assertion.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- The actual full hidden-coordinate good event: the centred disk-lattice
event plus avoidance of every hidden-bias tail. -/
def initializationComplexDiskLatticeFullHiddenGoodEvent
    (n r : ℕ) (R : ℝ) (N : ℕ)
    (nodeBound energyBound biasBound : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  initializationComplexDiskLatticeEnergyGoodEvent
    n r R N nodeBound energyBound ∩
    (allHiddenBiasAbsTailEvent n r biasBound)ᶜ

/-- The full hidden disk event loses the exact all-hidden-bias union budget
in addition to the centred complex lattice/row-energy ledger. -/
theorem initialization_complexDiskLattice_fullHiddenGoodEvent_measureReal_lower
    (n r : ℕ) (R : ℝ) (N : ℕ) (hn : n ≠ 0)
    {nodeBound energyBound biasBound : ℝ} (hnodeBound : 0 < nodeBound)
    (henergyBound : 0 ≤ energyBound) (hbiasBound : 0 ≤ biasBound) :
    1 - (initializationComplexDiskLatticeEnergyFailureBudget
      n r R N nodeBound energyBound).toReal -
        2 * (r : ℝ) * Real.exp (-biasBound ^ 2 /
          (2 * (trainableVariance n : ℝ))) ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationComplexDiskLatticeFullHiddenGoodEvent
          n r R N nodeBound energyBound biasBound) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have hμprob : IsProbabilityMeasure μ := by
    dsimp [μ]
    infer_instance
  letI : IsProbabilityMeasure μ := hμprob
  have hcentered : 1 - (initializationComplexDiskLatticeEnergyFailureBudget
      n r R N nodeBound energyBound).toReal ≤
      μ.real (initializationComplexDiskLatticeEnergyGoodEvent
        n r R N nodeBound energyBound) := by
    simpa only [μ] using
      initialization_complexDiskLattice_energyMeshGoodEvent_measureReal_lower
        n r R N hn hnodeBound henergyBound
  have hbias : μ.real (allHiddenBiasAbsTailEvent n r biasBound) ≤
      2 * (r : ℝ) * Real.exp (-biasBound ^ 2 /
        (2 * (trainableVariance n : ℝ))) := by
    simpa only [μ] using
      initialization_allHiddenBias_absTail_measureReal_le_two_mul_r_mul_exp
        n r hbiasBound
  change 1 - (initializationComplexDiskLatticeEnergyFailureBudget
      n r R N nodeBound energyBound).toReal -
        2 * (r : ℝ) * Real.exp (-biasBound ^ 2 /
          (2 * (trainableVariance n : ℝ))) ≤
      μ.real (initializationComplexDiskLatticeEnergyGoodEvent
        n r R N nodeBound energyBound ∩
        (allHiddenBiasAbsTailEvent n r biasBound)ᶜ)
  exact measureReal_inter_compl_lower_of_measure_le μ
    (initializationComplexDiskLatticeEnergyGoodEvent
      n r R N nodeBound energyBound)
    (allHiddenBiasAbsTailEvent n r biasBound) hcentered hbias

/-- On the full hidden disk event, reinserting the controlled hidden bias
gives a uniform envelope for the actual complex hidden coordinate. -/
theorem initializationComplexDiskLatticeFullHiddenGoodEvent_complexHiddenCoordinate_bound
    {n r : ℕ} (R nodeBound energyBound biasBound : ℝ) (N : ℕ)
    {z : InitializationCoordinate n r → ℝ}
    (hR : 0 < R) (hN : 0 < N)
    (hz : z ∈ initializationComplexDiskLatticeFullHiddenGoodEvent
      n r R N nodeBound energyBound biasBound)
    (i : Fin r) {ζ : ℂ} (hζ : ‖ζ‖ ≤ R) :
    ‖complexHiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i ζ‖ ≤
      nodeBound +
        (√energyBound * √(n : ℝ) * Real.exp R) * (2 * R / N) + biasBound := by
  have hcentered :
      ‖initializationCenteredComplexHiddenCoordinate (decodeInitialization z).1 i ζ z‖ ≤
        nodeBound +
          (√energyBound * √(n : ℝ) * Real.exp R) * (2 * R / N) :=
    initializationComplexDiskLatticeEnergyGoodEvent_centeredComplexHiddenCoordinate_bound
      R nodeBound energyBound N hR hN hz.1 i hζ
  have hbias : |(decodeInitialization z).2.hiddenBias i| ≤ biasBound := by
    have hnot : ¬ biasBound ≤ |(decodeInitialization z).2.hiddenBias i| := by
      intro hle
      apply hz.2
      apply mem_allHiddenBiasAbsTailEvent_iff n r biasBound z |>.mpr
      refine ⟨i, ?_⟩
      simpa only [decodeInitialization_hiddenBias] using hle
    exact (lt_of_not_ge hnot).le
  calc
    ‖complexHiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i ζ‖ ≤
        ‖initializationCenteredComplexHiddenCoordinate (decodeInitialization z).1 i ζ z‖ +
          |(decodeInitialization z).2.hiddenBias i| :=
      norm_complexHiddenCoordinate_decoded_le_initializationCentered_add_abs_hiddenBias
        (decodeInitialization z).1 i ζ z
    _ ≤ (nodeBound +
          (√energyBound * √(n : ℝ) * Real.exp R) * (2 * R / N)) + biasBound :=
      add_le_add hcentered hbias
    _ = nodeBound +
        (√energyBound * √(n : ℝ) * Real.exp R) * (2 * R / N) + biasBound := by ring

end

end MMNNTrain
