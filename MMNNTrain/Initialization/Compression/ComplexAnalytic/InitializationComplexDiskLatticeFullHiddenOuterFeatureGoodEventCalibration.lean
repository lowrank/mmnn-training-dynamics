import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexDiskLatticeFullHiddenGoodEventCalibration
import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent

/-!
Radius-seven probability calibration for the full-hidden outer-feature event.

The existing full-hidden calibration spends `δ` only on the centred disk and
hidden-bias failures.  The finite output-row tail and the outer-matrix entry
tail retain their literal union-bound costs below.  Thus this module does not
choose, or conceal assumptions on, the extra thresholds `ε` and `W`.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- At the radius-seven source circle, the calibrated full-hidden event can
be intersected with the finite output-row and outer-matrix tail complements.
The latter two failure costs are kept explicit. -/
theorem initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent_radiusSeven_measureReal_lower_calibrated
    (n r N : ℕ) (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N)
    {δ ε W : ℝ} (hδ : 0 < δ)
    (hnodeBudget : δ / 2 < 8 * (complexDiskLatticeNodeTailCount r N : ℝ))
    (henergyBudget : δ / 2 ≤ 4 * (r : ℝ) * (n : ℝ))
    (hbiasBudget : δ ≤ 4 * (r : ℝ))
    (hε : 0 ≤ ε) (hW : 0 ≤ W) :
    1 - δ -
        (n : ℝ) * (complexDiskLatticeMesh 7 N).card *
          (4 * Real.exp (-(ε / 2) ^ 2 /
            (2 * ((initializationComplexDiskLatticeFullHiddenEnvelope n 7 N
              (complexDiskLatticeNodeThreshold r 7 N (δ / 2))
              (complexDiskLatticeEnergyThreshold n r (δ / 2))
              (initializationComplexDiskLatticeFullHiddenBiasThreshold n r δ)) ^ 2 / 3)))) -
        (∑ _k : Fin n, ∑ _i : Fin r,
          2 * Real.exp (-W ^ 2 / (2 * (outerWeightVariance r : ℝ)))) ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent n r 7 N
          (complexDiskLatticeNodeThreshold r 7 N (δ / 2))
          (complexDiskLatticeEnergyThreshold n r (δ / 2))
          (initializationComplexDiskLatticeFullHiddenBiasThreshold n r δ) ε W) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let nodeBound := complexDiskLatticeNodeThreshold r 7 N (δ / 2)
  let energyBound := complexDiskLatticeEnergyThreshold n r (δ / 2)
  let biasBound := initializationComplexDiskLatticeFullHiddenBiasThreshold n r δ
  let good := initializationComplexDiskLatticeFullHiddenGoodEvent
    n r 7 N nodeBound energyBound biasBound
  let outputTail := initializationComplexDiskLatticeFullHiddenAllOutputNormTailEvent
    n r 7 N nodeBound energyBound biasBound ε
  let outerTail := outerWeightMatrixAbsTailEvent n r W
  let outputCap : ℝ := 4 * Real.exp (-(ε / 2) ^ 2 /
    (2 * ((initializationComplexDiskLatticeFullHiddenEnvelope n 7 N
      nodeBound energyBound biasBound) ^ 2 / 3)))
  have hhalf : 0 < δ / 2 := by positivity
  have hnodeBound : 0 < nodeBound := by
    dsimp only [nodeBound]
    exact complexDiskLatticeNodeThreshold_pos r 7 N hr hhalf hnodeBudget
  have hbiasBound : 0 ≤ biasBound := by
    dsimp only [biasBound, initializationComplexDiskLatticeFullHiddenBiasThreshold]
    exact Real.sqrt_nonneg _
  have hμprob : IsProbabilityMeasure μ := by
    dsimp only [μ]
    infer_instance
  letI : IsProbabilityMeasure μ := hμprob
  have hgood : 1 - δ ≤ μ.real good := by
    simpa only [μ, good, nodeBound, energyBound, biasBound] using
      initializationComplexDiskLatticeFullHiddenGoodEvent_measureReal_lower_calibrated
        n r 7 N hn hr hN hδ hnodeBudget henergyBudget hbiasBudget
  have houtputENN : μ outputTail ≤
      (n : ENNReal) * ((complexDiskLatticeMesh 7 N).card : ENNReal) *
        ENNReal.ofReal outputCap := by
    simpa only [μ, outputTail, outputCap] using
      initialization_complexDiskLatticeFullHiddenAllOutputNormTail_measure_le
        n r 7 nodeBound energyBound biasBound N hr (by norm_num) hN hnodeBound
        hbiasBound hε
  have houtputCap : 0 ≤ outputCap := by
    dsimp only [outputCap]
    positivity
  have houtput : μ.real outputTail ≤
      (n : ℝ) * (complexDiskLatticeMesh 7 N).card * outputCap := by
    change (μ outputTail).toReal ≤
      (n : ℝ) * (complexDiskLatticeMesh 7 N).card * outputCap
    calc
      (μ outputTail).toReal ≤ ((n : ENNReal) *
          ((complexDiskLatticeMesh 7 N).card : ENNReal) *
          ENNReal.ofReal outputCap).toReal :=
        ENNReal.toReal_mono
          (ENNReal.mul_ne_top
            (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top)
            ENNReal.ofReal_ne_top) houtputENN
      _ = (n : ℝ) * (complexDiskLatticeMesh 7 N).card * outputCap := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal houtputCap]
        simp
  have hinter : 1 - δ -
      (n : ℝ) * (complexDiskLatticeMesh 7 N).card * outputCap ≤
      μ.real (good ∩ outputTailᶜ) :=
    measureReal_inter_compl_lower_of_measure_le μ good outputTail hgood houtput
  have houter : μ.real outerTail ≤
      ∑ _k : Fin n, ∑ _i : Fin r,
        2 * Real.exp (-W ^ 2 / (2 * (outerWeightVariance r : ℝ))) := by
    simpa only [μ, outerTail] using
      initialization_outerWeight_matrix_absTail_measure_le n r hW
  have hfinal : 1 - δ -
      (n : ℝ) * (complexDiskLatticeMesh 7 N).card * outputCap -
      (∑ _k : Fin n, ∑ _i : Fin r,
        2 * Real.exp (-W ^ 2 / (2 * (outerWeightVariance r : ℝ)))) ≤
      μ.real ((good ∩ outputTailᶜ) ∩ outerTailᶜ) :=
    measureReal_inter_compl_lower_of_measure_le μ (good ∩ outputTailᶜ) outerTail
      hinter houter
  rw [initialization_complexDiskLatticeFullHiddenOuterFeatureGoodEvent_measure_eq_outerModulusGoodEvent]
  simpa only [μ, good, outputTail, outerTail, outputCap,
    initializationComplexDiskLatticeFullHiddenOuterModulusGoodEvent, sub_sub] using hfinal

end

end MMNNTrain
