import MMNNTrain.InitializationEnvironmentDependentActualCommonSectionVolumeAtlasSmallBall
import MMNNTrain.InitializationCompactifiedActualScoreSharedEnergyBand

/-!
# Restricted literal-score estimate at one endpoint node

The factorial-good event stays inside the node event.  Consequently the
five-dimensional Gaussian volume charge has no full-entry complement attached
to it before an endpoint-grid union is taken.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal Real

noncomputable section

/-- On the common factorial-good event and the node's frozen-energy band,
the literal compactified score pays only the fifth-power atlas charge. -/
theorem measure_initialHiddenKickCompactifiedChordScore_restrictedNode_le
    {n r : ℕ} (B A W H : ℝ) (M : ℕ) (target : RealTrigPolynomial) (x y : ℝ)
    {delta energyFloor energyCeiling sigma t : ℝ}
    (hn : n ≠ 0) (hr : r ≠ 0) (hdelta : 0 < delta)
    (hsmall : delta ≤ 20 * (r : ℝ))
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hrank : 2 * (M + 3) < r) (henergyFloor : 0 ≤ energyFloor)
    (hT : 0 < 5 * (outerWeightVariance r : ℝ) * energyCeiling)
    (hsigmaSq : sigma ^ 2 ≤
      ((outerWeightVariance r : ℝ) * energyFloor) ^ 5 * (1 / 32 : ℝ) /
        (5 * (outerWeightVariance r : ℝ) * energyCeiling) ^ 4)
    (ht : 0 ≤ t)
    (hthreshold : 0 ≤ t +
      initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
        n r M A (factorialCauchyAllOrderCalibrationAmplitude r delta) W H
          (B + target.coefficientSum) 1)
    (hsigma : 0 < sigma) :
    let L := factorialCauchyAllOrderCalibrationAmplitude r delta
    let good := initializationFullEntryScaledFactorialCauchyHiddenGoodEvent n r B A W H L
    let G := initializationEnvironmentDependentFrozenCommonSectionEnergyBandEvent
      n r M target.eval
      (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
      energyFloor energyCeiling
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      ({z | ∑ i, (initialHiddenKickCompactifiedChordScore
        (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y i) ^ 2 ≤
          t ^ 2} ∩
        (fun z ↦
          (outerWeightMatrixEnvironmentTuple n r z,
            (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
              n r M z).fst)) ⁻¹' G ∩ good) ≤
      (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
        ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) *
          (t + initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
            n r M A L W H (B + target.coefficientSum) 1)))) ^ 5 := by
  let L := factorialCauchyAllOrderCalibrationAmplitude r delta
  let good := initializationFullEntryScaledFactorialCauchyHiddenGoodEvent n r B A W H L
  let v := outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y
  let G := initializationEnvironmentDependentFrozenCommonSectionEnergyBandEvent
    n r M target.eval v energyFloor energyCeiling
  let epsilon := initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
    n r M A L W H (B + target.coefficientSum) 1
  have hL : 1 ≤ L := one_le_factorialCauchyAllOrderCalibrationAmplitude hr hdelta hsmall
  have hsection : ∀ z ∈ good, ∀ j : Fin 5, ∀ u ∈ Icc (-1 : ℝ) 1,
      |v (outerWeightMatrixEnvironmentTuple n r z) j u| ≤ 1 := by
    intro z hz j u _
    have hfrequency : ∀ k, |(decodeInitialization z).1.innerFrequency k| ≤ 1 := by
      apply decodeInitialization_innerFrequency_abs_le_one_of_mem_allInnerFrequencyUnitEvent z
      apply basicEntryUniformSupportEvent_mem_allInnerFrequencyUnitEvent B A W z
      exact fullEntryEvent_mem_basicEntryUniformSupportEvent B A W H z hz.1
    simp only [v, outerWeightMatrixEnvironmentCompactifiedChordSectionFamily]
    rw [outerWeightMatrixEnvironmentCompactifiedChordSection_apply x y z]
    exact abs_innerKernelCompactifiedChord_le_one (decodeInitialization z).1
      (Nat.pos_of_ne_zero hn) hfrequency x y u
  have hG : MeasurableSet G := by
    dsimp only [G, v]
    exact measurableSet_initializationEnvironmentDependentFrozenCommonSectionEnergyBandEvent
      n r M (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
      target.continuous_eval
      (fun j ↦ measurable_outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y j)
      energyFloor energyCeiling
  have hperturb : ∀ z ∈ good,
      ∀ k : Fin (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartCount r), ∀ i,
        |initializationEnvironmentDependentActualHiddenKickScoreFamily n r 5 target.eval v
          (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k) z i -
          initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors
            n r M 5 target.eval v
              (outerWeightNormalCoordinateTuple r
                (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k)) z i| ≤
          epsilon := by
    intro z hz k i
    have hz' : z ∈ initializationFullEntryScaledFactorialCauchyHiddenGoodEvent
        n r B A W H L := by simpa only [good] using hz
    simpa only [epsilon, initializationEnvironmentDependentActualHiddenKickScoreFamily,
      initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamily,
      initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors,
      initializationCoordinateCovectorFamily_eq_outerWeightNormalCoordinateTuple] using
      (
  abs_initializationEnvironmentDependentActualHiddenKickScoreFamily_sub_scaledFactorialCandidate_le
        B A W H (B + target.coefficientSum) 1 hL hcenter hW
        (add_nonneg hB target.coefficientSum_nonneg) hz' M target.eval v
        (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k)
        target.continuous_eval
        (fun e j ↦ continuous_outerWeightMatrixEnvironmentCompactifiedChordSectionFamily
          n r 5 x y e j)
        (fun u hu ↦
          fullEntryEvent_abs_initialResidualOffset_le_target_envelope B A W H z hz'.1
            target.eval (fun s ↦ by
              simpa only [Real.norm_eq_abs, RealTrigPolynomial.coefficientSum] using
                target.norm_eval_le_coefficient_sum s) u)
        (hsection z hz') i).trans
        (fullEntryEvent_initializationScoreComparisonErrorOfTail_le_scaledFactorialCauchyEnvelope
          B A W H (B + target.coefficientSum) 1 hA hW hH
          (add_nonneg hB target.coefficientSum_nonneg) (by norm_num) hL z hz'.1 M)
  have hbox : (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
      (initializationEnvironmentDependentActualCommonSectionVolumeAtlasSmallBoxEvent
        n r M target.eval v G t ∩ good) ≤
      (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
        ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) * (t + epsilon)))) ^ 5 := by
    exact measure_envActual_commonSectionVolumeAtlasBox_inter_good_le_of_perturbation
      v target.continuous_eval
      (fun e j ↦ continuous_outerWeightMatrixEnvironmentCompactifiedChordSectionFamily
        n r 5 x y e j)
      (fun j ↦ measurable_outerWeightMatrixEnvironmentCompactifiedChordSectionFamily
        n r 5 x y j)
      (by intro e i j; rfl) hrank G hG good
      hperturb henergyFloor
      (fun ep hep ↦ commonSectionEnergyFloor_of_mem_energyBand
        n r M target.eval v energyFloor energyCeiling ep hep)
      (fun ep hep ↦ commonSectionEnergyCeiling_of_mem_energyBand
        n r M target.eval v energyFloor energyCeiling ep hep)
      hT hsigmaSq (by simpa only [epsilon] using hthreshold) hsigma
  dsimp only
  exact measure_initialHiddenKickCompactifiedChordScore_sum_sq_inter_energyEvent_inter_good_le
    target.eval x y G good ht hbox

#print axioms measure_initialHiddenKickCompactifiedChordScore_restrictedNode_le

/-- The same node charge holds directly on the endpoint-uniform shared event;
no global failure probability appears inside the node estimate. -/
theorem measure_initialHiddenKickCompactifiedChordScore_inter_sharedEnergyBand_le
    {n r : ℕ} (B A W H : ℝ) (M : ℕ) (target : RealTrigPolynomial)
    (p : CompactifiedChordEndpoint)
    {delta energyFloor amplitudeCap residualCap sigma t : ℝ}
    (hn : n ≠ 0) (hr : r ≠ 0) (hdelta : 0 < delta)
    (hsmall : delta ≤ 20 * (r : ℝ))
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hrank : 2 * (M + 3) < r) (henergyFloor : 0 ≤ energyFloor)
    (hamplitudeCap : 0 ≤ amplitudeCap)
    (hT : 0 < 5 * (outerWeightVariance r : ℝ) *
      (amplitudeCap ^ 2 * residualCap ^ 2))
    (hsigmaSq : sigma ^ 2 ≤
      ((outerWeightVariance r : ℝ) * energyFloor) ^ 5 * (1 / 32 : ℝ) /
        (5 * (outerWeightVariance r : ℝ) *
          (amplitudeCap ^ 2 * residualCap ^ 2)) ^ 4)
    (ht : 0 ≤ t)
    (hthreshold : 0 ≤ t +
      initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
        n r M A (factorialCauchyAllOrderCalibrationAmplitude r delta) W H
          (B + target.coefficientSum) 1)
    (hsigma : 0 < sigma) :
    let L := factorialCauchyAllOrderCalibrationAmplitude r delta
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      ({z | ∑ i, (initialHiddenKickCompactifiedChordScore
        (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
          p.1.1 p.1.2 i) ^ 2 ≤ t ^ 2} ∩
        initializationCompactifiedActualScoreSharedEnergyBandEvent n r M target
          energyFloor amplitudeCap residualCap B A W H L) ≤
      (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
        ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) *
          (t + initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
            n r M A L W H (B + target.coefficientSum) 1)))) ^ 5 := by
  let L := factorialCauchyAllOrderCalibrationAmplitude r delta
  let G := initializationEnvironmentDependentFrozenCommonSectionEnergyBandEvent
    n r M target.eval
    (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 p.1.1 p.1.2)
    energyFloor (amplitudeCap ^ 2 * residualCap ^ 2)
  let good := initializationFullEntryScaledFactorialCauchyHiddenGoodEvent n r B A W H L
  have hsubset := initializationCompactifiedActualScoreSharedEnergyBandEvent_subset_node_band
    (n := n) (r := r) (M := M) hn target energyFloor amplitudeCap residualCap B A W H L
      hamplitudeCap p
  have hnode := measure_initialHiddenKickCompactifiedChordScore_restrictedNode_le
    B A W H M target p.1.1 p.1.2 hn hr hdelta hsmall hcenter
    hB hA hW hH hrank henergyFloor hT hsigmaSq ht hthreshold hsigma
  dsimp only at hnode ⊢
  rw [Set.inter_assoc] at hnode
  exact (measure_mono (Set.inter_subset_inter_right _ hsubset)).trans hnode

#print axioms measure_initialHiddenKickCompactifiedChordScore_inter_sharedEnergyBand_le

end

end MMNNTrain
