import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryHiddenGeometricTail
import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationFactorialCauchyAllOrderRealTail
import MMNNTrain.Scaffold.Probability.Conditioning.MeasureRealIntersectionTailLowerBound

/-!
The full-entry event joined with the complement of the factorial all-order
hidden derivative tail.  This is the complete hidden analytic good event;
its lower bound accepts the already-proved full-entry probability estimate as
an explicit input.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- Full entry together with avoidance of the all-positive factorial Cauchy
hidden derivative tail. -/
def initializationFullEntryFactorialCauchyHiddenGoodEvent
    (n r : ℕ) (B A W H : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  fullEntryEvent n r B A W H ∩
    (initializationUniformFixedBlockHiddenTaylorDerivativeAllPositiveOrderThresholdFamilyAbsTailEvent
      n r factorialCauchyThreshold)ᶜ

/-- Any available full-entry lower bound combines with the explicit factorial
tail series to lower-bound the complete hidden analytic good event. -/
theorem initialization_fullEntryFactorialCauchyHiddenGoodEvent_measure_lower
    (n r : ℕ) (B A W H entryLower : ℝ) (hn : n ≠ 0)
    (hentry : entryLower ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (fullEntryEvent n r B A W H)) :
    entryLower -
      (∑' p : Fin r × {m : ℕ // 0 < m},
        factorialCauchyThresholdTail p.2).toReal ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) :=
    initializationProbabilitySpace n r
  have hμprob : IsProbabilityMeasure μ := by
    dsimp [μ]
    infer_instance
  letI : IsProbabilityMeasure μ := hμprob
  exact measureReal_inter_compl_lower_of_measure_le μ
    (fullEntryEvent n r B A W H)
    (initializationUniformFixedBlockHiddenTaylorDerivativeAllPositiveOrderThresholdFamilyAbsTailEvent
      n r factorialCauchyThreshold)
    hentry
    (initialization_uniformFixedBlockHiddenTaylorDerivativeAllPositiveOrder_factorialCauchyThreshold_real_measure_le
      n r hn)

/-- Membership in the complete hidden analytic good event gives the actual
geometric Taylor remainder for every hidden coordinate. -/
theorem initializationFullEntryFactorialCauchyHiddenGoodEvent_abs_sub_taylorWithinEval_le
    {n r : ℕ} (B A W H : ℝ) {z : InitializationCoordinate n r → ℝ}
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hz : z ∈ initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H)
    (i : Fin r) (M : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hqt : (1 / 2 : ℝ) * |t| < 1) :
    |sourceTaylorRescaled (hiddenCoordinate (decodeInitialization z).1
      (decodeInitialization z).2 i) t -
        taylorWithinEval
          (sourceTaylorRescaled (hiddenCoordinate (decodeInitialization z).1
            (decodeInitialization z).2 i)) M (Icc 0 1) 0 t| ≤
      (((n : ℝ) + 1) * H) * ((1 / 2 : ℝ) * |t|) ^ (M + 1) *
        (1 - (1 / 2 : ℝ) * |t|)⁻¹ := by
  exact fullEntryEvent_factorialCauchyHidden_abs_sub_taylorWithinEval_le
    B A W H hcenter hz.1 hz.2 i M ht hqt

end

end MMNNTrain
