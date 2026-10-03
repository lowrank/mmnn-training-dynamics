import MMNNTrain.Initialization.Fields.Score.InitializationInitialHiddenDiskStrictLocalizedCovariance
import MMNNTrain.Initialization.Fields.Score.InitializationInitialHiddenDiskZeroCutoffComplementTail
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryGaussianBudgetCalibration
import MMNNTrain.Initialization.EntryKick.Fields.InitializationPostKickAnalyticCurveNetGoodEvent

/-!
# Sharp source and disk charges for the strict localized covariance event

At zero singular cutoff, the source-field high and complement tails have
power-small radii. The full-hidden disk shell has its calibrated one-budget
tail. This ledger leaves only the analytic-net and exact-score charges to be
supplied by their separate manuscript schedule estimates.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The calibrated real full-entry estimate is the literal `ENNReal` charge
needed by the joint disk/source event ledger. -/
theorem measure_fullEntryEvent_compl_le_gaussianBudget
    (n r : ℕ) (B A W H : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
        (fullEntryEvent n r B A W H)ᶜ ≤
      ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H) := by
  exact measure_compl_le_of_measureReal_lower
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
    (fullEntryEvent n r B A W H)
    (measurableSet_fullEntryEvent n r B A W H)
    (fullEntryGaussianFailureBudget n r B A W H)
    (initialization_fullEntry_measure_lower_bound_calibrated
      n r hB hA hW hH)

/-- The deterministic analytic curve-net bad event has the same literal
extended-nonnegative charge as its existing real Hoeffding budget. -/
theorem measure_initializationPostKickFiniteCurveNetEndpointGridBadEvent_le_budget
    {n r d L N : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N)
    (R step epsilon : ℝ) (hepsilon : 0 ≤ epsilon) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
      (initializationPostKickFiniteCurveNetEndpointGridBadEvent
        (n := n) (N := N)
        (postKickAnalyticTaylorCoefficientGrid r d L R step) epsilon) ≤
      ENNReal.ofReal (postKickAnalyticCurveNetFailureBudget n r d L N epsilon) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let net := postKickAnalyticTaylorCoefficientGrid r d L R step
  let bad := initializationPostKickFiniteCurveNetEndpointGridBadEvent
    (n := n) (N := N) net epsilon
  have hreal : μ.real bad ≤
      postKickAnalyticCurveNetFailureBudget n r d L N epsilon := by
    have h := measureReal_initializationPostKickFiniteCurveNetEndpointGridBadEvent_le_explicit
      hn hr hN net hepsilon
    simpa only [μ, bad, net, postKickAnalyticCurveNetFailureBudget,
      card_analyticCoefficientGridIndex, Nat.cast_pow, Nat.cast_add,
      Nat.cast_one] using h
  change μ bad ≤ ENNReal.ofReal (postKickAnalyticCurveNetFailureBudget n r d L N epsilon)
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ bad)]
  exact ENNReal.ofReal_le_ofReal hreal

/-- A unit-sized disk failure budget automatically meets all three finite
calibration side conditions at positive width and rank. -/
theorem fullHiddenDisk_calibrationBudgets_of_le_one
    (n r : ℕ) (hn : n ≠ 0) (hr : r ≠ 0)
    {δ : ℝ} (_hδ : 0 < δ) (hδone : δ ≤ 1) :
    δ / 2 < 8 * (complexDiskLatticeNodeTailCount r n : ℝ) ∧
      δ / 2 ≤ 4 * (r : ℝ) * (n : ℝ) ∧
        δ ≤ 4 * (r : ℝ) := by
  have hcountNat : 1 ≤ complexDiskLatticeNodeTailCount r n := by
    apply Nat.one_le_iff_ne_zero.mpr
    unfold complexDiskLatticeNodeTailCount
    positivity
  have hcount : (1 : ℝ) ≤ (complexDiskLatticeNodeTailCount r n : ℝ) := by
    exact_mod_cast hcountNat
  have hprodNat : 1 ≤ r * n := by
    apply Nat.one_le_iff_ne_zero.mpr
    positivity
  have hprod : (1 : ℝ) ≤ (r : ℝ) * (n : ℝ) := by
    exact_mod_cast hprodNat
  have hrReal : (1 : ℝ) ≤ (r : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr
  constructor
  · linarith
  constructor
  · nlinarith
  · linarith

/-- The disk-localized strict covariance event with the zero-cutoff source
radii pays only its full-entry, net, score, sharp source, and disk charges. -/
theorem measure_initializationFullHiddenDiskStrictLocalizedGoodEvent_compl_le_sharp
    {n r d L N : ℕ} (hn : 1 ≤ n) (hn0 : n ≠ 0) (hr0 : r ≠ 0)
    (target : RealTrigPolynomial)
    (B A Aproj W H step epsilon expansion u : ℝ)
    (hW : 0 ≤ W) (hWwidth : W ≤ (n : ℝ))
    (hrank : (r : ℝ) ≤ 2 * (n : ℝ))
    {δsource meshD δdisk : ℝ}
    (hδsource : 0 < δsource) (hδsourceOne : δsource ≤ 1)
    (hmeshD : 0 < meshD) (hδdisk : 0 < δdisk)
    (hnodeBudget : δdisk / 2 < 8 * (complexDiskLatticeNodeTailCount r n : ℝ))
    (henergyBudget : δdisk / 2 ≤ 4 * (r : ℝ) * (n : ℝ))
    (hbiasBudget : δdisk ≤ 4 * (r : ℝ))
    {entryFailure netFailure scoreFailure : ENNReal}
    (hentry : (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
        (fullEntryEvent n r B A W H)ᶜ ≤ entryFailure)
    (hnet : (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
        (initializationPostKickFiniteCurveNetEndpointGridBadEvent
          (n := n) (N := N)
          (postKickAnalyticTaylorCoefficientGrid r d L
            (initializationPostFirstKickAnalyticTaylorCoefficientRadius
              n r B Aproj W H target expansion) step) epsilon) ≤ netFailure)
    (hscore : (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
        (fullEntryEvent n r B A W H ∩
          compactifiedExactScoreEndpointSmallEvent (n := n) (r := r) target u) ≤
      scoreFailure) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
      (initializationFullHiddenDiskStrictLocalizedGoodEvent
        (d := d) (L := L) (N := N)
          (M := generalDeltaStrictTailDegree n r δsource meshD (1 / (n : ℝ) ^ 20))
          (Ndisk := n)
          target B A Aproj W H step epsilon expansion 0
            ((n : ℝ) ^ 3 + 1 / (n : ℝ) ^ 10) (1 / (n : ℝ) ^ 10) u
            2
            (complexDiskLatticeNodeThreshold r 2 n (δdisk / 2))
            (complexDiskLatticeEnergyThreshold n r (δdisk / 2))
            (initializationComplexDiskLatticeFullHiddenBiasThreshold n r δdisk))ᶜ ≤
      entryFailure + netFailure + scoreFailure +
        ((entryFailure + ENNReal.ofReal (1 / (n : ℝ) ^ 2)) +
          (ENNReal.ofReal (2 * δsource) +
            ENNReal.ofReal ((1 / 3 : ℝ) / (n : ℝ) ^ 20))) +
        (ENNReal.ofReal (2 * δsource) +
          ENNReal.ofReal ((1 / 3 : ℝ) / (n : ℝ) ^ 20)) +
        ENNReal.ofReal δdisk := by
  let M := generalDeltaStrictTailDegree n r δsource meshD (1 / (n : ℝ) ^ 20)
  have hhigh := measure_initializationActualStrictHighSourceTailEvent_zeroCutoff_cubic_le
    n r hn hn0 hr0 B A W H hW hWwidth hrank
      hδsource hδsourceOne hmeshD hentry
  have hcomplement :=
    measure_initializationActualStrictComplementSourceTailEvent_zeroCutoff_sharp
      n r hn0 hr0 hδsource hδsourceOne hmeshD
  have hdisk := measure_initializationComplexDiskLatticeFullHiddenGoodEvent_compl_le_calibrated
    n r 2 n hn0 hr0 (Nat.pos_of_ne_zero hn0) hδdisk
      hnodeBudget henergyBudget hbiasBudget
  exact measure_initializationFullHiddenDiskStrictLocalizedGoodEvent_compl_le
    (M := M) (Ndisk := n) target B A Aproj W H step epsilon expansion 0
      ((n : ℝ) ^ 3 + 1 / (n : ℝ) ^ 10) (1 / (n : ℝ) ^ 10) u
      2 (complexDiskLatticeNodeThreshold r 2 n (δdisk / 2))
      (complexDiskLatticeEnergyThreshold n r (δdisk / 2))
      (initializationComplexDiskLatticeFullHiddenBiasThreshold n r δdisk)
        hentry hnet hscore hhigh hcomplement hdisk

end

end MMNNTrain
