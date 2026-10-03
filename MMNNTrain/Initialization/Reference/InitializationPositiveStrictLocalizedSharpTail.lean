import MMNNTrain.Initialization.Reference.InitializationActualStrictHighSourceFiniteRankTail
import MMNNTrain.Initialization.Trajectory.InitializationRenewalScalePositiveStrictCutoffTail
import MMNNTrain.Initialization.Fields.Score.InitializationInitialHiddenDiskStrictLocalizedSharpTail

/-!
# Positive-cutoff probability ledger for the strict localized event

The old sharp ledger fixes the cutoff to zero and uses a cubic high-source
radius. This version inserts the dimension-normalized positive cutoff,
the finite-rank Gaussian high-source radius, and the renewal-scale
strict-complement radius into the same generic disk-localized event.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- At the positive renewal cutoff, the joint strict-localized event has a
fully explicit high-source and complement-tail charge. The analytic net,
score, and disk charges remain the same supplied quantities as in the
zero-cutoff sharp ledger. -/
theorem measure_initializationFullHiddenDiskStrictLocalizedGoodEvent_compl_le_positiveCutoff
    {n r d L N : ℕ} (hn : 1 ≤ n) (hn0 : n ≠ 0) (hr0 : r ≠ 0)
    (target : RealTrigPolynomial)
    (B A Aproj W H step epsilon expansion u : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    {deltaSource deltaDisk : ℝ}
    (hdeltaSource : 0 < deltaSource) (hdeltaSourceOne : deltaSource ≤ 1)
    (hdeltaDisk : 0 < deltaDisk)
    (hnodeBudget : deltaDisk / 2 < 8 * (complexDiskLatticeNodeTailCount r n : ℝ))
    (henergyBudget : deltaDisk / 2 ≤ 4 * (r : ℝ) * (n : ℝ))
    (hbiasBudget : deltaDisk ≤ 4 * (r : ℝ))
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
    let M := generalDeltaStrictTailDegree n r deltaSource 1 (1 / (n : ℝ) ^ 20)
    let tau := renewalScalePositiveStrictCutoff n r M
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
      (initializationFullHiddenDiskStrictLocalizedGoodEvent
        (d := d) (L := L) (N := N) (M := M) (Ndisk := n)
        target B A Aproj W H step epsilon expansion tau
          (initializationStrictHighFiniteRankGaussianSourceRadius r M W deltaSource)
          ((n : ℝ) ^ (-(1 : ℝ) / 10)) u 2
          (complexDiskLatticeNodeThreshold r 2 n (deltaDisk / 2))
          (complexDiskLatticeEnergyThreshold n r (deltaDisk / 2))
          (initializationComplexDiskLatticeFullHiddenBiasThreshold n r deltaDisk))ᶜ ≤
      entryFailure + netFailure + scoreFailure +
        (ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H) +
          ENNReal.ofReal deltaSource) +
        (ENNReal.ofReal (2 * deltaSource) +
          ENNReal.ofReal ((4 / 3 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 20))) +
        ENNReal.ofReal deltaDisk := by
  dsimp only
  let M := generalDeltaStrictTailDegree n r deltaSource 1 (1 / (n : ℝ) ^ 20)
  let tau := renewalScalePositiveStrictCutoff n r M
  have hone : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hhigh :=
    measure_initializationActualStrictHighSourceTailEvent_le_explicitFiniteRankBudget
      (r := r) (M := M) hn0 tau B A W H hB hA hW hH hdeltaSource hdeltaSourceOne
  have hcomplement :=
    measure_initializationActualStrictComplementSourceTailEvent_renewalScaleCutoff
      n r hn0 hr0 hdeltaSource hdeltaSourceOne hone
  have hdisk := measure_initializationComplexDiskLatticeFullHiddenGoodEvent_compl_le_calibrated
    n r 2 n hn0 hr0 (Nat.pos_of_ne_zero hn0) hdeltaDisk
      hnodeBudget henergyBudget hbiasBudget
  exact measure_initializationFullHiddenDiskStrictLocalizedGoodEvent_compl_le
    (M := M) (Ndisk := n) target B A Aproj W H step epsilon expansion tau
      (initializationStrictHighFiniteRankGaussianSourceRadius r M W deltaSource)
      ((n : ℝ) ^ (-(1 : ℝ) / 10)) u 2
      (complexDiskLatticeNodeThreshold r 2 n (deltaDisk / 2))
      (complexDiskLatticeEnergyThreshold n r (deltaDisk / 2))
      (initializationComplexDiskLatticeFullHiddenBiasThreshold n r deltaDisk)
      hentry hnet hscore hhigh hcomplement hdisk

#print axioms measure_initializationFullHiddenDiskStrictLocalizedGoodEvent_compl_le_positiveCutoff

end

end MMNNTrain
