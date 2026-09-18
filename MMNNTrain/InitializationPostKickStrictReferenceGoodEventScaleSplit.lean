import MMNNTrain.InitializationGeneralDeltaStrictComplementGlobalTailScaleSplit
import MMNNTrain.InitializationPostKickStrictReferenceGoodEventRate

/-!
The logarithmic scale ledger for the literal strict-reference good event.

It reuses the strict-complement split-scale calculation instead of rebuilding
the Markov estimate.  Thus the common strict-reference shell depends only on
the Taylor tolerance, cutoff, rank, and degree schedule inequalities.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The general-`δ` strict-reference shell has its concrete three-charge
probability lower bound once the cutoff/rank/degree contribution is split
into the selected logarithmic Hilbert--Schmidt budget. -/
theorem generalDelta_logDegree_strictReferenceGoodEvent_lower_of_rankDegreeBudgets
    (n r : ℕ) (hn : n ≠ 0) (hr : r ≠ 0)
    {B A W H δ meshD tolerance tau scaleA cutoffA rankA degreeA sourceD tailD : ℝ}
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hmeshD : 0 < meshD)
    (htolerance : 0 < tolerance) (htau : 0 ≤ tau)
    (hsourceD : 0 ≤ sourceD) (htailD : 0 ≤ tailD)
    (hlog : 1 < Real.log (n : ℝ))
    (hscaleTolerance : tolerance ≤ (Real.log (n : ℝ)) ^ scaleA / 2)
    (hscaleCutoff : tau ≤ (Real.log (n : ℝ)) ^ cutoffA / 2)
    (hrank : ((r + 1 : ℕ) : ℝ) ≤ (Real.log (n : ℝ)) ^ rankA)
    (hdegree : ((generalDeltaStrictTailDegree n r δ meshD tolerance + 1 : ℕ) : ℝ) ≤
      (Real.log (n : ℝ)) ^ degreeA)
    (hexponents : cutoffA + (rankA + degreeA) / 2 ≤ scaleA) :
    1 - (fullEntryGaussianFailureBudget n r B A W H +
      logarithmicTailTolerance n sourceD +
        (2 * δ + logarithmicTailTolerance n tailD)) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostKickStrictReferenceGoodEvent n r
          (generalDeltaStrictTailDegree n r δ meshD tolerance) B A W H tau
          (sourceOutputMarkovRadius n sourceD)
          (strictComplementMarkovRadius n scaleA tailD)) := by
  have hdimension : Real.sqrt (((r + 1) *
      (generalDeltaStrictTailDegree n r δ meshD tolerance + 1) : ℕ) : ℝ) ≤
      (Real.log (n : ℝ)) ^ ((rankA + degreeA) / 2) :=
    strictComplement_sqrtRankDegree_le_of_logBudgets hlog hrank hdegree
  have hcutoff : tau * Real.sqrt (((r + 1) *
      (generalDeltaStrictTailDegree n r δ meshD tolerance + 1) : ℕ) : ℝ) ≤
      (Real.log (n : ℝ)) ^ scaleA / 2 :=
    strictComplement_cutoffTerm_le_of_logBudgets hlog hscaleCutoff hdimension hexponents
  have hscale : tolerance + tau * Real.sqrt (((r + 1) *
      (generalDeltaStrictTailDegree n r δ meshD tolerance + 1) : ℕ) : ℝ) ≤
      (Real.log (n : ℝ)) ^ scaleA :=
    strictComplement_hsScale_le_of_split hscaleTolerance hcutoff
  exact generalDelta_logDegree_strictReferenceGoodEvent_lower n r hn hr
    hB hA hW hH hδ hδone hmeshD htolerance htau hsourceD htailD hlog
    (add_nonneg htolerance.le (mul_nonneg htau (Real.sqrt_nonneg _))) hscale

end

end MMNNTrain
