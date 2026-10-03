import MMNNTrain.Initialization.Fields.Score.InitializationInitialHiddenDiskUniformShell
import MMNNTrain.Initialization.EntryKick.Fields.InitializationPostKickStrictProjectionChordDistanceShell
import MMNNTrain.Initialization.EntryKick.Reference.InitializationPostKickStrictProjectionChordLowerShell
import MMNNTrain.Initialization.Fields.Score.InitializationInitialHiddenDiskCalibratedTail

/-!
# Disk-controlled lower chords after strict-high projection

This adapter transfers the improved disk-envelope lower bound through the
existing compactified chord-distance shell.
-/

namespace MMNNTrain

open Set
open MeasureTheory

noncomputable section

/-- The disk-controlled initial chord and exact score lower bound survive
strict-high projection after paying the source-tail chord error. -/
theorem fullHiddenDisk_strictProjectedFrozenSample_mem_compactifiedChordLower
    (target : RealTrigPolynomial) {n r M N : ℕ} (hn : n ≠ 0)
    (expansion : ℝ) {B A W H tau highRadius complementRadius u projectedLower
      R nodeBound energyBound biasBound : ℝ}
    (hB : 0 ≤ B) (hhighRadius : 0 ≤ highRadius)
    (hcomplementRadius : 0 ≤ complementRadius)
    (hR : 0 < R) (hN : 0 < N) (hsource : 2 ≤ R)
    (hnodeBound : 0 ≤ nodeBound) (hbiasBound : 0 ≤ biasBound)
    (hu : 0 ≤ u) (hprojectedLower : 0 ≤ projectedLower)
    (hscoreMargin : 0 ≤ Real.sqrt (r : ℝ) * |expansion| * Real.sqrt (u ^ 2) -
      Real.sqrt ((r : ℝ) *
        (initializationComplexDiskLatticeFullHiddenEnvelope
          n R N nodeBound energyBound biasBound) ^ 2))
    (hlowerMargin : Real.sqrt projectedLower +
      (r : ℝ) * |expansion| *
        (complementRadius *
          (B + target.coefficientSum + 2 * highRadius + complementRadius)) ≤
      Real.sqrt ((Real.sqrt (r : ℝ) * |expansion| * Real.sqrt (u ^ 2) -
        Real.sqrt ((r : ℝ) *
          (initializationComplexDiskLatticeFullHiddenEnvelope
            n R N nodeBound energyBound biasBound) ^ 2)) ^ 2))
    {z : InitializationCoordinate n r → ℝ}
    (hzDistance : z ∈ initializationPostKickStrictProjectionChordDistanceGoodEvent
      n r M B A W H tau highRadius complementRadius)
    (hzDisk : z ∈ initializationComplexDiskLatticeFullHiddenGoodEvent
      n r R N nodeBound energyBound biasBound)
    (hzScore : z ∈ (compactifiedExactScoreEndpointSmallEvent target u)ᶜ) :
    initializationPostFirstKickStrictFrozenHighSample
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).1
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2 ∈
      initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
        n r target expansion projectedLower := by
  have hzLower :=
    fullEntryEvent_inter_fullHiddenDisk_inter_compl_exactScore_subset_postKickUniform
      B A W H target R nodeBound energyBound biasBound expansion u hn hR hN
        hsource hnodeBound hbiasBound hu hscoreMargin
          ⟨⟨hzDistance.1.1, hzDisk⟩, hzScore⟩
  refine strictProjectedFrozenSample_mem_compactifiedChordLower_of_original_of_chordDistance
    target expansion tau (sq_nonneg _) hprojectedLower hlowerMargin hzLower ?_
  intro k
  exact norm_postFirstKickCompactifiedChord_sub_actualStrictFrozenHigh_le_of_mem_distanceGoodEvent
    target hn expansion hB hhighRadius hcomplementRadius hzDistance k.1.1 k.1.2

/-- The projected lower-chord event with the calibrated initial disk shell
included explicitly. -/
def initializationFullHiddenDiskStrictProjectionChordLowerGoodEvent
    (n r M N : ℕ) (target : RealTrigPolynomial)
    (B A W H tau highRadius complementRadius u R nodeBound energyBound biasBound : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  initializationPostKickStrictProjectionChordLowerGoodEvent
      n r M target B A W H tau highRadius complementRadius u ∩
    initializationComplexDiskLatticeFullHiddenGoodEvent
      n r R N nodeBound energyBound biasBound

/-- The new disk shell gives a lower bound for the same strict frozen sample
used in the localized-covariance argument. -/
theorem initializationFullHiddenDiskStrictProjectionChordLowerGoodEvent_implies_lower
    (target : RealTrigPolynomial) {n r M N : ℕ} (hn : n ≠ 0)
    (expansion : ℝ) {B A W H tau highRadius complementRadius u projectedLower
      R nodeBound energyBound biasBound : ℝ}
    (hB : 0 ≤ B) (hhighRadius : 0 ≤ highRadius)
    (hcomplementRadius : 0 ≤ complementRadius)
    (hR : 0 < R) (hN : 0 < N) (hsource : 2 ≤ R)
    (hnodeBound : 0 ≤ nodeBound) (hbiasBound : 0 ≤ biasBound)
    (hu : 0 ≤ u) (hprojectedLower : 0 ≤ projectedLower)
    (hscoreMargin : 0 ≤ Real.sqrt (r : ℝ) * |expansion| * Real.sqrt (u ^ 2) -
      Real.sqrt ((r : ℝ) *
        (initializationComplexDiskLatticeFullHiddenEnvelope
          n R N nodeBound energyBound biasBound) ^ 2))
    (hlowerMargin : Real.sqrt projectedLower +
      (r : ℝ) * |expansion| *
        (complementRadius *
          (B + target.coefficientSum + 2 * highRadius + complementRadius)) ≤
      Real.sqrt ((Real.sqrt (r : ℝ) * |expansion| * Real.sqrt (u ^ 2) -
        Real.sqrt ((r : ℝ) *
          (initializationComplexDiskLatticeFullHiddenEnvelope
            n R N nodeBound energyBound biasBound) ^ 2)) ^ 2))
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationFullHiddenDiskStrictProjectionChordLowerGoodEvent
      n r M N target B A W H tau highRadius complementRadius u R
        nodeBound energyBound biasBound) :
    initializationPostFirstKickStrictFrozenHighSample
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).1
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2 ∈
      initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
        n r target expansion projectedLower := by
  exact fullHiddenDisk_strictProjectedFrozenSample_mem_compactifiedChordLower
    target hn expansion hB hhighRadius hcomplementRadius hR hN hsource
      hnodeBound hbiasBound hu hprojectedLower hscoreMargin hlowerMargin
        hz.1.1 hz.2 hz.1.2

/-- The disk shell adds exactly one calibrated charge to the existing
entry, score, and source-tail ledger. -/
theorem measure_initializationFullHiddenDiskStrictProjectionChordLowerGoodEvent_compl_le
    {n r M N : ℕ} (target : RealTrigPolynomial)
    (B A W H tau highRadius complementRadius u R nodeBound energyBound biasBound : ℝ)
    {entryFailure scoreFailure highFailure complementFailure diskFailure : ENNReal}
    (hentry : (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
        (fullEntryEvent n r B A W H)ᶜ ≤ entryFailure)
    (hscore : (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
        (fullEntryEvent n r B A W H ∩
          compactifiedExactScoreEndpointSmallEvent (n := n) (r := r) target u) ≤
        scoreFailure)
    (hhigh : (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
        (initializationActualStrictHighSourceTailEvent n r M tau highRadius) ≤
        highFailure)
    (hcomplement : (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
        (initializationActualStrictComplementSourceTailEvent
          n r M tau complementRadius) ≤ complementFailure)
    (hdisk : (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
        (initializationComplexDiskLatticeFullHiddenGoodEvent
          n r R N nodeBound energyBound biasBound)ᶜ ≤ diskFailure) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
      (initializationFullHiddenDiskStrictProjectionChordLowerGoodEvent
        n r M N target B A W H tau highRadius complementRadius u R
          nodeBound energyBound biasBound)ᶜ ≤
      entryFailure + scoreFailure + highFailure + complementFailure + diskFailure := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have hbase := measure_initializationPostKickStrictProjectionChordLowerGoodEvent_compl_le
    target B A W H tau highRadius complementRadius u hentry hscore hhigh hcomplement
  calc
    μ (initializationFullHiddenDiskStrictProjectionChordLowerGoodEvent
        n r M N target B A W H tau highRadius complementRadius u R
          nodeBound energyBound biasBound)ᶜ =
      μ ((initializationPostKickStrictProjectionChordLowerGoodEvent
          n r M target B A W H tau highRadius complementRadius u)ᶜ ∪
        (initializationComplexDiskLatticeFullHiddenGoodEvent
          n r R N nodeBound energyBound biasBound)ᶜ) := by
      rw [initializationFullHiddenDiskStrictProjectionChordLowerGoodEvent, Set.compl_inter]
    _ ≤ μ (initializationPostKickStrictProjectionChordLowerGoodEvent
          n r M target B A W H tau highRadius complementRadius u)ᶜ +
        μ (initializationComplexDiskLatticeFullHiddenGoodEvent
          n r R N nodeBound energyBound biasBound)ᶜ := measure_union_le _ _
    _ ≤ entryFailure + scoreFailure + highFailure + complementFailure + diskFailure :=
      add_le_add hbase hdisk

/-- An additive schedule margin implies the exact square-root condition for
the localized-covariance threshold after strict projection. -/
theorem canonicalLowerChordThreshold_disk_projection_margin
    (r : ℕ) {C expansion u error : ℝ} (hC : 0 ≤ C) (hu : 0 ≤ u)
    (herror : 0 ≤ error)
    (hdominance : Real.sqrt (r : ℝ) * C +
      Real.sqrt (6144 * Real.pi * (r : ℝ)) + error ≤
      Real.sqrt (r : ℝ) * |expansion| * u) :
    Real.sqrt (6144 * Real.pi * (r : ℝ)) + error ≤
      Real.sqrt ((Real.sqrt (r : ℝ) * |expansion| * Real.sqrt (u ^ 2) -
        Real.sqrt ((r : ℝ) * C ^ 2)) ^ 2) := by
  have hscore : Real.sqrt (u ^ 2) = u := by
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hu]
  have hinitial : Real.sqrt ((r : ℝ) * C ^ 2) = Real.sqrt (r : ℝ) * C := by
    rw [Real.sqrt_mul (Nat.cast_nonneg r), Real.sqrt_sq_eq_abs, abs_of_nonneg hC]
  rw [hscore, hinitial]
  have hmargin : 0 ≤ Real.sqrt (r : ℝ) * |expansion| * u -
      Real.sqrt (r : ℝ) * C := by
    have hroot := Real.sqrt_nonneg (6144 * Real.pi * (r : ℝ))
    linarith
  rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hmargin]
  linarith

end

end MMNNTrain
