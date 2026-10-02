import MMNNTrain.InitializationPostKickStrictProjectionChordLowerShellMeasurable
import MMNNTrain.InitializationOuterWeightSelfBoundEventMeasurable
import MMNNTrain.InitializationUniformSynthesisBounds
import MMNNTrain.InitializationCompactifiedExactScoreUniformPostKickUpper
import MMNNTrain.InitializationPostKickReadableEffectiveDimension
import MMNNTrain.InitializationPostKickStrictReferenceProjectedTraceBound

/-!
# Measurable frozen-high upper shell for the strict actual projection

The environment/high pair is the one selected by the existing strict spectral
split: the high component uses eigenvalues `> tau`, while the complementary
component includes equality and hence has cutoff `≤ tau`.  This module does
not replace that convention by a hard `≥ tau` cutoff, nor assume that the
Gaussian amplitude has no mass on the cutoff eigenspace.

The full-entry compactified-score estimate and the existing source-tail chord
comparison transfer an upper chord bound from the actual one-kick sample to
the frozen-high reference.  A separate measurable projected-row good event
supplies the row-covariance input; it is not inferred from the chord bound.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- Frozen environment/high pairs whose one-kick chord energy is bounded
uniformly over compactified endpoints.  Squared energy is used so each fixed
endpoint condition is closed by coordinate continuity. -/
def initializationPostKickStrictProjectionFrozenHighChordUpperEnergyShell
    {n r : ℕ} (target : RealTrigPolynomial) (expansion upper : ℝ) :
    Set (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) :=
  {eh | ∀ k : CompactifiedChordEndpoint,
    ∑ i, (strictProjectionFrozenHighChordCoordinate target expansion eh k i) ^ 2 ≤ upper ^ 2}

/-- The exposed measurable shell couples the measurable projected-row event
to the frozen-high compactified-chord upper shell. -/
def initializationPostKickStrictProjectionUpperReferenceShell
    {n r : ℕ} (target : RealTrigPolynomial) (expansion rowThreshold upper : ℝ) :
    Set (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) :=
  {eh | eh.1 ∉ nonAmplitudeOuterWeightUniformProjectedEnergySharpBadEvent
      n r 0 (2 * rowThreshold)} ∩
    initializationPostKickStrictProjectionFrozenHighChordUpperEnergyShell
      target expansion upper

/-- Explicit radius inherited by the frozen-high chord from full entry and
the strict-complement source-tail comparison. -/
def initializationPostKickStrictProjectionUpperReferenceChordRadius
    (n r : ℕ) (target : RealTrigPolynomial)
    (B A W entryH expansion highRadius complementRadius : ℝ) : ℝ :=
  (Real.sqrt ((r : ℝ) * ((n : ℝ) * entryH) ^ 2) +
    Real.sqrt (r : ℝ) * |expansion| *
      Real.sqrt (fullEntryCompactifiedExactScoreEnergyUpper n r B A W target)) +
  (r : ℝ) * |expansion| *
    (complementRadius *
      (B + target.coefficientSum + 2 * highRadius + complementRadius))

/-- The explicit transferred radius is nonnegative under the full-entry and
source-tail sign assumptions. -/
theorem initializationPostKickStrictProjectionUpperReferenceChordRadius_nonneg
    {n r : ℕ} (target : RealTrigPolynomial)
    {B A W entryH expansion highRadius complementRadius : ℝ}
    (hB : 0 ≤ B) (_hA : 0 ≤ A) (_hW : 0 ≤ W)
    (hhighRadius : 0 ≤ highRadius) (hcomplementRadius : 0 ≤ complementRadius) :
    0 ≤ initializationPostKickStrictProjectionUpperReferenceChordRadius n r target B A W
      entryH expansion highRadius complementRadius := by
  unfold initializationPostKickStrictProjectionUpperReferenceChordRadius
  have hq : 0 ≤ fullEntryCompactifiedExactScoreEnergyUpper n r B A W target := by
    unfold fullEntryCompactifiedExactScoreEnergyUpper
    positivity
  have hmain : 0 ≤ Real.sqrt ((r : ℝ) * ((n : ℝ) * entryH) ^ 2) +
      Real.sqrt (r : ℝ) * |expansion| *
        Real.sqrt (fullEntryCompactifiedExactScoreEnergyUpper n r B A W target) := by
    positivity
  have hcoeff : 0 ≤ B + target.coefficientSum + 2 * highRadius + complementRadius :=
    add_nonneg (add_nonneg (add_nonneg hB target.coefficientSum_nonneg)
      (mul_nonneg (by norm_num) hhighRadius)) hcomplementRadius
  exact add_nonneg hmain <| mul_nonneg
    (mul_nonneg (Nat.cast_nonneg r) (abs_nonneg expansion))
    (mul_nonneg hcomplementRadius hcoeff)

/-- The endpoint-uniform frozen-high chord-energy shell is closed. -/
theorem isClosed_initializationPostKickStrictProjectionFrozenHighChordUpperEnergyShell
    {n r : ℕ} (target : RealTrigPolynomial) (expansion upper : ℝ) :
    IsClosed (initializationPostKickStrictProjectionFrozenHighChordUpperEnergyShell
      (n := n) (r := r) target expansion upper) := by
  have heq :
      initializationPostKickStrictProjectionFrozenHighChordUpperEnergyShell
          (n := n) (r := r) target expansion upper =
        ⋂ k : CompactifiedChordEndpoint,
          {eh : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n |
            ∑ i, (strictProjectionFrozenHighChordCoordinate target expansion eh k i) ^ 2 ≤
              upper ^ 2} := by
    ext eh
    simp [initializationPostKickStrictProjectionFrozenHighChordUpperEnergyShell,
      Set.mem_iInter]
  rw [heq]
  apply isClosed_iInter
  intro k
  apply isClosed_le
  · apply continuous_finsetSum
    intro i _
    exact (continuous_strictProjectionFrozenHighChordCoordinate target expansion k i).pow 2
  · exact continuous_const

/-- The strict-projection exposed reference shell is Borel measurable. -/
theorem measurableSet_initializationPostKickStrictProjectionUpperReferenceShell
    {n r : ℕ} (target : RealTrigPolynomial) (expansion rowThreshold upper : ℝ) :
    MeasurableSet (initializationPostKickStrictProjectionUpperReferenceShell
      (n := n) (r := r) target expansion rowThreshold upper) := by
  change MeasurableSet
    ({eh : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n |
        eh.1 ∉ nonAmplitudeOuterWeightUniformProjectedEnergySharpBadEvent
          n r 0 (2 * rowThreshold)} ∩
      initializationPostKickStrictProjectionFrozenHighChordUpperEnergyShell
        (n := n) (r := r) target expansion upper)
  apply MeasurableSet.inter
  · change MeasurableSet
      ((fun eh : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦ eh.1) ⁻¹'
        (nonAmplitudeOuterWeightUniformProjectedEnergySharpBadEvent
          n r 0 (2 * rowThreshold))ᶜ)
    exact (measurableSet_nonAmplitudeOuterWeightUniformProjectedEnergySharpBadEvent
      n r 0 (2 * rowThreshold)).compl.preimage measurable_fst
  · exact (isClosed_initializationPostKickStrictProjectionFrozenHighChordUpperEnergyShell
      target expansion upper).measurableSet

/-- The exposed shell remains measurable when pulled back to the original
initialization sample through the actual strict environment/high selector. -/
theorem measurableSet_preimage_initializationActualStrictEnvironmentHigh_strictProjectionUpperReferenceShell
    {n r M : ℕ} (target : RealTrigPolynomial) (expansion tau rowThreshold upper : ℝ) :
    MeasurableSet ((initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau) ⁻¹'
      initializationPostKickStrictProjectionUpperReferenceShell
        target expansion rowThreshold upper) := by
  apply MeasurableSet.preimage
  · exact measurableSet_initializationPostKickStrictProjectionUpperReferenceShell
      target expansion rowThreshold upper
  · exact measurable_initializationActualStrictEnvironmentHigh n r M tau

/-- The selected raw event: the exact existing actual strict-projection
comparison-good event, intersected with the separate projected-row good
environment condition. -/
def initializationPostKickStrictProjectionUpperReferenceGoodEvent
    (n r M : ℕ)
    (B A W entryH tau highRadius complementRadius rowThreshold : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  initializationPostKickStrictProjectionChordDistanceGoodEvent
      n r M B A W entryH tau highRadius complementRadius ∩
    {z | (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).1 ∉
      nonAmplitudeOuterWeightUniformProjectedEnergySharpBadEvent n r 0 (2 * rowThreshold)}

/-- The row-good environment condition, together with the selected actual
comparison shell, transfers the full-entry upper chord bound to the frozen
strict-high reference. -/
theorem initializationPostKickStrictProjectionUpperReferenceGoodEvent_mem_shell
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0)
    (expansion : ℝ) {B A W entryH tau highRadius complementRadius rowThreshold : ℝ}
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hhighRadius : 0 ≤ highRadius) (hcomplementRadius : 0 ≤ complementRadius)
    {upper : ℝ}
    (hRadius : initializationPostKickStrictProjectionUpperReferenceChordRadius n r target
      B A W entryH expansion highRadius complementRadius ≤ upper)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostKickStrictProjectionUpperReferenceGoodEvent
      n r M B A W entryH tau highRadius complementRadius rowThreshold) :
    initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z ∈
      initializationPostKickStrictProjectionUpperReferenceShell target expansion
        rowThreshold upper := by
  let eh := initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z
  let reference := initializationPostFirstKickStrictFrozenHighSample eh.1 eh.2
  let actualChord (x y : ℝ) :=
    hiddenCurveCompactifiedDividedDifferenceEuclideanVector (decodeInitialization z).1
      (simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
        (etaKick n r expansion)) x y
  let referenceChord (x y : ℝ) :=
    hiddenCurveCompactifiedDividedDifferenceEuclideanVector (decodeInitialization reference).1
      (simultaneousStep (decodeInitialization reference).2
        (populationGradient (decodeInitialization reference).1 (decodeInitialization reference).2
          target.eval) (etaKick n r expansion)) x y
  let entryUpper := Real.sqrt ((r : ℝ) * ((n : ℝ) * entryH) ^ 2) +
    Real.sqrt (r : ℝ) * |expansion| *
      Real.sqrt (fullEntryCompactifiedExactScoreEnergyUpper n r B A W target)
  let comparisonError := (r : ℝ) * |expansion| *
    (complementRadius *
      (B + target.coefficientSum + 2 * highRadius + complementRadius))
  let bound := entryUpper + comparisonError
  have hentry : z ∈ fullEntryEvent n r B A W entryH := hz.1.1.1
  have hentrySubset := fullEntryEvent_subset_postFirstKickCompactifiedChordUniformNormUpperEvent
    (n := n) (r := r) B A W entryH hB hA hW target hn expansion
  have hentryUpper := hentrySubset hentry
  have hentryChord (k : CompactifiedChordEndpoint) :
      ‖actualChord k.1.1 k.1.2‖ ≤ entryUpper := by
    simpa only [actualChord, entryUpper] using hentryUpper k
  have hcomparison (x y : ℝ) :
      ‖actualChord x y - referenceChord x y‖ ≤ comparisonError := by
    have h := norm_postFirstKickCompactifiedChord_sub_actualStrictFrozenHigh_le_of_mem_distanceGoodEvent
      target hn expansion hB hhighRadius hcomplementRadius hz.1 x y
    simpa only [actualChord, referenceChord, eh, reference, comparisonError] using h
  have hcoeff : 0 ≤ B + target.coefficientSum + 2 * highRadius + complementRadius := by
    exact add_nonneg (add_nonneg (add_nonneg hB target.coefficientSum_nonneg)
      (mul_nonneg (by norm_num) hhighRadius)) hcomplementRadius
  have herror : 0 ≤ comparisonError := by
    dsimp [comparisonError]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg r) (abs_nonneg expansion))
      (mul_nonneg hcomplementRadius hcoeff)
  have hboundEq : bound = initializationPostKickStrictProjectionUpperReferenceChordRadius n r
      target B A W entryH expansion highRadius complementRadius := by
    dsimp [bound, entryUpper, comparisonError,
      initializationPostKickStrictProjectionUpperReferenceChordRadius]
  have hboundNonneg : 0 ≤ bound := by
    rw [hboundEq]
    exact initializationPostKickStrictProjectionUpperReferenceChordRadius_nonneg target hB hA hW
      hhighRadius hcomplementRadius
  have hboundLeUpper : bound ≤ upper := by
    rw [hboundEq]
    exact hRadius
  have hupperNonneg : 0 ≤ upper := hboundNonneg.trans hboundLeUpper
  have hbound (k : CompactifiedChordEndpoint) :
      ‖referenceChord k.1.1 k.1.2‖ ≤ bound := by
    have hreverse :
        ‖referenceChord k.1.1 k.1.2 - actualChord k.1.1 k.1.2‖ =
          ‖actualChord k.1.1 k.1.2 - referenceChord k.1.1 k.1.2‖ :=
      norm_sub_rev _ _
    calc
      ‖referenceChord k.1.1 k.1.2‖ =
          ‖(referenceChord k.1.1 k.1.2 - actualChord k.1.1 k.1.2) +
              actualChord k.1.1 k.1.2‖ := by
        have hvec : (referenceChord k.1.1 k.1.2 - actualChord k.1.1 k.1.2) +
            actualChord k.1.1 k.1.2 = referenceChord k.1.1 k.1.2 := by abel
        exact (congrArg norm hvec).symm
      _ ≤ ‖referenceChord k.1.1 k.1.2 - actualChord k.1.1 k.1.2‖ +
          ‖actualChord k.1.1 k.1.2‖ := norm_add_le _ _
      _ ≤ comparisonError + entryUpper :=
        add_le_add (hreverse.le.trans (hcomparison k.1.1 k.1.2))
          (hentryChord k)
      _ = bound := by dsimp [bound]; ring
  have henergy (k : CompactifiedChordEndpoint) :
      ∑ i, (strictProjectionFrozenHighChordCoordinate target expansion eh k i) ^ 2 ≤
        upper ^ 2 := by
    have hnorm : ‖referenceChord k.1.1 k.1.2‖ ≤ upper := (hbound k).trans hboundLeUpper
    change ‖hiddenCurveCompactifiedDividedDifferenceEuclideanVector
      (decodeInitialization reference).1
      (simultaneousStep (decodeInitialization reference).2
        (populationGradient (decodeInitialization reference).1
          (decodeInitialization reference).2 target.eval) (etaKick n r expansion)
        ) k.1.1 k.1.2‖ ≤ upper at hnorm
    rw [norm_hiddenCurveCompactifiedDividedDifferenceEuclideanVector] at hnorm
    have hcoordinates :
        (∑ i, (strictProjectionFrozenHighChordCoordinate target expansion eh k i) ^ 2) =
          ∑ i, (hiddenCurveCompactifiedDividedDifference
            (decodeInitialization reference).1
            (simultaneousStep (decodeInitialization reference).2
              (populationGradient (decodeInitialization reference).1
                (decodeInitialization reference).2 target.eval) (etaKick n r expansion)
              ) k.1.1 k.1.2 i) ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      rfl
    rw [hcoordinates]
    have hsumNonneg : 0 ≤ ∑ i,
        (hiddenCurveCompactifiedDividedDifference (decodeInitialization reference).1
          (simultaneousStep (decodeInitialization reference).2
            (populationGradient (decodeInitialization reference).1
              (decodeInitialization reference).2 target.eval) (etaKick n r expansion)
            ) k.1.1 k.1.2 i) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hsquared := (sq_le_sq₀ (Real.sqrt_nonneg _) hupperNonneg).mpr hnorm
    rw [Real.sq_sqrt hsumNonneg] at hsquared
    exact hsquared
  have hrow : eh.1 ∉ nonAmplitudeOuterWeightUniformProjectedEnergySharpBadEvent
      n r 0 (2 * rowThreshold) := hz.2
  have hshell : eh ∈ initializationPostKickStrictProjectionUpperReferenceShell
      target expansion rowThreshold upper := ⟨hrow, henergy⟩
  exact hshell

/-- The projected-row good condition in the exposed shell gives the row
covariance bound required by the post-kick effective-dimension estimate. -/
theorem paperOuterRowCovarianceBound_of_mem_initializationPostKickStrictProjectionUpperReferenceShell
    {n r : ℕ} (hr : 25 ≤ r) {target : RealTrigPolynomial} {expansion rowThreshold upper : ℝ}
    {eh : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n}
    (heh : eh ∈ initializationPostKickStrictProjectionUpperReferenceShell
      target expansion rowThreshold upper)
    (hscale : 4 * rowThreshold ≤ (n : ℝ) / (2 * (r : ℝ))) :
    paperOuterRowCovarianceBound
      (decodeInitialization
        (initializationPostFirstKickStrictFrozenHighSample eh.1 eh.2)).1.outerWeight := by
  let reference := initializationPostFirstKickStrictFrozenHighSample eh.1 eh.2
  have hrow : eh.1 ∉ nonAmplitudeOuterWeightUniformProjectedEnergySharpBadEvent
      n r 0 (2 * rowThreshold) := heh.1
  have henv : nonAmplitudeEnvironmentTuple n r reference = eh.1 :=
    nonAmplitudeEnvironmentTuple_postFirstKickStrictFrozenHighSample eh.1 eh.2
  have hraw : reference ∉ initializationOuterWeightUniformProjectedEnergySharpBadEvent
      n r 0 (2 * rowThreshold) := by
    intro hbad
    apply hrow
    rw [← henv]
    exact (mem_nonAmplitudeOuterWeightUniformProjectedEnergySharpBadEvent_iff
      reference 0 (2 * rowThreshold)).mpr hbad
  have hgrid : ∀ v ∈ finiteUnitSphereGridFunctions r,
      initializationOuterWeightProjectedEnergy n r v reference ≤ 4 * rowThreshold := by
    intro v hv
    have hunit : ∑ i, v i ^ 2 = 1 := by
      rw [finiteUnitSphereGridFunctions] at hv
      obtain ⟨u, _, huv⟩ := Finset.mem_image.mp hv
      rw [← huv]
      exact finiteUnitSphereGridFunction_unit u
    by_contra hnot
    have hlarge : 4 * rowThreshold < initializationOuterWeightProjectedEnergy n r v reference :=
      lt_of_not_ge hnot
    apply hraw
    refine ⟨v, hunit, ?_⟩
    change 2 * (2 * rowThreshold) +
      2 * (1 / (4 * (r : ℝ))) * ((n : ℝ) * 0) <
        initializationOuterWeightProjectedEnergy n r v reference
    nlinarith
  exact paperOuterRowCovarianceBound_of_projectedEnergyGridBound hr reference hscale hgrid

/-- The closed exposed upper-energy shell gives the usual norm upper bound
for the literal frozen-high sample. -/
theorem frozenHighSample_mem_chordUniformNormUpper_of_upperEnergyShell
    {n r : ℕ} {target : RealTrigPolynomial} {expansion upper : ℝ}
    {eh : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n}
    (hupper : 0 ≤ upper)
    (heh : eh ∈ initializationPostKickStrictProjectionFrozenHighChordUpperEnergyShell
      target expansion upper) :
    initializationPostFirstKickStrictFrozenHighSample eh.1 eh.2 ∈
      initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
        n r target expansion upper := by
  intro k
  rw [norm_hiddenCurveCompactifiedDividedDifferenceEuclideanVector]
  change Real.sqrt (∑ i, (strictProjectionFrozenHighChordCoordinate
    target expansion eh k i) ^ 2) ≤ upper
  exact (Real.sqrt_le_sqrt (heh k)).trans_eq
    ((Real.sqrt_sq_eq_abs upper).trans (abs_of_nonneg hupper))

/-- Reuse the equal-cell readable effective-dimension bound on the measurable
exposed upper shell, constructing its balanced mesh internally. No global
bound over arbitrary frozen-high fibers is asserted. -/
theorem strictReferenceCandidate_effectiveDimension_half_le_five_scale_on_upperShell
    {n r : ℕ} (hn : n ≠ 0) (hr : 25 ≤ r)
    (target : RealTrigPolynomial) (expansion q qThird Lambda ell rowThreshold : ℝ)
    {eh : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n}
    (heh : eh ∈ initializationPostKickStrictProjectionUpperReferenceShell
      target expansion rowThreshold (3 * Real.sqrt (r : ℝ) * Lambda * ell))
    (hrow : 4 * rowThreshold ≤ (n : ℝ) / (2 * (r : ℝ)))
    (hq : 0 < q) (hqThird : 0 < qThird) (hqThird_cube : qThird ^ 3 = q)
    (hLambda : 0 < Lambda) (hell : 1 ≤ ell)
    (hbalance : qThird ≤ Lambda * ell) :
    finiteSourceRidgeEffectiveDimension
      (initializationPostFirstKickStrictReferenceCandidateFeatureMap target
        (etaKick n r expansion) eh.1 eh.2)
      ((q / Lambda) / 2) (by positivity) ≤ 5 * Lambda * ell / qThird := by
  obtain ⟨J, hJ, hmeshWidth, hmeshRank⟩ :=
    exists_readableEffectiveDimensionEqualCellMesh hLambda hell hqThird hbalance
  have hcov :=
    paperOuterRowCovarianceBound_of_mem_initializationPostKickStrictProjectionUpperReferenceShell
      hr heh hrow
  have hchord := frozenHighSample_mem_chordUniformNormUpper_of_upperEnergyShell
    (by positivity : 0 ≤ 3 * Real.sqrt (r : ℝ) * Lambda * ell) heh.2
  simpa only [initializationPostFirstKickStrictReferenceCandidateFeatureMap,
    initializationPostFirstKickStrictFrozenHighParameters,
    initializationPostFirstKickReadableEffectiveDimensionParameters] using
    initializationPostFirstKick_readableEffectiveDimension_half_le_five_scale
      hn (by omega) hJ target expansion q qThird Lambda ell
      (initializationPostFirstKickStrictFrozenHighSample eh.1 eh.2)
      hcov hchord hq hqThird hqThird_cube hLambda hell hmeshWidth hmeshRank

#print axioms strictReferenceCandidate_effectiveDimension_half_le_five_scale_on_upperShell

/-- The local readable dimension controls the strict-complement quadratic
trace at half ridge. The cutoff may be arbitrary; only its orthogonal
projection property is used. -/
theorem strictReferenceCandidate_complementTrace_half_le_five_scale_on_upperShell
    {n r M : ℕ} (hn : n ≠ 0) (hr : 25 ≤ r)
    (target : RealTrigPolynomial) (expansion tau q qThird Lambda ell rowThreshold : ℝ)
    {eh : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n}
    (heh : eh ∈ initializationPostKickStrictProjectionUpperReferenceShell
      target expansion rowThreshold (3 * Real.sqrt (r : ℝ) * Lambda * ell))
    (hrow : 4 * rowThreshold ≤ (n : ℝ) / (2 * (r : ℝ)))
    (hq : 0 < q) (hqThird : 0 < qThird) (hqThird_cube : qThird ^ 3 = q)
    (hLambda : 0 < Lambda) (hell : 1 ≤ ell)
    (hbalance : qThird ≤ Lambda * ell) :
    (finiteSourceCovarianceResolventQuadraticMatrix
      (initializationPostFirstKickStrictReferenceCandidateFeatureMap target
        (etaKick n r expansion) eh.1 eh.2)
      ((initializationPostFirstKickStrictReferenceCandidateFeatureMap target
        (etaKick n r expansion) eh.1 eh.2).comp
          (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
            (sourceActualCompressionStrictHighComplementMatrix (M := M) eh.1 tau)))
      ((q / Lambda) / 2) (by positivity)).trace ≤ 5 * Lambda * ell / qThird := by
  exact (finiteSourceStrictComplement_trace_le_effectiveDimension _ eh.1 tau
    (by positivity)).trans
      (strictReferenceCandidate_effectiveDimension_half_le_five_scale_on_upperShell
        hn hr target expansion q qThird Lambda ell rowThreshold
        heh hrow hq hqThird hqThird_cube hLambda hell hbalance)

#print axioms strictReferenceCandidate_complementTrace_half_le_five_scale_on_upperShell

/-- On the selected actual comparison-good event and the measurable row-good
environment, the frozen-high reference has both the transferred compactified
chord upper bound and the paper's row-covariance bound. -/
theorem initializationPostKickStrictProjectionUpperReferenceGoodEvent_implies_frozenHigh_row_and_chord_upper
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0) (_hr : r ≠ 0)
    (hr25 : 25 ≤ r) (expansion : ℝ)
    {B A W entryH tau highRadius complementRadius rowThreshold : ℝ}
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hhighRadius : 0 ≤ highRadius) (hcomplementRadius : 0 ≤ complementRadius)
    {upper : ℝ}
    (hRadius : initializationPostKickStrictProjectionUpperReferenceChordRadius n r target
      B A W entryH expansion highRadius complementRadius ≤ upper)
    (hscale : 4 * rowThreshold ≤ (n : ℝ) / (2 * (r : ℝ)))
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostKickStrictProjectionUpperReferenceGoodEvent
      n r M B A W entryH tau highRadius complementRadius rowThreshold) :
    paperOuterRowCovarianceBound
      (decodeInitialization
        (initializationPostFirstKickStrictFrozenHighSample
          (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).1
          (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2)).1.outerWeight ∧
    initializationPostFirstKickStrictFrozenHighSample
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).1
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2 ∈
        initializationPostFirstKickCompactifiedChordUniformNormUpperEvent n r target expansion
          upper := by
  have hshell := initializationPostKickStrictProjectionUpperReferenceGoodEvent_mem_shell
    target hn expansion hB hA hW hhighRadius hcomplementRadius hRadius hz
  have hrow := paperOuterRowCovarianceBound_of_mem_initializationPostKickStrictProjectionUpperReferenceShell
    hr25 hshell hscale
  let eh := initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z
  have henergyShell :
      eh ∈ initializationPostKickStrictProjectionFrozenHighChordUpperEnergyShell
        target expansion upper := hshell.2
  have hupperNonneg : 0 ≤ upper := by
    exact (initializationPostKickStrictProjectionUpperReferenceChordRadius_nonneg target hB hA hW
      hhighRadius hcomplementRadius).trans hRadius
  have hchord := frozenHighSample_mem_chordUniformNormUpper_of_upperEnergyShell
    hupperNonneg henergyShell
  exact ⟨by simpa [eh] using hrow, by simpa [eh] using hchord⟩

end

end MMNNTrain
