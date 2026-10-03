import MMNNTrain.Initialization.EntryKick.Reference.InitializationPostKickStrictProjectionChordLowerShellMeasurable
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightSelfBoundEventMeasurable
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSynthesisBounds
import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedExactScoreUniformPostKickUpper
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickReadableEffectiveDimension
import MMNNTrain.Initialization.EntryKick.Reference.InitializationPostKickStrictReferenceProjectedTraceBound
import MMNNTrain.Initialization.EntryKick.Reference.InitializationPostKickStrictReferenceHilbertGoodEvent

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

open MeasureTheory Set Filter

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

/-- Transfer any actual post-kick chord cap to the exposed frozen-high shell.
The sharp H10 cap can therefore replace the coarse full-entry cap without
repeating the strict-projection comparison argument. -/
theorem initializationPostKickStrictProjectionUpperReferenceGoodEvent_mem_shell_of_chordUpper
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0)
    (expansion : ℝ) {B A W entryH tau highRadius complementRadius rowThreshold : ℝ}
    (hB : 0 ≤ B) (hhighRadius : 0 ≤ highRadius)
    (hcomplementRadius : 0 ≤ complementRadius) {actualUpper upper : ℝ}
    (hupper : 0 ≤ upper)
    (hRadius : actualUpper + (r : ℝ) * |expansion| *
      (complementRadius *
        (B + target.coefficientSum + 2 * highRadius + complementRadius)) ≤ upper)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostKickStrictProjectionUpperReferenceGoodEvent
      n r M B A W entryH tau highRadius complementRadius rowThreshold)
    (hactual : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion actualUpper) :
    initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z ∈
      initializationPostKickStrictProjectionUpperReferenceShell target expansion
        rowThreshold upper := by
  refine ⟨hz.2, ?_⟩
  intro k
  let eh := initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z
  let reference := initializationPostFirstKickStrictFrozenHighSample eh.1 eh.2
  let chord (s : InitializationCoordinate n r → ℝ) :=
    hiddenCurveCompactifiedDividedDifferenceEuclideanVector (decodeInitialization s).1
      (simultaneousStep (decodeInitialization s).2
        (populationGradient (decodeInitialization s).1 (decodeInitialization s).2 target.eval)
        (etaKick n r expansion)) k.1.1 k.1.2
  have hcomparison :=
    norm_postFirstKickCompactifiedChord_sub_actualStrictFrozenHigh_le_of_mem_distanceGoodEvent
      target hn expansion hB hhighRadius hcomplementRadius hz.1 k.1.1 k.1.2
  have hnorm : ‖chord reference‖ ≤ upper := by
    calc
      ‖chord reference‖ ≤ ‖chord z‖ + ‖chord z - chord reference‖ :=
        norm_le_insert _ _
      _ ≤ actualUpper + (r : ℝ) * |expansion| *
          (complementRadius *
            (B + target.coefficientSum + 2 * highRadius + complementRadius)) :=
        add_le_add (hactual k) hcomparison
      _ ≤ upper := hRadius
  rw [norm_hiddenCurveCompactifiedDividedDifferenceEuclideanVector] at hnorm
  have hsum : 0 ≤ ∑ i, (strictProjectionFrozenHighChordCoordinate
      target expansion eh k i) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  change Real.sqrt (∑ i, (strictProjectionFrozenHighChordCoordinate
    target expansion eh k i) ^ 2) ≤ upper at hnorm
  have hsq := (sq_le_sq₀ (Real.sqrt_nonneg _) hupper).mpr hnorm
  rwa [Real.sq_sqrt hsum] at hsq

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

  apply initializationPostKickStrictProjectionUpperReferenceGoodEvent_mem_shell_of_chordUpper
    target hn expansion hB hhighRadius hcomplementRadius
    ((initializationPostKickStrictProjectionUpperReferenceChordRadius_nonneg target
      hB hA hW hhighRadius hcomplementRadius).trans hRadius) hRadius hz
  exact fullEntryEvent_subset_postFirstKickCompactifiedChordUniformNormUpperEvent
    B A W entryH hB hA hW target hn expansion hz.1.1.1

/-- The sharp actual upper-shell charge transfers to the exposed reference
shell after adding only the comparison/row-good complement charge. -/
theorem measureReal_strictProjectionUpperReferenceShell_compl_le_of_chordUpper
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0)
    (expansion : ℝ) {B A W entryH tau highRadius complementRadius rowThreshold : ℝ}
    (hB : 0 ≤ B) (hhighRadius : 0 ≤ highRadius)
    (hcomplementRadius : 0 ≤ complementRadius) {actualUpper upper : ℝ}
    (hupper : 0 ≤ upper)
    (hRadius : actualUpper + (r : ℝ) * |expansion| *
      (complementRadius *
        (B + target.coefficientSum + 2 * highRadius + complementRadius)) ≤ upper) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      ((initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau) ⁻¹'
        initializationPostKickStrictProjectionUpperReferenceShell
          target expansion rowThreshold upper)ᶜ ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostKickStrictProjectionUpperReferenceGoodEvent
          n r M B A W entryH tau highRadius complementRadius rowThreshold)ᶜ +
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
          n r target expansion actualUpper)ᶜ := by
  apply (measureReal_mono (s₂ :=
    (initializationPostKickStrictProjectionUpperReferenceGoodEvent
      n r M B A W entryH tau highRadius complementRadius rowThreshold)ᶜ ∪
    (initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion actualUpper)ᶜ) ?_).trans (measureReal_union_le _ _)
  intro z hz
  by_cases hgood : z ∈ initializationPostKickStrictProjectionUpperReferenceGoodEvent
      n r M B A W entryH tau highRadius complementRadius rowThreshold
  · right
    intro hactual
    exact hz (initializationPostKickStrictProjectionUpperReferenceGoodEvent_mem_shell_of_chordUpper
      target hn expansion hB hhighRadius hcomplementRadius hupper hRadius hgood hactual)
  · exact Or.inl hgood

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

/-- The equal-cell readable dimension needs the actual covariance and chord
bounds, independently of the event used to supply them. -/
theorem strictReferenceCandidate_effectiveDimension_half_le_five_scale_of_geometry
    {n r : ℕ} (hn : n ≠ 0) (hr : 25 ≤ r)
    (target : RealTrigPolynomial) (expansion q qThird Lambda ell : ℝ)
    {eh : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n}
    (hcov : paperOuterRowCovarianceBound
      (decodeInitialization (initializationPostFirstKickStrictFrozenHighSample eh.1 eh.2)).1.outerWeight)
    (hchord : initializationPostFirstKickStrictFrozenHighSample eh.1 eh.2 ∈
      initializationPostFirstKickCompactifiedChordUniformNormUpperEvent n r target expansion
        (3 * Real.sqrt (r : ℝ) * Lambda * ell))
    (hq : 0 < q) (hqThird : 0 < qThird) (hqThird_cube : qThird ^ 3 = q)
    (hLambda : 0 < Lambda) (hell : 1 ≤ ell)
    (hbalance : qThird ≤ Lambda * ell) :
    finiteSourceRidgeEffectiveDimension
      (initializationPostFirstKickStrictReferenceCandidateFeatureMap target
        (etaKick n r expansion) eh.1 eh.2)
      ((q / Lambda) / 2) (by positivity) ≤ 5 * Lambda * ell / qThird := by
  obtain ⟨J, hJ, hmeshWidth, hmeshRank⟩ :=
    exists_readableEffectiveDimensionEqualCellMesh hLambda hell hqThird hbalance
  simpa only [initializationPostFirstKickStrictReferenceCandidateFeatureMap,
    initializationPostFirstKickStrictFrozenHighParameters,
    initializationPostFirstKickReadableEffectiveDimensionParameters] using
    initializationPostFirstKick_readableEffectiveDimension_half_le_five_scale
      hn (by omega) hJ target expansion q qThird Lambda ell
      (initializationPostFirstKickStrictFrozenHighSample eh.1 eh.2)
      hcov hchord hq hqThird hqThird_cube hLambda hell hmeshWidth hmeshRank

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
  have hcov :=
    paperOuterRowCovarianceBound_of_mem_initializationPostKickStrictProjectionUpperReferenceShell
      hr heh hrow
  have hchord := frozenHighSample_mem_chordUniformNormUpper_of_upperEnergyShell
    (by positivity : 0 ≤ 3 * Real.sqrt (r : ℝ) * Lambda * ell) heh.2
  exact strictReferenceCandidate_effectiveDimension_half_le_five_scale_of_geometry
    hn hr target expansion q qThird Lambda ell hcov hchord
    hq hqThird hqThird_cube hLambda hell hbalance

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

/-- The actual comparison shell and the self-bounded projected-row event
have an unconditional failure ledger on the canonical source schedule. -/
theorem eventually_measureReal_strictProjectionUpperReferenceGoodEvent_compl_le
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let B := fullEntryGaussianTrainableThreshold n r q
      let W := fullEntryGaussianOuterThreshold n r q
      let M := generalDeltaStrictTailDegree n r (q / 4) 1 (1 / (n : ℝ) ^ 20)
      let tau := renewalScalePositiveStrictCutoff n r M
      let H := initializationStrictHighFiniteRankGaussianSourceRadius r M W (q / 4)
      let C := (n : ℝ) ^ (-(1 : ℝ) / 10)
      let t := initializationOuterWeightProjectedEnergyNetThreshold n r ((n : ℝ) ^ (-D))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostKickStrictProjectionUpperReferenceGoodEvent
          n r M B B W B tau H C t)ᶜ ≤
        logarithmicTailTolerance n D + (n : ℝ) ^ (-D) := by
  filter_upwards [eventually_measureReal_postKickStrictReference_finiteRank_shell_bounds
      hR hD.le,
    (tendsto_logarithmicHiddenRank_atTop (by linarith : 0 < R)).eventually
      (eventually_gt_atTop 0), eventually_gt_atTop (0 : ℕ)] with n hs hr hn
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 5)
  let B := fullEntryGaussianTrainableThreshold n r q
  let W := fullEntryGaussianOuterThreshold n r q
  let M := generalDeltaStrictTailDegree n r (q / 4) 1 (1 / (n : ℝ) ^ 20)
  let tau := renewalScalePositiveStrictCutoff n r M
  let H := initializationStrictHighFiniteRankGaussianSourceRadius r M W (q / 4)
  let C := (n : ℝ) ^ (-(1 : ℝ) / 10)
  let δ := (n : ℝ) ^ (-D)
  let t := initializationOuterWeightProjectedEnergyNetThreshold n r δ
  let distance := initializationPostKickStrictProjectionChordDistanceGoodEvent
    n r M B B W B tau H C
  let rowBad := initializationOuterWeightUniformProjectedEnergySharpBadEvent n r 0 (2 * t)
  let P : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have hrow : P.real rowBad ≤ δ := by
    dsimp only [rowBad]
    rw [← initializationOuterWeightUniformProjectedEnergySelfBoundBadEvent_eq_sharp]
    exact initializationOuterWeightUniformProjectedEnergySelfBound_badEvent_measureReal_le
      n r hr (by dsimp [δ]; positivity)
  have hsub : (initializationPostKickStrictProjectionUpperReferenceGoodEvent
      n r M B B W B tau H C t)ᶜ ⊆ distanceᶜ ∪ rowBad := by
    intro z hz
    by_cases hdistance : z ∈ distance
    · right
      apply (mem_nonAmplitudeOuterWeightUniformProjectedEnergySharpBadEvent_iff
        z 0 (2 * t)).mp
      by_contra hnot
      exact hz ⟨hdistance, hnot⟩
    · exact Or.inl hdistance
  exact (measureReal_mono hsub).trans
    ((measureReal_union_le _ _).trans (add_le_add hs.2 hrow))

/-- The sharp readable shell keeps the finite-net row event itself, so its
covariance input requires `threshold <= n/(2r)`, not four times that bound. -/
def initializationPostKickFiniteNetUpperReferenceShell
    {n r : ℕ} (target : RealTrigPolynomial) (expansion threshold upper : ℝ) :
    Set (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) :=
  {eh | initializationPostFirstKickStrictFrozenHighSample eh.1 eh.2 ∉
    initializationOuterWeightProjectedEnergyFiniteNetBadEvent n r threshold} ∩
    initializationPostKickStrictProjectionFrozenHighChordUpperEnergyShell target expansion upper

/-- The finite-net/chord exposed shell is Borel measurable. -/
theorem measurableSet_initializationPostKickFiniteNetUpperReferenceShell
    {n r : ℕ} (target : RealTrigPolynomial) (expansion threshold upper : ℝ) :
    MeasurableSet (initializationPostKickFiniteNetUpperReferenceShell
      (n := n) (r := r) target expansion threshold upper) := by
  have hbad : IsClosed (initializationOuterWeightProjectedEnergyFiniteNetBadEvent
      n r threshold) := by
    unfold initializationOuterWeightProjectedEnergyFiniteNetBadEvent
    apply isClosed_iUnion_of_finite
    intro u
    apply isClosed_le continuous_const
    unfold initializationOuterWeightProjectedEnergy
    fun_prop
  apply MeasurableSet.inter
  · exact hbad.measurableSet.compl.preimage
      continuous_initializationPostFirstKickStrictFrozenHighSampleMap.measurable
  · exact (isClosed_initializationPostKickStrictProjectionFrozenHighChordUpperEnergyShell
      target expansion upper).measurableSet

/-- The finite-net shell directly supplies the two genuine readable inputs. -/
theorem initializationPostKickFiniteNetUpperReferenceShell_geometry
    {n r : ℕ} (hr : 25 ≤ r) (target : RealTrigPolynomial)
    (expansion threshold upper : ℝ) (hupper : 0 ≤ upper)
    (hthreshold : threshold ≤ (n : ℝ) / (2 * (r : ℝ)))
    {eh : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n}
    (heh : eh ∈ initializationPostKickFiniteNetUpperReferenceShell
      target expansion threshold upper) :
    paperOuterRowCovarianceBound
        (decodeInitialization (initializationPostFirstKickStrictFrozenHighSample eh.1 eh.2)).1.outerWeight ∧
      initializationPostFirstKickStrictFrozenHighSample eh.1 eh.2 ∈
        initializationPostFirstKickCompactifiedChordUniformNormUpperEvent n r target expansion upper := by
  constructor
  · change paperOuterRowCovarianceBound (fun k i ↦
      initializationPostFirstKickStrictFrozenHighSample eh.1 eh.2 (.outerWeight k i))
    exact paperOuterRowCovarianceBound_of_not_projectedEnergyFiniteNetBadEvent
      hr (initializationPostFirstKickStrictFrozenHighSample eh.1 eh.2) hthreshold heh.1
  · exact frozenHighSample_mem_chordUniformNormUpper_of_upperEnergyShell hupper heh.2

/-- The sharp finite-net shell supplies the local complementary Gaussian
trace at the existing calibrated row threshold. -/
theorem strictReferenceCandidate_complementTrace_half_le_five_scale_on_finiteNetShell
    {n r M : ℕ} (hn : n ≠ 0) (hr : 25 ≤ r)
    (target : RealTrigPolynomial) (expansion tau q qThird Lambda ell threshold : ℝ)
    {eh : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n}
    (heh : eh ∈ initializationPostKickFiniteNetUpperReferenceShell
      target expansion threshold (3 * Real.sqrt (r : ℝ) * Lambda * ell))
    (hthreshold : threshold ≤ (n : ℝ) / (2 * (r : ℝ)))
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
  have hgeometry := initializationPostKickFiniteNetUpperReferenceShell_geometry
    hr target expansion threshold _ (by positivity) hthreshold heh
  exact (finiteSourceStrictComplement_trace_le_effectiveDimension _ eh.1 tau
    (by positivity)).trans
      (strictReferenceCandidate_effectiveDimension_half_le_five_scale_of_geometry
        hn hr target expansion q qThird Lambda ell hgeometry.1 hgeometry.2
        hq hqThird hqThird_cube hLambda hell hbalance)

#print axioms strictReferenceCandidate_effectiveDimension_half_le_five_scale_of_geometry
#print axioms measurableSet_initializationPostKickFiniteNetUpperReferenceShell
#print axioms initializationPostKickFiniteNetUpperReferenceShell_geometry
#print axioms strictReferenceCandidate_complementTrace_half_le_five_scale_on_finiteNetShell

/-- The sharp finite-net exposed shell reuses the old chord-shell charge
and pays only the already calibrated finite-net row charge. -/
theorem measureReal_finiteNetUpperReferenceShell_compl_le_oldShell_add_net
    {n r M : ℕ} (target : RealTrigPolynomial) (expansion tau threshold upper : ℝ) :
    let selector := initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau
    let P : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
    P.real (selector ⁻¹' initializationPostKickFiniteNetUpperReferenceShell
      target expansion threshold upper)ᶜ ≤
      P.real (selector ⁻¹' initializationPostKickStrictProjectionUpperReferenceShell
        target expansion threshold upper)ᶜ +
        P.real (initializationOuterWeightProjectedEnergyFiniteNetBadEvent n r threshold) := by
  dsimp only
  let selector := initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau
  have hsub : (selector ⁻¹' initializationPostKickFiniteNetUpperReferenceShell
      target expansion threshold upper)ᶜ ⊆
      (selector ⁻¹' initializationPostKickStrictProjectionUpperReferenceShell
        target expansion threshold upper)ᶜ ∪
        initializationOuterWeightProjectedEnergyFiniteNetBadEvent n r threshold := by
    intro z hz
    by_cases hold : z ∈ selector ⁻¹' initializationPostKickStrictProjectionUpperReferenceShell
      target expansion threshold upper
    · right
      by_contra hrow
      apply hz
      refine ⟨?_, hold.2⟩
      have henergy (v : Fin r → ℝ) :
          initializationOuterWeightProjectedEnergy n r v
              (initializationPostFirstKickStrictFrozenHighSample (selector z).1 (selector z).2) =
            initializationOuterWeightProjectedEnergy n r v z := by
        rfl
      simpa only [Set.mem_ofPred_eq, Set.mem_iUnion,
        initializationOuterWeightProjectedEnergyFiniteNetBadEvent,
        henergy] using hrow
    · exact Or.inl hold
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

#print axioms measureReal_finiteNetUpperReferenceShell_compl_le_oldShell_add_net

end

end MMNNTrain
