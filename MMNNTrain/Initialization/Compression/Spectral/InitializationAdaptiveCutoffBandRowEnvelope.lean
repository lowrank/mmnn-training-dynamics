import MMNNTrain.Initialization.Reference.InitializationActualStrictReferenceConditional
import MMNNTrain.Initialization.Compression.Spectral.InitializationAdaptiveCutoffBandInitialBoundsEvent
import MMNNTrain.Initialization.EntryEvent.InitializationBasicEntryEvent
import MMNNTrain.Initialization.EntryKick.Reference.InitializationPostKickStrictReferenceCandidate

/-!
The outer-row envelope on exposed cutoff-band fibers.

Freezing an output-amplitude component does not alter the initialized outer
weights.  Hence the finite row `ℓ¹` envelope needed by the cutoff-band
Hilbert--Schmidt estimate is measurable on the exposed space and is charged
by the ordinary maximum-entry outer-weight tail.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- Every frozen-high outer-weight row has `ℓ¹` norm at most the displayed
radius. -/
def initializationAdaptiveCutoffBandRowEnvelopeEvent
    (n r : ℕ) (radius : ℝ) :
    Set (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) :=
  {x | ∀ k : Fin n, ∑ i,
    |(decodeInitialization
      (initializationPostFirstKickStrictFrozenHighSample x.1 x.2)).1.outerWeight k i| ≤ radius}

private theorem measurable_initializationAdaptiveCutoffBandFrozenHighSample
    {n r : ℕ} :
    Measurable (fun x : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      initializationPostFirstKickStrictFrozenHighSample x.1 x.2) := by
  have hphysical : Measurable (fun x : NonAmplitudeEnvironment n r ×
      InitialAmplitudeEuclideanSpace n ↦
      (Real.sqrt (n : ℝ))⁻¹ • EuclideanSpace.equiv (Fin n) ℝ x.2) := by
    have hscale : Continuous (fun _ : NonAmplitudeEnvironment n r ×
        InitialAmplitudeEuclideanSpace n ↦ (Real.sqrt (n : ℝ))⁻¹) := continuous_const
    have hequivalence : Continuous (fun x : NonAmplitudeEnvironment n r ×
        InitialAmplitudeEuclideanSpace n ↦ EuclideanSpace.equiv (Fin n) ℝ x.2) :=
      (EuclideanSpace.equiv (Fin n) ℝ).continuous.comp continuous_snd
    exact hscale.smul hequivalence |>.measurable
  change Measurable (fun x : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
    nonAmplitudeEnvironmentAmplitudeLift n r x.1
      ((Real.sqrt (n : ℝ))⁻¹ • EuclideanSpace.equiv (Fin n) ℝ x.2))
  exact (measurable_nonAmplitudeEnvironmentAmplitudeLift n r).comp
    (measurable_fst.prodMk hphysical)

private theorem measurable_initializationAdaptiveCutoffBandFrozenOuterWeight
    {n r : ℕ} (k : Fin n) (i : Fin r) :
    Measurable (fun x : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      (decodeInitialization
        (initializationPostFirstKickStrictFrozenHighSample x.1 x.2)).1.outerWeight k i) := by
  change Measurable (fun x : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
    initializationPostFirstKickStrictFrozenHighSample x.1 x.2 (.outerWeight k i))
  exact (measurable_pi_apply (.outerWeight k i)).comp
    measurable_initializationAdaptiveCutoffBandFrozenHighSample

/-- The frozen-high row envelope is measurable on the exposed cutoff-band
space. -/
theorem measurableSet_initializationAdaptiveCutoffBandRowEnvelopeEvent
    (n r : ℕ) (radius : ℝ) :
    MeasurableSet (initializationAdaptiveCutoffBandRowEnvelopeEvent n r radius) := by
  rw [show initializationAdaptiveCutoffBandRowEnvelopeEvent n r radius =
      ⋂ k : Fin n, {x : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n |
        ∑ i, |(decodeInitialization
          (initializationPostFirstKickStrictFrozenHighSample x.1 x.2)).1.outerWeight k i| ≤
          radius} by
        ext x
        simp only [initializationAdaptiveCutoffBandRowEnvelopeEvent, Set.mem_ofPred_eq,
          Set.mem_iInter]]
  apply MeasurableSet.iInter
  intro k
  apply measurableSet_le
  · apply Finset.measurable_sum
    intro i _
    simpa only [Real.norm_eq_abs] using
      (measurable_initializationAdaptiveCutoffBandFrozenOuterWeight k i).norm
  · exact measurable_const

/-- An entrywise outer-weight cap supplies the frozen-high row envelope. -/
theorem mem_initializationAdaptiveCutoffBandRowEnvelopeEvent_of_outerWeight_bound
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (lower : InitialAmplitudeEuclideanSpace n)
    {entryRadius rowRadius : ℝ}
    (hentry : ∀ k : Fin n, ∀ i : Fin r,
      |e ⟨.outerWeight k i, by simp [initializationOutputAmplitudeCoordinates]⟩| ≤ entryRadius)
    (hrowRadius : (r : ℝ) * entryRadius ≤ rowRadius) :
    (e, lower) ∈ initializationAdaptiveCutoffBandRowEnvelopeEvent n r rowRadius := by
  intro k
  change ∑ i, |initializationPostFirstKickStrictFrozenHighSample e lower (.outerWeight k i)| ≤
    rowRadius
  calc
    ∑ i, |initializationPostFirstKickStrictFrozenHighSample e lower (.outerWeight k i)| =
        ∑ i, |e ⟨.outerWeight k i,
          by simp [initializationOutputAmplitudeCoordinates]⟩| := by
      apply Finset.sum_congr rfl
      intro i _
      rfl
    _ ≤ ∑ _i : Fin r, entryRadius := by
      apply Finset.sum_le_sum
      intro i _
      exact hentry k i
    _ = (r : ℝ) * entryRadius := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ rowRadius := hrowRadius

/-- Outside the raw maximum-entry tail, the lower-cutoff exposure satisfies
the corresponding frozen-high row envelope. -/
theorem mem_initializationAdaptiveCutoffBandRowEnvelopeEvent_of_not_outerWeightMatrixAbsTail
    {n r M : ℕ} (sigma : ℝ) (rowRadius entryRadius : ℝ)
    (hrowRadius : (r : ℝ) * entryRadius ≤ rowRadius)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∉ outerWeightMatrixAbsTailEvent n r entryRadius) :
    initializationActualStrictEnvironmentHigh (n := n) (r := r) M sigma z ∈
      initializationAdaptiveCutoffBandRowEnvelopeEvent n r rowRadius := by
  apply mem_initializationAdaptiveCutoffBandRowEnvelopeEvent_of_outerWeight_bound
    (nonAmplitudeEnvironmentTuple n r z)
    (initializationActualStrictEnvironmentHigh (n := n) (r := r) M sigma z).2
    (fun k i ↦ ?_) hrowRadius
  change |z (.outerWeight k i)| ≤ entryRadius
  apply (lt_of_not_ge ?_).le
  intro htail
  apply hz
  exact mem_outerWeightMatrixAbsTailEvent_iff n r entryRadius z |>.mpr ⟨k, i, htail⟩

/-- The exposed row-envelope failure is charged by the raw maximum-entry
outer-weight tail. -/
theorem measure_map_initializationAdaptiveCutoffBandRowEnvelopeEvent_compl_le_outerWeightMatrixTail
    {n r M : ℕ} (sigma rowRadius entryRadius : ℝ)
    (hrowRadius : (r : ℝ) * entryRadius ≤ rowRadius) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M sigma)
      (initializationAdaptiveCutoffBandRowEnvelopeEvent n r rowRadius)ᶜ ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (outerWeightMatrixAbsTailEvent n r entryRadius) := by
  let E := initializationAdaptiveCutoffBandRowEnvelopeEvent n r rowRadius
  have hE : MeasurableSet E :=
    measurableSet_initializationAdaptiveCutoffBandRowEnvelopeEvent n r rowRadius
  rw [Measure.map_apply (measurable_initializationActualStrictEnvironmentHigh n r M sigma)
    hE.compl]
  apply measure_mono
  intro z hz
  by_contra hnotTail
  exact hz (mem_initializationAdaptiveCutoffBandRowEnvelopeEvent_of_not_outerWeightMatrixAbsTail
    sigma rowRadius entryRadius hrowRadius z hnotTail)

/-- The scalar initial bounds together with the frozen-high row envelope. -/
def initializationAdaptiveCutoffBandInitialBoundsRowEvent
    (n r M : ℕ) (target : ℝ → ℝ) (htarget : Continuous target)
    (tau lowerRadius highRadius residualRadius rowRadius : ℝ) :
    Set (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) :=
  initializationAdaptiveCutoffBandInitialBoundsEvent
    n r M target htarget tau lowerRadius highRadius residualRadius ∩
    initializationAdaptiveCutoffBandRowEnvelopeEvent n r rowRadius

/-- The four non-Cauchy cutoff-band bounds form a measurable event. -/
theorem measurableSet_initializationAdaptiveCutoffBandInitialBoundsRowEvent
    (n r M : ℕ) (target : ℝ → ℝ) (htarget : Continuous target)
    (tau lowerRadius highRadius residualRadius rowRadius : ℝ) :
    MeasurableSet (initializationAdaptiveCutoffBandInitialBoundsRowEvent
      n r M target htarget tau lowerRadius highRadius residualRadius rowRadius) :=
  (measurableSet_initializationAdaptiveCutoffBandInitialBoundsEvent
    n r M target htarget tau lowerRadius highRadius residualRadius).inter
    (measurableSet_initializationAdaptiveCutoffBandRowEnvelopeEvent n r rowRadius)

/-- The four non-Cauchy bounds have the elementary two-term failure ledger
obtained by charging the scalar event and row event separately. -/
theorem measure_initializationAdaptiveCutoffBandInitialBoundsRowEvent_compl_le
    {n r M : ℕ} (ν : Measure (NonAmplitudeEnvironment n r ×
      InitialAmplitudeEuclideanSpace n))
    (target : ℝ → ℝ) (htarget : Continuous target)
    (tau lowerRadius highRadius residualRadius rowRadius : ℝ) :
    ν (initializationAdaptiveCutoffBandInitialBoundsRowEvent
      n r M target htarget tau lowerRadius highRadius residualRadius rowRadius)ᶜ ≤
      ν (initializationAdaptiveCutoffBandInitialBoundsEvent
        n r M target htarget tau lowerRadius highRadius residualRadius)ᶜ +
        ν (initializationAdaptiveCutoffBandRowEnvelopeEvent n r rowRadius)ᶜ := by
  apply (measure_mono ?_).trans (measure_union_le _ _)
  intro x hx
  change ¬ (x ∈ initializationAdaptiveCutoffBandInitialBoundsEvent
    n r M target htarget tau lowerRadius highRadius residualRadius ∧
      x ∈ initializationAdaptiveCutoffBandRowEnvelopeEvent n r rowRadius) at hx
  exact not_and_or.mp hx

end

end MMNNTrain
