import MMNNTrain.Initialization.Compression.Taylor.InitializationDirectTaylorH10SourceL2ScoreTail
import MMNNTrain.Initialization.SourceOutput.InitializationSourceOutputConditionalTail

/-!
The direct-Taylor `H^10` strict-high source tail.

The native strict cutoff is an orthogonal decomposition of the standardized
amplitude.  Therefore its literal high source field is bounded by the full
source field plus the literal direct-Taylor strict-complement source field.
This supplies the finite union reduction needed to calibrate the high-source
part of the compactified-score condition.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The literal direct-Taylor strict-high source-field upper-tail event. -/
def initializationDirectTaylorH10StrictHighSourceTailEvent
    (n r M : ℕ) (tau radius : ℝ) : Set (InitializationCoordinate n r → ℝ) :=
  {z | radius ≤ ‖sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap
    (nonAmplitudeEnvironmentTuple n r z)
    (initializationDirectTaylorH10StrictEnvironmentHigh n r M tau z).2‖}

/-- The literal direct-Taylor strict-complement source-field upper-tail event. -/
def initializationDirectTaylorH10StrictComplementSourceTailEvent
    (n r M : ℕ) (tau radius : ℝ) : Set (InitializationCoordinate n r → ℝ) :=
  {z | radius ≤ ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
    (nonAmplitudeEnvironmentTuple n r z)
    (initializationDirectTaylorH10StrictComplement n r M tau z)‖}

/-- The direct-Taylor strict-high source field is at most the full initialized
source field plus its direct-Taylor strict-complement source field. -/
theorem norm_sourceInitialAmplitude_directTaylorH10StrictHigh_le_add_complement
    {n r M : ℕ} (tau : ℝ) (z : InitializationCoordinate n r → ℝ) :
    ‖sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationDirectTaylorH10StrictEnvironmentHigh n r M tau z).2‖ ≤
      ‖sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap
          (nonAmplitudeEnvironmentTuple n r z)
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ +
        ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
          (nonAmplitudeEnvironmentTuple n r z)
          (initializationDirectTaylorH10StrictComplement n r M tau z)‖ := by
  let e : NonAmplitudeEnvironment n r := nonAmplitudeEnvironmentTuple n r z
  let xi : InitialAmplitudeEuclideanSpace n :=
    initializationStandardizedOutputAmplitudeEuclideanVector n r z
  let high : InitialAmplitudeEuclideanSpace n :=
    (initializationDirectTaylorH10StrictEnvironmentHigh n r M tau z).2
  let complement : InitialAmplitudeEuclideanSpace n :=
    initializationDirectTaylorH10StrictComplement n r M tau z
  let Lout := sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e
  let Lfull := sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
  have hsplit : high + complement = xi := by
    dsimp only [e, xi, high, complement,
      initializationDirectTaylorH10StrictEnvironmentHigh,
      initializationDirectTaylorH10StrictComplement,
      sourceDirectTaylorH10StrictProjectedAmplitudePair]
    change
      (sourceDirectTaylorH10StrictHighProjectionMatrix e M tau).toEuclideanLin xi +
          (sourceDirectTaylorH10StrictHighComplementMatrix e M tau).toEuclideanLin xi = xi
    exact sourceDirectTaylorH10StrictHighProjection_add_complement_apply e M tau xi
  have hmap : Lout high + Lout complement = Lout xi := by
    rw [← Lout.map_add, hsplit]
  have hsub : Lout high = Lout xi - Lout complement := eq_sub_iff_add_eq.mpr hmap
  have hproj : ‖Lout complement‖ ≤ ‖Lfull complement‖ := by
    change ‖(Lfull complement) none‖ ≤ ‖Lfull complement‖
    exact PiLp.norm_apply_le (Lfull complement) none
  change ‖Lout high‖ ≤ ‖Lout xi‖ + ‖Lfull complement‖
  rw [hsub]
  exact (norm_sub_le _ _).trans (add_le_add_right hproj ‖Lout xi‖)

/-- Exceeding the sum of two source radii on the native strict-high sector
forces a tail in either the full source field or the native complement. -/
theorem initializationDirectTaylorH10StrictHighSourceTailEvent_subset_sourceOutput_union_complement
    {n r M : ℕ} (tau fullRadius complementRadius : ℝ) :
    initializationDirectTaylorH10StrictHighSourceTailEvent n r M tau
      (fullRadius + complementRadius) ⊆
      initializationSourceInitialAmplitudeOutputL2NormTailEvent n r fullRadius ∪
        initializationDirectTaylorH10StrictComplementSourceTailEvent
          n r M tau complementRadius := by
  intro z hz
  by_contra htail
  rw [Set.mem_union] at htail
  rcases not_or.mp htail with ⟨hfullTail, hcomplementTail⟩
  change ¬ fullRadius ≤ sourceInitialAmplitudeOutputL2Norm
    (nonAmplitudeEnvironmentTuple n r z)
    (initializationStandardizedOutputAmplitudeEuclideanVector n r z) at hfullTail
  rw [sourceInitialAmplitudeOutputL2Norm_eq] at hfullTail
  change ¬ complementRadius ≤ ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
    (nonAmplitudeEnvironmentTuple n r z)
    (initializationDirectTaylorH10StrictComplement n r M tau z)‖ at hcomplementTail
  change fullRadius + complementRadius ≤
    ‖sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationDirectTaylorH10StrictEnvironmentHigh n r M tau z).2‖ at hz
  have hfull : ‖sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ < fullRadius :=
    lt_of_not_ge hfullTail
  have hcomplement : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationDirectTaylorH10StrictComplement n r M tau z)‖ < complementRadius :=
    lt_of_not_ge hcomplementTail
  exact (not_lt_of_ge hz)
    ((norm_sourceInitialAmplitude_directTaylorH10StrictHigh_le_add_complement tau z).trans_lt
      (add_lt_add hfull hcomplement))

/-- The direct-Taylor strict-high source tail is bounded by the sum of the
existing full-source and direct-Taylor strict-complement source tails. -/
theorem measure_initializationDirectTaylorH10StrictHighSourceTailEvent_le
    {n r M : ℕ} (tau fullRadius complementRadius : ℝ) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationDirectTaylorH10StrictHighSourceTailEvent n r M tau
        (fullRadius + complementRadius)) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationSourceInitialAmplitudeOutputL2NormTailEvent n r fullRadius) +
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationDirectTaylorH10StrictComplementSourceTailEvent
            n r M tau complementRadius) := by
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationDirectTaylorH10StrictHighSourceTailEvent n r M tau
          (fullRadius + complementRadius)) ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationSourceInitialAmplitudeOutputL2NormTailEvent n r fullRadius ∪
            initializationDirectTaylorH10StrictComplementSourceTailEvent
              n r M tau complementRadius) :=
      measure_mono
        (initializationDirectTaylorH10StrictHighSourceTailEvent_subset_sourceOutput_union_complement
          tau fullRadius complementRadius)
    _ ≤ (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationSourceInitialAmplitudeOutputL2NormTailEvent n r fullRadius) +
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationDirectTaylorH10StrictComplementSourceTailEvent
            n r M tau complementRadius) :=
      measure_union_le _ _

end

end MMNNTrain
