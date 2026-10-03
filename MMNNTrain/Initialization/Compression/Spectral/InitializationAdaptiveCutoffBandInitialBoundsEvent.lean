import MMNNTrain.Initialization.Compression.Spectral.InitializationActualCompressionSpectralCutoff
import MMNNTrain.Initialization.Fields.Residual.InitializationResidualOffsetL2Measurable
import MMNNTrain.Initialization.SourceOutput.InitializationSourceHilbertJointMeasurability

/-!
Measurable initial bounds on the exposed lower-cutoff fiber.

The conditional cutoff-band field is conditioned on the non-amplitude
environment together with the lower-cutoff amplitude.  This file names the
three scalar bounds already required by the deterministic Hilbert--Schmidt
estimate and proves their measurability on that exposed space.  The Cauchy
certificate and the row envelope are deliberately separate additions to this
event: neither is an amplitude-independent substitute for these bounds.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The lower-cutoff amplitude has the prescribed Euclidean radius. -/
def initializationAdaptiveCutoffBandLowerRadiusBoundEvent
    (n r : ℕ) (radius : ℝ) :
    Set (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) :=
  {x | ‖x.2‖ ≤ radius}

/-- The strict-high source generated from an exposed lower-cutoff amplitude
has the prescribed `L²` radius. -/
def initializationAdaptiveCutoffBandStrictHighSourceBoundEvent
    (n r M : ℕ) (tau radius : ℝ) :
    Set (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) :=
  {x | ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap x.1
    ((sourceActualCompressionStrictHighProjectionMatrix (M := M) x.1 tau).toEuclideanLin
      x.2)‖ ≤ radius}

/-- The amplitude-free initial residual offset has the prescribed `L²`
radius. -/
def initializationAdaptiveCutoffBandResidualBoundEvent
    (n r : ℕ) (target : ℝ → ℝ) (htarget : Continuous target) (radius : ℝ) :
    Set (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) :=
  {x | ‖initialResidualOffsetL2 x.1 target htarget‖ ≤ radius}

/-- The three scalar bounds common to the cutoff-band Hilbert--Schmidt
estimate.  This is not yet the full good event: the Cauchy and row-envelope
conditions are added only when their separate probability ledger is used. -/
def initializationAdaptiveCutoffBandInitialBoundsEvent
    (n r M : ℕ) (target : ℝ → ℝ) (htarget : Continuous target)
    (tau lowerRadius highRadius residualRadius : ℝ) :
    Set (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) :=
  initializationAdaptiveCutoffBandLowerRadiusBoundEvent n r lowerRadius ∩
    initializationAdaptiveCutoffBandStrictHighSourceBoundEvent n r M tau highRadius ∩
      initializationAdaptiveCutoffBandResidualBoundEvent n r target htarget residualRadius

/-- The strict-high projection of an exposed amplitude is jointly
measurable. -/
theorem measurable_initializationAdaptiveCutoffBandStrictHighAmplitude
    (n r M : ℕ) (tau : ℝ) :
    Measurable (fun x : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      (sourceActualCompressionStrictHighProjectionMatrix (M := M) x.1 tau).toEuclideanLin
        x.2) := by
  have hpair := measurable_sourceActualCompressionStrictProjectedAmplitudePair n r M tau
  simpa only [sourceActualCompressionStrictProjectedAmplitudePair_eq_toEuclideanLin] using
    hpair.fst

/-- The lower-cutoff amplitude-radius event is measurable. -/
theorem measurableSet_initializationAdaptiveCutoffBandLowerRadiusBoundEvent
    (n r : ℕ) (radius : ℝ) :
    MeasurableSet (initializationAdaptiveCutoffBandLowerRadiusBoundEvent n r radius) :=
  measurableSet_le measurable_snd.norm measurable_const

/-- The strict-high source-radius event is measurable on the exposed
lower-cutoff space. -/
theorem measurableSet_initializationAdaptiveCutoffBandStrictHighSourceBoundEvent
    (n r M : ℕ) (tau radius : ℝ) :
    MeasurableSet
      (initializationAdaptiveCutoffBandStrictHighSourceBoundEvent n r M tau radius) :=
  measurableSet_le
    (measurable_uncurry_sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap.comp
      (measurable_fst.prodMk
        (measurable_initializationAdaptiveCutoffBandStrictHighAmplitude n r M tau))).norm
    measurable_const

/-- The residual-radius event is measurable on the exposed lower-cutoff
space. -/
theorem measurableSet_initializationAdaptiveCutoffBandResidualBoundEvent
    (n r : ℕ) (target : ℝ → ℝ) (htarget : Continuous target) (radius : ℝ) :
    MeasurableSet
      (initializationAdaptiveCutoffBandResidualBoundEvent n r target htarget radius) :=
  measurableSet_le
    ((measurable_initialResidualOffsetL2_norm target htarget).comp measurable_fst)
    measurable_const

/-- The three initial bounds form a measurable event on the exposed
lower-cutoff fiber. -/
theorem measurableSet_initializationAdaptiveCutoffBandInitialBoundsEvent
    (n r M : ℕ) (target : ℝ → ℝ) (htarget : Continuous target)
    (tau lowerRadius highRadius residualRadius : ℝ) :
    MeasurableSet (initializationAdaptiveCutoffBandInitialBoundsEvent
      n r M target htarget tau lowerRadius highRadius residualRadius) := by
  unfold initializationAdaptiveCutoffBandInitialBoundsEvent
  exact
    ((measurableSet_initializationAdaptiveCutoffBandLowerRadiusBoundEvent n r lowerRadius).inter
      (measurableSet_initializationAdaptiveCutoffBandStrictHighSourceBoundEvent
        n r M tau highRadius)).inter
      (measurableSet_initializationAdaptiveCutoffBandResidualBoundEvent
        n r target htarget residualRadius)

end

end MMNNTrain
