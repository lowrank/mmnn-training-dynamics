import MMNNTrain.Initialization.Reference.InitializationActualStrictHighSourceTail
import MMNNTrain.Initialization.EntryKick.Reference.InitializationFirstKickLowerResidualPL
import MMNNTrain.Initialization.Reference.InitializationTargetProjectionSourceExact
import MMNNTrain.Scaffold.Probability.Conditioning.MeasureRealIntersectionTailLowerBound

/-!
# An absolute source-output tail supplies relative target alignment

On the initialized lower residual shell, an absolute cap on the standardized
source-output norm becomes a relative target-projection bound.  The existing
joint measurability theorem closes the corresponding Markov tail without an
additional measurability premise.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- The lower residual shell together with the complement of the absolute
source-output norm tail. -/
def initializationSourceOutputTargetProjectionRelativeLowerShellEvent
    (target : RealTrigPolynomial) {n r : ℕ}
    (B A W H residualFloor sourceRadius : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  initializationFullEntryResidualL2LowerShellEvent target B A W H residualFloor ∩
    (initializationSourceInitialAmplitudeOutputL2NormTailEvent n r sourceRadius)ᶜ

/-- An absolute source-output cap below `alpha * residualFloor` implies the
exact relative source-output target-projection event on the lower shell. -/
theorem initializationSourceOutputTargetProjectionRelativeLowerShellEvent_subset
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0)
    (B A W H residualFloor sourceRadius alpha : ℝ)
    (halpha : 0 ≤ alpha) (hradius : sourceRadius ≤ alpha * residualFloor) :
    initializationSourceOutputTargetProjectionRelativeLowerShellEvent
        target B A W H residualFloor sourceRadius ⊆
      initialSourceOutputTargetProjectionRelativeEvent
        target (n := n) (r := r) alpha := by
  intro z hz
  have hsource :
      ‖sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap
          (nonAmplitudeEnvironmentTuple n r z)
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ < sourceRadius := by
    rw [← sourceInitialAmplitudeOutputL2Norm_eq]
    exact not_le.mp hz.2
  have hrelative : z ∈ initialTargetProjectionRelativeResidualEvent
      target (n := n) (r := r) alpha := by
    apply target.initial_targetProjection_relativeResidual_of_sourceInitialAmplitudeOutput_le
      hn z alpha
    exact (calc
      ‖sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap
          (nonAmplitudeEnvironmentTuple n r z)
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ < sourceRadius :=
        hsource
      _ ≤ alpha * residualFloor := hradius
      _ ≤ alpha * ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval‖ := mul_le_mul_of_nonneg_left hz.1.2 halpha).le
  rw [target.initialTargetProjectionRelativeResidualEvent_eq_sourceOutputTargetProjectionRelativeEvent
    hn alpha] at hrelative
  exact hrelative

/-- The lower shell and the source-output cap have the expected probability:
the only added charge is the dimension-free quadratic Markov tail. -/
theorem measureReal_initializationSourceOutputTargetProjectionRelativeLowerShellEvent_lower
    (target : RealTrigPolynomial) {n r : ℕ}
    (B A W H residualFloor sourceRadius : ℝ) {failure : ℝ}
    (hn : n ≠ 0) (hsourceRadius : 0 < sourceRadius)
    (hlower :
      1 - failure ≤
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real
          (initializationFullEntryResidualL2LowerShellEvent
            target B A W H residualFloor)) :
    1 - (failure + (1 / 3 : ℝ) / sourceRadius ^ 2) ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationSourceOutputTargetProjectionRelativeLowerShellEvent
          target B A W H residualFloor sourceRadius) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let lowerShell :=
    initializationFullEntryResidualL2LowerShellEvent (n := n) (r := r)
      target B A W H residualFloor
  let sourceTail :=
    initializationSourceInitialAmplitudeOutputL2NormTailEvent n r sourceRadius
  have htail : μ.real sourceTail ≤ (1 / 3 : ℝ) / sourceRadius ^ 2 := by
    simpa only [μ, sourceTail] using
      measureReal_initializationSourceInitialAmplitudeOutputL2NormTailEvent_le
        n r hn measurable_uncurry_sourceInitialAmplitudeOutputL2Norm hsourceRadius
  have hinter := measureReal_inter_compl_lower_of_measure_le μ lowerShell sourceTail
    (by simpa only [μ, lowerShell] using hlower) htail
  calc
    1 - (failure + (1 / 3 : ℝ) / sourceRadius ^ 2) =
        (1 - failure) - (1 / 3 : ℝ) / sourceRadius ^ 2 := by ring
    _ ≤ μ.real (lowerShell ∩ sourceTailᶜ) := hinter
    _ = (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real
        (initializationSourceOutputTargetProjectionRelativeLowerShellEvent
          target B A W H residualFloor sourceRadius) := by
      rfl

/-- A probability lower bound already containing any auxiliary good event can
retain the source-aligned lower shell at the same explicit Markov charge.  This
form is ready for the analytic-net and compactified-chord good events. -/
theorem measureReal_good_inter_sourceOutputTargetProjectionRelativeLowerShellEvent_lower
    (target : RealTrigPolynomial) {n r : ℕ}
    (good : Set (InitializationCoordinate n r → ℝ))
    (B A W H residualFloor sourceRadius : ℝ) {failure : ℝ}
    (hn : n ≠ 0) (hsourceRadius : 0 < sourceRadius)
    (hgoodLower :
      1 - failure ≤
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real
          (good ∩ initializationFullEntryResidualL2LowerShellEvent
            target B A W H residualFloor)) :
    1 - (failure + (1 / 3 : ℝ) / sourceRadius ^ 2) ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (good ∩ initializationSourceOutputTargetProjectionRelativeLowerShellEvent
          target B A W H residualFloor sourceRadius) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let goodLower := good ∩
    initializationFullEntryResidualL2LowerShellEvent (n := n) (r := r)
      target B A W H residualFloor
  let sourceTail :=
    initializationSourceInitialAmplitudeOutputL2NormTailEvent n r sourceRadius
  have htail : μ.real sourceTail ≤ (1 / 3 : ℝ) / sourceRadius ^ 2 := by
    simpa only [μ, sourceTail] using
      measureReal_initializationSourceInitialAmplitudeOutputL2NormTailEvent_le
        n r hn measurable_uncurry_sourceInitialAmplitudeOutputL2Norm hsourceRadius
  have hinter := measureReal_inter_compl_lower_of_measure_le μ goodLower sourceTail
    (by simpa only [μ, goodLower] using hgoodLower) htail
  calc
    1 - (failure + (1 / 3 : ℝ) / sourceRadius ^ 2) =
        (1 - failure) - (1 / 3 : ℝ) / sourceRadius ^ 2 := by ring
    _ ≤ μ.real (goodLower ∩ sourceTailᶜ) := hinter
    _ = (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real
        (good ∩ initializationSourceOutputTargetProjectionRelativeLowerShellEvent
          target B A W H residualFloor sourceRadius) := by
      simp only [μ, goodLower, sourceTail,
        initializationSourceOutputTargetProjectionRelativeLowerShellEvent, inter_assoc]

/-- The auxiliary-good-event form retains that event and upgrades its lower
shell/source-cap component to exact relative source alignment. -/
theorem good_inter_sourceOutputTargetProjectionRelativeLowerShellEvent_subset
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0)
    (good : Set (InitializationCoordinate n r → ℝ))
    (B A W H residualFloor sourceRadius alpha : ℝ)
    (halpha : 0 ≤ alpha) (hradius : sourceRadius ≤ alpha * residualFloor) :
    good ∩ initializationSourceOutputTargetProjectionRelativeLowerShellEvent
        target B A W H residualFloor sourceRadius ⊆
      good ∩ initialSourceOutputTargetProjectionRelativeEvent
        target (n := n) (r := r) alpha := by
  intro z hz
  exact ⟨hz.1,
    target.initializationSourceOutputTargetProjectionRelativeLowerShellEvent_subset
      hn B A W H residualFloor sourceRadius alpha halpha hradius hz.2⟩

end RealTrigPolynomial

end

end MMNNTrain
