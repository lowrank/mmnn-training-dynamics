import MMNNTrain.InitializationPostKickStrictReferenceCandidate
import MMNNTrain.InitializationNonAmplitudeInvariance
import MMNNTrain.FirstStepAlgebra

/-!
Fixed-block invariance of the literal frozen-high replacement.

Replacing the initialized output-amplitude block by an exposed strict-high
component changes no fixed coordinate.  This deterministic fact is the exact
alignment needed before the common-fixed-parameter covariance perturbation
estimate can compare the actual and frozen-high one-kick output features.
-/

namespace MMNNTrain

noncomputable section

/-- The literal frozen-high replacement retains every non-amplitude
initialization coordinate of the original sample. -/
theorem initializationAgreesOnNonAmplitudeCoordinates_postFirstKickStrictFrozenHighSample
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ)
    (high : InitialAmplitudeEuclideanSpace n) :
    initializationAgreesOnNonAmplitudeCoordinates z
      (initializationPostFirstKickStrictFrozenHighSample
        (nonAmplitudeEnvironmentTuple n r z) high) := by
  intro c hc
  cases c with
  | outputAmplitude k => exact False.elim (hc k rfl)
  | innerFrequency j => rfl
  | innerPhase j => rfl
  | outerWeight k i => rfl
  | outerBias k => rfl
  | outputBias => rfl
  | hiddenBias i => rfl
  | hiddenWeight i j => rfl

/-- The frozen-high replacement has the exact same decoded fixed parameter
block as the original initialization sample. -/
theorem decodeInitialization_fixed_eq_postFirstKickStrictFrozenHighSample
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ)
    (high : InitialAmplitudeEuclideanSpace n) :
    (decodeInitialization z).1 =
      (decodeInitialization
        (initializationPostFirstKickStrictFrozenHighSample
          (nonAmplitudeEnvironmentTuple n r z) high)).1 :=
  decodeInitialization_fixed_eq_of_agreeOnNonAmplitudeCoordinates _ _
    (initializationAgreesOnNonAmplitudeCoordinates_postFirstKickStrictFrozenHighSample z high)

/-- Before the first update, replacing the amplitude block by its frozen-high
version leaves every hidden-coordinate value unchanged. -/
theorem hiddenCoordinate_decoded_eq_postFirstKickStrictFrozenHighSample
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ)
    (high : InitialAmplitudeEuclideanSpace n) (i : Fin r) (x : ℝ) :
    hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x =
      hiddenCoordinate
        (decodeInitialization
          (initializationPostFirstKickStrictFrozenHighSample
            (nonAmplitudeEnvironmentTuple n r z) high)).1
        (decodeInitialization
          (initializationPostFirstKickStrictFrozenHighSample
            (nonAmplitudeEnvironmentTuple n r z) high)).2 i x := by
  have hfixed :=
    decodeInitialization_fixed_eq_postFirstKickStrictFrozenHighSample z high
  have htrainable :=
    decodeInitialization_nonAmplitudeTrainable_eq_of_agreeOnNonAmplitudeCoordinates _ _
      (initializationAgreesOnNonAmplitudeCoordinates_postFirstKickStrictFrozenHighSample z high)
  rw [hfixed]
  unfold hiddenCoordinate
  rw [htrainable.2.1 i]
  apply Finset.sum_congr rfl
  intro j _
  rw [htrainable.2.2 i j]

/-- If two initial hidden curves agree, their one-kick difference is exactly
the learning-rate multiple of the difference of their hidden gradient scores. -/
theorem hiddenCoordinate_populationGradientStep_sub_eq_of_initial_eq
    {n r : ℕ} (fixed : FixedParameters n r)
    (parameters₀ parameters₁ : TrainableParameters n r) (target : ℝ → ℝ)
    (eta x : ℝ) (i : Fin r)
    (hinitial : hiddenCoordinate fixed parameters₀ i x =
      hiddenCoordinate fixed parameters₁ i x) :
    hiddenCoordinate fixed
        (simultaneousStep parameters₀ (populationGradient fixed parameters₀ target) eta) i x -
      hiddenCoordinate fixed
        (simultaneousStep parameters₁ (populationGradient fixed parameters₁ target) eta) i x =
      -eta *
        (hiddenDirectionalVariation fixed (populationGradient fixed parameters₀ target) i x -
          hiddenDirectionalVariation fixed (populationGradient fixed parameters₁ target) i x) := by
  rw [← parameterPerturb_neg_eq_simultaneousStep,
    ← parameterPerturb_neg_eq_simultaneousStep,
    hiddenCoordinate_parameterPerturb, hiddenCoordinate_parameterPerturb, hinitial]
  ring

/-- The literal actual-minus-frozen-high hidden-coordinate difference after
the first kick is exactly the difference of the two hidden gradient-score
fields.  Thus the remaining covariance comparison needs only this genuine
score-stability estimate, not any further fixed-block approximation. -/
theorem hiddenCoordinate_postFirstKick_sub_postFirstKickStrictFrozenHigh_eq
    (target : RealTrigPolynomial) {n r : ℕ} (eta : ℝ)
    (z : InitializationCoordinate n r → ℝ)
    (high : InitialAmplitudeEuclideanSpace n) (i : Fin r) (x : ℝ) :
    hiddenCoordinate (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
          eta) i x -
      hiddenCoordinate
        (decodeInitialization
          (initializationPostFirstKickStrictFrozenHighSample
            (nonAmplitudeEnvironmentTuple n r z) high)).1
        (initializationPostFirstKickStrictFrozenHighParameters target eta
          (nonAmplitudeEnvironmentTuple n r z) high) i x =
      -eta *
        (hiddenDirectionalVariation (decodeInitialization z).1
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
          i x -
        hiddenDirectionalVariation
          (decodeInitialization
            (initializationPostFirstKickStrictFrozenHighSample
              (nonAmplitudeEnvironmentTuple n r z) high)).1
          (populationGradient
            (decodeInitialization
              (initializationPostFirstKickStrictFrozenHighSample
                (nonAmplitudeEnvironmentTuple n r z) high)).1
            (decodeInitialization
              (initializationPostFirstKickStrictFrozenHighSample
                (nonAmplitudeEnvironmentTuple n r z) high)).2
            target.eval) i x) := by
  let frozen := initializationPostFirstKickStrictFrozenHighSample
    (nonAmplitudeEnvironmentTuple n r z) high
  have hfixed : (decodeInitialization z).1 = (decodeInitialization frozen).1 :=
    decodeInitialization_fixed_eq_postFirstKickStrictFrozenHighSample z high
  have hinitial :
      hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x =
        hiddenCoordinate (decodeInitialization frozen).1 (decodeInitialization frozen).2 i x :=
    hiddenCoordinate_decoded_eq_postFirstKickStrictFrozenHighSample z high i x
  unfold initializationPostFirstKickStrictFrozenHighParameters
  change hiddenCoordinate (decodeInitialization z).1
      (simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
        eta) i x -
      hiddenCoordinate (decodeInitialization frozen).1
        (simultaneousStep (decodeInitialization frozen).2
          (populationGradient (decodeInitialization frozen).1
            (decodeInitialization frozen).2 target.eval) eta) i x = _
  rw [← hfixed] at hinitial ⊢
  exact hiddenCoordinate_populationGradientStep_sub_eq_of_initial_eq _ _ _ _ _ _ _ hinitial

/-- A uniform hidden gradient-score difference transfers directly to the
literal post-kick hidden-coordinate difference with the exact `|eta|` factor. -/
theorem abs_hiddenCoordinate_postFirstKick_sub_postFirstKickStrictFrozenHigh_le
    (target : RealTrigPolynomial) {n r : ℕ} (eta S : ℝ)
    (z : InitializationCoordinate n r → ℝ)
    (high : InitialAmplitudeEuclideanSpace n)
    (hscore : ∀ i x,
      |hiddenDirectionalVariation (decodeInitialization z).1
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
          i x -
        hiddenDirectionalVariation
          (decodeInitialization
            (initializationPostFirstKickStrictFrozenHighSample
              (nonAmplitudeEnvironmentTuple n r z) high)).1
          (populationGradient
            (decodeInitialization
              (initializationPostFirstKickStrictFrozenHighSample
                (nonAmplitudeEnvironmentTuple n r z) high)).1
            (decodeInitialization
              (initializationPostFirstKickStrictFrozenHighSample
                (nonAmplitudeEnvironmentTuple n r z) high)).2
            target.eval) i x| ≤ S)
    (i : Fin r) (x : ℝ) :
    |hiddenCoordinate (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
          eta) i x -
      hiddenCoordinate
        (decodeInitialization
          (initializationPostFirstKickStrictFrozenHighSample
            (nonAmplitudeEnvironmentTuple n r z) high)).1
        (initializationPostFirstKickStrictFrozenHighParameters target eta
          (nonAmplitudeEnvironmentTuple n r z) high) i x| ≤ |eta| * S := by
  rw [hiddenCoordinate_postFirstKick_sub_postFirstKickStrictFrozenHigh_eq,
    abs_mul, abs_neg]
  exact mul_le_mul_of_nonneg_left (hscore i x) (abs_nonneg _)

end

end MMNNTrain
