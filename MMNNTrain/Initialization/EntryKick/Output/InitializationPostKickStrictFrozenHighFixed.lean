import MMNNTrain.Initialization.EntryKick.Reference.InitializationPostKickStrictReferenceCandidate
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationNonAmplitudeInvariance
import MMNNTrain.Dynamics.Descent.FirstStepAlgebra
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryEvent
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationStandardizedAmplitudeNormBound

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

/-- Full entry transfers to the frozen-high sample once its exposed
amplitudes satisfy the new amplitude threshold. All other thresholds stay
unchanged because the replacement preserves every non-amplitude coordinate. -/
theorem fullEntryEvent_postFirstKickStrictFrozenHighSample
    {n r : ℕ} {B A Anew W H : ℝ}
    (z : InitializationCoordinate n r → ℝ) (high : InitialAmplitudeEuclideanSpace n)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (hhigh : ∀ k, |(Real.sqrt (n : ℝ))⁻¹ * high k| < Anew) :
    initializationPostFirstKickStrictFrozenHighSample
      (nonAmplitudeEnvironmentTuple n r z) high ∈ fullEntryEvent n r B Anew W H := by
  let frozen := initializationPostFirstKickStrictFrozenHighSample
    (nonAmplitudeEnvironmentTuple n r z) high
  have hagree := initializationAgreesOnNonAmplitudeCoordinates_postFirstKickStrictFrozenHighSample
    z high
  have hnonamp (c : InitializationCoordinate n r)
      (hc : ∀ k, c ≠ .outputAmplitude k) : frozen c = z c := (hagree c hc).symm
  have hweight (k : Fin n) (i : Fin r) : frozen (.outerWeight k i) = z (.outerWeight k i) :=
    hnonamp _ (by intro k h; cases h)
  have hfrequency (j : Fin n) : frozen (.innerFrequency j) = z (.innerFrequency j) :=
    hnonamp _ (by intro k h; cases h)
  have hphase (j : Fin n) : frozen (.innerPhase j) = z (.innerPhase j) :=
    hnonamp _ (by intro k h; cases h)
  have houterBias (k : Fin n) : frozen (.outerBias k) = z (.outerBias k) :=
    hnonamp _ (by intro k h; cases h)
  have hhiddenBias (i : Fin r) : frozen (.hiddenBias i) = z (.hiddenBias i) :=
    hnonamp _ (by intro k h; cases h)
  have hhiddenWeight (i : Fin r) (j : Fin n) :
      frozen (.hiddenWeight i j) = z (.hiddenWeight i j) :=
    hnonamp _ (by intro k h; cases h)
  change frozen ∈ fullEntryEvent n r B Anew W H
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · have houtput := hz.1.1.1
    simp only [outputBlockGoodEvent, outputBlockBadEvent, Set.mem_compl_iff,
      Set.mem_union, not_or] at houtput ⊢
    constructor
    · simpa only [outputBiasAbsTailEvent, Set.mem_ofPred_eq,
        hnonamp .outputBias (by intro k h; cases h)] using houtput.1
    · rw [mem_allOutputAmplitudeAbsTailEvent_iff]
      rintro ⟨k, hk⟩
      have heq : frozen (.outputAmplitude k) = (Real.sqrt (n : ℝ))⁻¹ * high k := rfl
      rw [heq] at hk
      exact (not_le_of_gt (hhigh k)) hk
  · simpa only [outerWeightMatrixGoodEvent, outerWeightMatrixAbsTailEvent,
      outerWeightRowAbsTailEvent, outerWeightAbsTailEvent,
      Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq,
      hweight] using hz.1.1.2
  · simpa only [allUniformFixedBlockEvent, Set.mem_ofPred_eq,
      hfrequency, hphase, houterBias] using hz.1.2
  · simpa only [remainingTrainableAbsTailEvent, outputBiasAbsTailEvent,
      hiddenBiasAbsTailEvent, hiddenWeightAbsTailEvent, Set.mem_compl_iff,
      Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq,
      hnonamp .outputBias (by intro k h; cases h),
      hhiddenBias, hhiddenWeight] using hz.2

#print axioms fullEntryEvent_postFirstKickStrictFrozenHighSample

/-- Orthogonal contraction gives full entry for the concrete strict-high
replacement, at the existing raised amplitude threshold `sqrt n * A + 1`.
There is no extra high-amplitude event or probabilistic premise. -/
theorem fullEntryEvent_actualStrictFrozenHighSample
    {n r M : ℕ} (hn : n ≠ 0) {B A W H : ℝ} (hA : 0 ≤ A)
    (z : InitializationCoordinate n r → ℝ) (tau : ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H) :
    initializationPostFirstKickStrictFrozenHighSample (nonAmplitudeEnvironmentTuple n r z)
      ((sourceActualCompressionStrictHighProjectionMatrix (M := M)
        (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)) ∈
      fullEntryEvent n r B (Real.sqrt (n : ℝ) * A + 1) W H := by
  let e := nonAmplitudeEnvironmentTuple n r z
  let xi := initializationStandardizedOutputAmplitudeEuclideanVector n r z
  let high := (sourceActualCompressionStrictHighProjectionMatrix (M := M) e tau).toEuclideanLin xi
  have htail : z ∉ allOutputAmplitudeAbsTailEvent n r A := by
    intro htail
    exact hz.1.1.1 (Or.inr htail)
  have hxi : ‖xi‖ ≤ (n : ℝ) * A :=
    norm_standardizedAmplitudeEuclidean_le_of_not_mem_allOutputTail z hA htail
  have hhigh : ‖high‖ ≤ ‖xi‖ := by
    let K : Submodule ℝ (InitialAmplitudeEuclideanSpace n) := LinearMap.range
      (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff
        (M := M) e (tau ^ 2)).toEuclideanLin
    let _ : CompleteSpace K := FiniteDimensional.complete ℝ K
    change ‖(sourceActualCompressionStrictHighProjectionMatrix (M := M) e tau).toEuclideanLin xi‖ ≤ _
    rw [sourceActualCompressionStrictHighProjectionMatrix_toEuclideanLin_eq]
    exact K.norm_starProjection_apply_le xi
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnpos
  apply fullEntryEvent_postFirstKickStrictFrozenHighSample z high hz
  intro k
  have hcoordinate : |high k| ≤ ‖high‖ := by
    simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le high k)
  have hk : |high k| ≤ (n : ℝ) * A := hcoordinate.trans (hhigh.trans hxi)
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hsqrt.le)]
  calc
    (Real.sqrt (n : ℝ))⁻¹ * |high k| ≤ (Real.sqrt (n : ℝ))⁻¹ * ((n : ℝ) * A) :=
      mul_le_mul_of_nonneg_left hk (inv_nonneg.mpr hsqrt.le)
    _ = Real.sqrt (n : ℝ) * A := by
      rw [show (n : ℝ) * A = (Real.sqrt (n : ℝ)) ^ 2 * A by
        rw [Real.sq_sqrt hnpos.le]]
      field_simp
    _ < Real.sqrt (n : ℝ) * A + 1 := by linarith

#print axioms fullEntryEvent_actualStrictFrozenHighSample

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
  congr 1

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
