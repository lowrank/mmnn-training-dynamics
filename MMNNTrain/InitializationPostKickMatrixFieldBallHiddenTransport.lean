import MMNNTrain.InitializationPostKickCombinedFieldGoodEvent
import MMNNTrain.InitializationPostKickAmplitudeSplitMatrixFieldBridge

/-!
# Actual hidden-response transport from the localized matrix-field event

The initialized Gaussian field is only controlled on a declared hidden-site
ball. This adapter uses the actual hidden-curve segment in that ball, then
adds the adaptive output-amplitude perturbation through the directional
fourth-moment estimate. It supplies the exact quadratic premise of the
source-`L²` hidden-response transport theorem.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The localized initialized matrix event and the adaptive-amplitude fourth
moment give a homogeneous quadratic bound along an actual hidden segment. -/
theorem postKick_centerAmplitude_matrixFieldSegment_quadratic_le_of_ballEvent
    {n r : ℕ} (sample : InitializationCoordinate n r → ℝ)
    (center parameters : TrainableParameters n r)
    {radius T H F MΔ : ℝ}
    (hgood : sample ∉ initializationPostKickMatrixFieldBallBadEvent
      n r radius T H)
    (hMΔ : 0 ≤ MΔ)
    (hpath : ∀ x : ℝ, x ∈ Set.Icc (-1 : ℝ) 1 →
      ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 →
        (∑ i, (hiddenCoordinate (decodeInitialization sample).1 center i x +
          t * (hiddenCoordinate (decodeInitialization sample).1 parameters i x -
            hiddenCoordinate (decodeInitialization sample).1 center i x)) ^ 2) ≤
          radius ^ 2)
    (hfourth : ∀ u : Fin r → ℝ,
      (∑ k, (∑ i, u i * (decodeInitialization sample).1.outerWeight k i) ^ 4) ≤
        F * (∑ i, u i ^ 2) ^ 2)
    (hamplitude : F * (∑ k,
      (center.outputAmplitude k - initializationOutputAmplitudeVector n r sample k) ^ 2) ≤
        MΔ ^ 2) :
    ∀ x : ℝ, x ∈ Set.Icc (-1 : ℝ) 1 →
      ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 →
      ∀ u : Fin r → ℝ,
        |rowQuadratic (decodeInitialization sample).1.outerWeight
          (fun k ↦ center.outputAmplitude k *
            Real.sin ((decodeInitialization sample).1.outerBias k +
              ∑ i, (decodeInitialization sample).1.outerWeight k i *
                (hiddenCoordinate (decodeInitialization sample).1 center i x + t *
                  (hiddenCoordinate (decodeInitialization sample).1 parameters i x -
                    hiddenCoordinate (decodeInitialization sample).1 center i x)))) u| ≤
          (T + H + MΔ) * ∑ i, u i ^ 2 := by
  let fixed := (decodeInitialization sample).1
  let A₀ := initializationOutputAmplitudeVector n r sample
  intro x hx t ht u
  let z : Fin r → ℝ := fun i ↦ hiddenCoordinate fixed center i x + t *
    (hiddenCoordinate fixed parameters i x - hiddenCoordinate fixed center i x)
  have hz : ∑ i, z i ^ 2 ≤ radius ^ 2 := by
    simpa only [fixed, z] using hpath x hx t ht
  have hinit := postKickInitializedMatrixField_ball_abs_le_homogeneous
    sample hgood z u hz
  have hperturb :=
    postKickAnchoredMatrixFieldQuadratic_abs_le_of_rowFourth_amplitudeEnergy
      fixed.outerWeight fixed.outerBias
      (fun k ↦ center.outputAmplitude k - A₀ k) F MΔ hMΔ
      hfourth hamplitude z u
  have hsplit := postKickAnchoredMatrixFieldQuadratic_amplitude_split
    fixed.outerWeight fixed.outerBias z u A₀ center.outputAmplitude
  have htri := abs_add_le
    (postKickAnchoredMatrixFieldQuadratic fixed.outerWeight fixed.outerBias z u A₀)
    (postKickAnchoredMatrixFieldQuadratic fixed.outerWeight fixed.outerBias z u
      (fun k ↦ center.outputAmplitude k - A₀ k))
  rw [← hsplit] at htri
  have hrowEq : rowQuadratic fixed.outerWeight
      (fun k ↦ center.outputAmplitude k *
        Real.sin (fixed.outerBias k + ∑ i, fixed.outerWeight k i * z i)) u =
      postKickAnchoredMatrixFieldQuadratic fixed.outerWeight fixed.outerBias z u
        center.outputAmplitude := by
    unfold rowQuadratic postKickAnchoredMatrixFieldQuadratic
    apply Finset.sum_congr rfl
    intro k _
    ring
  change |rowQuadratic fixed.outerWeight
      (fun k ↦ center.outputAmplitude k *
        Real.sin (fixed.outerBias k + ∑ i, fixed.outerWeight k i * z i)) u| ≤ _
  rw [hrowEq]
  nlinarith [hinit, hperturb, htri]

/-- The localized event gives the literal aggregate source-`L²` hidden
response motion once geometric path, projected-row, and adaptive-amplitude
energy bounds are supplied. -/
theorem sum_sq_hiddenBiasFeatureL2_sub_le_of_ballEvent_and_rowFourth
    {n r : ℕ} (sample : InitializationCoordinate n r → ℝ)
    (center parameters : TrainableParameters n r)
    {radius T H R F MΔ E : ℝ}
    (hgood : sample ∉ initializationPostKickMatrixFieldBallBadEvent
      n r radius T H)
    (hR : 0 ≤ R) (hM : 0 ≤ T + H + MΔ) (hE : 0 ≤ E)
    (hrow : ∀ u : Fin r → ℝ,
      (∑ k, (∑ i, u i * (decodeInitialization sample).1.outerWeight k i) ^ 2) ≤
        R * ∑ i, u i ^ 2)
    (hhidden : ∀ x : ℝ, x ∈ Set.Icc (-1 : ℝ) 1 →
      Real.sqrt (∑ i, (hiddenCoordinate (decodeInitialization sample).1 parameters i x -
        hiddenCoordinate (decodeInitialization sample).1 center i x) ^ 2) ≤ E)
    (hpath : ∀ x : ℝ, x ∈ Set.Icc (-1 : ℝ) 1 →
      ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 →
        (∑ i, (hiddenCoordinate (decodeInitialization sample).1 center i x +
          t * (hiddenCoordinate (decodeInitialization sample).1 parameters i x -
            hiddenCoordinate (decodeInitialization sample).1 center i x)) ^ 2) ≤
          radius ^ 2)
    (hMΔ : 0 ≤ MΔ)
    (hfourth : ∀ u : Fin r → ℝ,
      (∑ k, (∑ i, u i * (decodeInitialization sample).1.outerWeight k i) ^ 4) ≤
        F * (∑ i, u i ^ 2) ^ 2)
    (hamplitude : F * (∑ k,
      (center.outputAmplitude k - initializationOutputAmplitudeVector n r sample k) ^ 2) ≤
        MΔ ^ 2) :
    (∑ i, ‖tangentCoordinateFeatureL2 (decodeInitialization sample).1 parameters
        (.hiddenBias i) -
      tangentCoordinateFeatureL2 (decodeInitialization sample).1 center
        (.hiddenBias i)‖ ^ 2) ≤
      (Real.sqrt R * Real.sqrt (∑ k,
        (parameters.outputAmplitude k - center.outputAmplitude k) ^ 2) +
        (T + H + MΔ) * E) ^ 2 := by
  exact sum_sq_hiddenBiasFeatureL2_sub_le_of_projectedRow_and_quadraticMatrixField
    (decodeInitialization sample).1 center parameters R (T + H + MΔ) E
    hR hM hE hrow hhidden
    (postKick_centerAmplitude_matrixFieldSegment_quadratic_le_of_ballEvent
      sample center parameters hgood hMΔ hpath hfourth hamplitude)

#print axioms postKick_centerAmplitude_matrixFieldSegment_quadratic_le_of_ballEvent
#print axioms sum_sq_hiddenBiasFeatureL2_sub_le_of_ballEvent_and_rowFourth

end

end MMNNTrain
