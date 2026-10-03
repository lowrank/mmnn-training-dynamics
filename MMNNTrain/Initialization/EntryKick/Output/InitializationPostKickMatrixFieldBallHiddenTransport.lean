import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickCombinedFieldGoodEvent
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickAmplitudeSplitMatrixFieldBridge
import MMNNTrain.Paper.RegularityBall
import MMNNTrain.Model.Calculus.PopulationLossCandidateTaylor
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickNormalizedKernelTransport
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickProjectedRowAmplitudeTransport

/-!
## Mathematical correspondence

Role: MMNN-specific ball transport estimates.
Mathematical content: A whole-ball field event and row-energy bounds control hidden-block feature
movement and normalized tangent-operator movement.
Lean entry: `initializedPostEntry_kernelMovement_le_of_scheduledRegularityBallEvent`.
Manuscript references (secondary): `prop: kernel perturbation`, `lem: response transport`.
A supporting module is not by itself a proof of the full referenced paper statement.
-/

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

/-- Every affine hidden-curve segment joining the center to a point in a
trainable ball remains within the hidden-site radius implied by the center
energy and the ball radius. -/
theorem hiddenCurve_interpolationEnergy_le_of_trainableBall
    {n r : ℕ} (fixed : FixedParameters n r)
    (center parameters : TrainableParameters n r) {ballRadius centerEnergy : ℝ}
    (hradius : 0 ≤ ballRadius)
    (hcenter : ∀ x : ℝ,
      (∑ i, hiddenCurve fixed center x i ^ 2) ≤ centerEnergy)
    (hball : trainableEuclideanDistance center parameters ≤ ballRadius) :
    ∀ x : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (∑ i, (hiddenCoordinate fixed center i x +
        t * (hiddenCoordinate fixed parameters i x - hiddenCoordinate fixed center i x)) ^ 2) ≤
        2 * centerEnergy + 4 * ((n : ℝ) + 1) * ballRadius ^ 2 := by
  intro x t ht
  let direction : TrainableParameters n r := {
    outputBias := center.outputBias - parameters.outputBias
    outputAmplitude := fun k ↦ center.outputAmplitude k - parameters.outputAmplitude k
    hiddenBias := fun i ↦ center.hiddenBias i - parameters.hiddenBias i
    hiddenWeight := fun i j ↦ center.hiddenWeight i j - parameters.hiddenWeight i j
  }
  let q := trainableCandidateSegment center direction 1 t
  have hfull : trainableEuclideanDistance center
      (simultaneousStep center direction 1) ≤ ballRadius := by
    have hend : simultaneousStep center direction 1 = parameters := by
      cases center with
      | mk c0 ca chb chw =>
        cases parameters with
        | mk p0 pa phb phw =>
          simp [direction, simultaneousStep]
    simpa only [hend] using hball
  have hqball : trainableEuclideanDistance center q ≤ ballRadius := by
    dsimp [q]
    exact trainableEuclideanDistance_candidateSegment_le_of_fullStep
      center direction 1 t ballRadius hradius ht.1 ht.2 hfull
  have hcoordinate (i : Fin r) :
      hiddenCurve fixed q x i = hiddenCoordinate fixed center i x +
        t * (hiddenCoordinate fixed parameters i x - hiddenCoordinate fixed center i x) := by
    change hiddenCoordinate fixed q i x = _
    rw [show q = trainableCandidateSegment center direction 1 t by rfl,
      trainableCandidateSegment_eq_parameterPerturb,
      hiddenCoordinate_parameterPerturb]
    have hvariation : hiddenDirectionalVariation fixed direction i x =
        hiddenCoordinate fixed center i x - hiddenCoordinate fixed parameters i x := by
      simp [hiddenDirectionalVariation, hiddenCoordinate, direction,
        Finset.sum_sub_distrib, sub_mul]
      ring
    rw [hvariation]
    ring
  have hsite := hiddenCurve_trainableBall_energy_le_of_centerEnergy
    fixed center q ballRadius centerEnergy x hradius (hcenter x) hqball
  calc
    _ = ∑ i, hiddenCurve fixed q x i ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← hcoordinate i]
    _ ≤ 2 * centerEnergy + 4 * ((n : ℝ) + 1) * ballRadius ^ 2 := hsite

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

/-- The explicit interpolation-site premise of the localized matrix-field
transport follows from a center site-energy cap and a trainable-ball bound. -/
theorem postKick_centerAmplitude_matrixFieldSegment_quadratic_le_of_ballEvent_and_trainableBall
    {n r : ℕ} (sample : InitializationCoordinate n r → ℝ)
    (center parameters : TrainableParameters n r)
    {centerEnergy ballRadius T H F MΔ : ℝ}
    (hgood : sample ∉ initializationPostKickMatrixFieldBallBadEvent n r
      (Real.sqrt (2 * centerEnergy + 4 * ((n : ℝ) + 1) * ballRadius ^ 2)) T H)
    (hcenter : ∀ x : ℝ,
      (∑ i, hiddenCurve (decodeInitialization sample).1 center x i ^ 2) ≤ centerEnergy)
    (hradius : 0 ≤ ballRadius)
    (hball : trainableEuclideanDistance center parameters ≤ ballRadius)
    (hMΔ : 0 ≤ MΔ)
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
  have hcenterEnergy : 0 ≤ centerEnergy := by
    have hsum : 0 ≤ ∑ i, hiddenCurve (decodeInitialization sample).1 center 0 i ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    exact hsum.trans (hcenter 0)
  have hradicand : 0 ≤ 2 * centerEnergy +
      4 * ((n : ℝ) + 1) * ballRadius ^ 2 := by positivity
  have hpath : ∀ x : ℝ, x ∈ Set.Icc (-1 : ℝ) 1 →
      ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 →
        (∑ i, (hiddenCoordinate (decodeInitialization sample).1 center i x +
          t * (hiddenCoordinate (decodeInitialization sample).1 parameters i x -
            hiddenCoordinate (decodeInitialization sample).1 center i x)) ^ 2) ≤
          (Real.sqrt (2 * centerEnergy + 4 * ((n : ℝ) + 1) * ballRadius ^ 2)) ^ 2 := by
    intro x _ t ht
    calc
      _ ≤ 2 * centerEnergy + 4 * ((n : ℝ) + 1) * ballRadius ^ 2 :=
        hiddenCurve_interpolationEnergy_le_of_trainableBall
          (decodeInitialization sample).1 center parameters hradius hcenter hball x t ht
      _ = (Real.sqrt (2 * centerEnergy +
          4 * ((n : ℝ) + 1) * ballRadius ^ 2)) ^ 2 := by
        rw [Real.sq_sqrt hradicand]
  exact postKick_centerAmplitude_matrixFieldSegment_quadratic_le_of_ballEvent
    sample center parameters hgood hMΔ hpath hfourth hamplitude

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

/-- The localized matrix-field event bounds hidden-bias response energy
between trainable parameters in the stopped ball. Both the hidden-site path
and hidden-coordinate displacement are supplied by the Euclidean ball, so
they are no longer separate analytic inputs. -/
theorem sum_sq_hiddenBiasFeatureL2_sub_le_of_ballEvent_trainableBall
    {n r : ℕ} (sample : InitializationCoordinate n r → ℝ)
    (center parameters : TrainableParameters n r)
    {centerEnergy ballRadius T H R F MΔ : ℝ}
    (hgood : sample ∉ initializationPostKickMatrixFieldBallBadEvent n r
      (Real.sqrt (2 * centerEnergy + 4 * ((n : ℝ) + 1) * ballRadius ^ 2)) T H)
    (hcenter : ∀ x : ℝ,
      (∑ i, hiddenCurve (decodeInitialization sample).1 center x i ^ 2) ≤ centerEnergy)
    (hballRadius : 0 ≤ ballRadius)
    (hball : trainableEuclideanDistance center parameters ≤ ballRadius)
    (hR : 0 ≤ R) (hM : 0 ≤ T + H + MΔ)
    (hrow : ∀ u : Fin r → ℝ,
      (∑ k, (∑ i, u i * (decodeInitialization sample).1.outerWeight k i) ^ 2) ≤
        R * ∑ i, u i ^ 2)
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
        (T + H + MΔ) * Real.sqrt (2 * ((n : ℝ) + 1) * ballRadius ^ 2)) ^ 2 := by
  let fixed := (decodeInitialization sample).1
  let radius := Real.sqrt (2 * centerEnergy + 4 * ((n : ℝ) + 1) * ballRadius ^ 2)
  let E := Real.sqrt (2 * ((n : ℝ) + 1) * ballRadius ^ 2)
  have hcenterEnergy : 0 ≤ centerEnergy := by
    have hsum : 0 ≤ ∑ i, hiddenCurve fixed center 0 i ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    exact hsum.trans (by simpa only [fixed] using hcenter 0)
  have hsiteSq : 0 ≤ 2 * centerEnergy + 4 * ((n : ℝ) + 1) * ballRadius ^ 2 := by
    positivity
  have hpath : ∀ x : ℝ, x ∈ Set.Icc (-1 : ℝ) 1 →
      ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 →
        (∑ i, (hiddenCoordinate fixed center i x +
          t * (hiddenCoordinate fixed parameters i x - hiddenCoordinate fixed center i x)) ^ 2) ≤
          radius ^ 2 := by
    intro x _ t ht
    have henergy := hiddenCurve_interpolationEnergy_le_of_trainableBall
      fixed center parameters hballRadius (by simpa only [fixed] using hcenter) hball x t ht
    dsimp [radius]
    calc
      _ ≤ 2 * centerEnergy + 4 * ((n : ℝ) + 1) * ballRadius ^ 2 := henergy
      _ = (Real.sqrt (2 * centerEnergy +
          4 * ((n : ℝ) + 1) * ballRadius ^ 2)) ^ 2 := by
        rw [Real.sq_sqrt hsiteSq]
  have hhidden : ∀ x : ℝ, x ∈ Set.Icc (-1 : ℝ) 1 →
      Real.sqrt (∑ i, (hiddenCoordinate fixed parameters i x -
        hiddenCoordinate fixed center i x) ^ 2) ≤ E := by
    intro x _
    have hmove := hiddenCurve_trainableBall_increment_sq_le
      fixed center parameters ballRadius x hballRadius hball
    change Real.sqrt (∑ i, (hiddenCurve fixed parameters x i -
      hiddenCurve fixed center x i) ^ 2) ≤ E
    dsimp [E]
    exact Real.sqrt_le_sqrt hmove
  have henergy := sum_sq_hiddenBiasFeatureL2_sub_le_of_ballEvent_and_rowFourth
    sample center parameters hgood hR hM (by positivity) hrow hhidden hpath hMΔ hfourth
      hamplitude
  simpa only [fixed, radius, E] using henergy

/-- The trainable-ball matrix-field estimate lifts to the actual hidden-block
synthesis displacement in normalized source `L²`. -/
theorem norm_tangentHiddenBlockSynthesis_sub_le_of_ballEvent_trainableBall
    {n r : ℕ} (sample : InitializationCoordinate n r → ℝ)
    (center parameters : TrainableParameters n r)
    {centerEnergy ballRadius T H R F MΔ : ℝ}
    (hgood : sample ∉ initializationPostKickMatrixFieldBallBadEvent n r
      (Real.sqrt (2 * centerEnergy + 4 * ((n : ℝ) + 1) * ballRadius ^ 2)) T H)
    (hcenter : ∀ x : ℝ,
      (∑ i, hiddenCurve (decodeInitialization sample).1 center x i ^ 2) ≤ centerEnergy)
    (hballRadius : 0 ≤ ballRadius)
    (hball : trainableEuclideanDistance center parameters ≤ ballRadius)
    (hR : 0 ≤ R) (hM : 0 ≤ T + H + MΔ)
    (hrow : ∀ u : Fin r → ℝ,
      (∑ k, (∑ i, u i * (decodeInitialization sample).1.outerWeight k i) ^ 2) ≤
        R * ∑ i, u i ^ 2)
    (hMΔ : 0 ≤ MΔ)
    (hfourth : ∀ u : Fin r → ℝ,
      (∑ k, (∑ i, u i * (decodeInitialization sample).1.outerWeight k i) ^ 4) ≤
        F * (∑ i, u i ^ 2) ^ 2)
    (hamplitude : F * (∑ k,
      (center.outputAmplitude k - initializationOutputAmplitudeVector n r sample k) ^ 2) ≤
        MΔ ^ 2) :
    ‖tangentHiddenBlockSynthesis (decodeInitialization sample).1 parameters -
      tangentHiddenBlockSynthesis (decodeInitialization sample).1 center‖ ≤
      Real.sqrt ((n : ℝ) + 1) *
        (Real.sqrt R * Real.sqrt (∑ k,
          (parameters.outputAmplitude k - center.outputAmplitude k) ^ 2) +
          (T + H + MΔ) * Real.sqrt (2 * ((n : ℝ) + 1) * ballRadius ^ 2)) := by
  let fixed := (decodeInitialization sample).1
  let B := Real.sqrt R * Real.sqrt (∑ k,
    (parameters.outputAmplitude k - center.outputAmplitude k) ^ 2) +
    (T + H + MΔ) * Real.sqrt (2 * ((n : ℝ) + 1) * ballRadius ^ 2)
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  have henergy := sum_sq_hiddenBiasFeatureL2_sub_le_of_ballEvent_trainableBall
    sample center parameters hgood hcenter hballRadius hball hR hM hrow hMΔ hfourth
      hamplitude
  have henergy' :
      (∑ i,
        ‖tangentCoordinateFeatureL2 fixed parameters (.hiddenBias i) -
          tangentCoordinateFeatureL2 fixed center (.hiddenBias i)‖ ^ 2) ≤ B ^ 2 := by
    simpa only [fixed, B] using henergy
  have hlift := norm_tangentHiddenBlockSynthesis_sub_le_of_hiddenBiasEnergy
    fixed center parameters
  calc
    _ ≤ Real.sqrt (((n : ℝ) + 1) *
        ∑ i,
          ‖tangentCoordinateFeatureL2 fixed parameters (.hiddenBias i) -
            tangentCoordinateFeatureL2 fixed center (.hiddenBias i)‖ ^ 2) := hlift
    _ = Real.sqrt ((n : ℝ) + 1) * Real.sqrt (∑ i,
          ‖tangentCoordinateFeatureL2 fixed parameters (.hiddenBias i) -
            tangentCoordinateFeatureL2 fixed center (.hiddenBias i)‖ ^ 2) := by
      rw [Real.sqrt_mul (by positivity)]
    _ ≤ Real.sqrt ((n : ℝ) + 1) * Real.sqrt (B ^ 2) := by
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt henergy')
        (Real.sqrt_nonneg _)
    _ = Real.sqrt ((n : ℝ) + 1) * B := by
      rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hB]
    _ = _ := rfl

/-- Conditional paper-scale kernel perturbation derived from the actual
first-field and matrix-field ball events. The amplitude and hidden synthesis
bounds are instantiated from their concrete feature columns, rather than
left as six independent operator hypotheses. -/
theorem norm_normalizedL2TangentOperator_sub_le_of_firstAndMatrixFieldBallEvents
    {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (sample : InitializationCoordinate n r → ℝ)
    (center parameters : TrainableParameters n r)
    {centerEnergy ballRadius siteRadius Tfirst Tmatrix H R F MΔ Q : ℝ}
    (hballRadius : 0 ≤ ballRadius)
    (hcenter : ∀ x : ℝ,
      (∑ i, hiddenCurve (decodeInitialization sample).1 center x i ^ 2) ≤ centerEnergy)
    (hfirst : sample ∉ initializationPostKickFirstFieldBallBadEvent
      n r siteRadius Tfirst H)
    (hmatrix : sample ∉ initializationPostKickMatrixFieldBallBadEvent n r
      (Real.sqrt (2 * centerEnergy + 4 * ((n : ℝ) + 1) * ballRadius ^ 2)) Tmatrix H)
    (hball : trainableEuclideanDistance center parameters ≤ ballRadius)
    (hC : 0 ≤ Tfirst + H) (hR : 0 ≤ R)
    (hrow : ∀ u : Fin r → ℝ,
      (∑ k, (∑ i, u i * (decodeInitialization sample).1.outerWeight k i) ^ 2) ≤
        R * ∑ i, u i ^ 2)
    (hrowCalibration : R * ((n : ℝ) + 1) ≤ 4 * (n : ℝ) ^ 2 / (r : ℝ))
    (hsite : ∀ p, trainableEuclideanDistance center p ≤ ballRadius →
      ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        (∑ i, hiddenCurve (decodeInitialization sample).1 p x i ^ 2) ≤ siteRadius ^ 2)
    (hamplitudeQ : ∀ p, trainableEuclideanDistance center p ≤ ballRadius →
      (∑ k, (p.outputAmplitude k -
        initializationOutputAmplitudeVector n r sample k) ^ 2) ≤ Q)
    (hM : 0 ≤ Tmatrix + H + MΔ) (hMΔ : 0 ≤ MΔ)
    (hfourth : ∀ u : Fin r → ℝ,
      (∑ k, (∑ i, u i * (decodeInitialization sample).1.outerWeight k i) ^ 4) ≤
        F * (∑ i, u i ^ 2) ^ 2)
    (hamplitude : F * (∑ k,
      (center.outputAmplitude k - initializationOutputAmplitudeVector n r sample k) ^ 2) ≤
        MΔ ^ 2) :
    let d := 2 * Real.sqrt ((n : ℝ) / (r : ℝ)) * ballRadius
    let L := Real.sqrt (2 * ((Tfirst + H) ^ 2 + R * Q))
    let u := Real.sqrt R * Real.sqrt (∑ k,
      (parameters.outputAmplitude k - center.outputAmplitude k) ^ 2) +
      (Tmatrix + H + MΔ) * Real.sqrt (2 * ((n : ℝ) + 1) * ballRadius ^ 2)
    ‖normalizedL2TangentOperator (decodeInitialization sample).1 parameters -
      normalizedL2TangentOperator (decodeInitialization sample).1 center‖ ≤
        8 * d + 4 * u * (2 * L + u) := by
  dsimp only
  let s := Real.sqrt (n : ℝ)
  let d := 2 * Real.sqrt ((n : ℝ) / (r : ℝ)) * ballRadius
  let L := Real.sqrt (2 * ((Tfirst + H) ^ 2 + R * Q))
  let u := Real.sqrt R * Real.sqrt (∑ k,
    (parameters.outputAmplitude k - center.outputAmplitude k) ^ 2) +
    (Tmatrix + H + MΔ) * Real.sqrt (2 * ((n : ℝ) + 1) * ballRadius ^ 2)
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast hn
  have hrReal : 0 < (r : ℝ) := by exact_mod_cast hr
  have hnOne : (1 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hn))
  have hsNonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hsSq : s ^ 2 = (n : ℝ) := by
    dsimp [s]
    exact Real.sq_sqrt hnReal.le
  have hsize : Real.sqrt ((n : ℝ) + 1) ≤ 2 * s := by
    have hsq : (Real.sqrt ((n : ℝ) + 1)) ^ 2 ≤ (2 * s) ^ 2 := by
      rw [Real.sq_sqrt (by positivity), show (2 * s) ^ 2 = 4 * (n : ℝ) by
        rw [mul_pow, hsSq]
        norm_num]
      nlinarith
    exact (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).1 hsq
  have hd : 0 ≤ d := by positivity
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  have hu : 0 ≤ u := by
    dsimp [u]
    positivity
  have hcenterBall : trainableEuclideanDistance center center ≤ ballRadius := by
    rw [trainableEuclideanDistance]
    exact (dist_self _).le.trans hballRadius
  have hA : ‖tangentAmplitudeBlockSynthesis (decodeInitialization sample).1 parameters‖ ≤
      2 * s := by
    have h := norm_tangentAmplitudeBlockSynthesis_le_sqrt_width
      (decodeInitialization sample).1 parameters
    dsimp [s]
    nlinarith [h, Real.sqrt_nonneg (n : ℝ)]
  have hA₁ : ‖tangentAmplitudeBlockSynthesis (decodeInitialization sample).1 center‖ ≤
      2 * s := by
    have h := norm_tangentAmplitudeBlockSynthesis_le_sqrt_width
      (decodeInitialization sample).1 center
    dsimp [s]
    nlinarith [h, Real.sqrt_nonneg (n : ℝ)]
  have hEamp : 0 ≤ Real.sqrt ((n : ℝ) + 1) * ballRadius :=
    mul_nonneg (Real.sqrt_nonneg _) hballRadius
  have hEampSq : (Real.sqrt ((n : ℝ) + 1) * ballRadius) ^ 2 =
      ((n : ℝ) + 1) * ballRadius ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hhiddenAmp : ∀ x : ℝ,
      (∑ i, (hiddenCoordinate (decodeInitialization sample).1 parameters i x -
        hiddenCoordinate (decodeInitialization sample).1 center i x) ^ 2) ≤
          (Real.sqrt ((n : ℝ) + 1) * ballRadius) ^ 2 := by
    intro x
    calc
      _ ≤ ((n : ℝ) + 1) * trainableDistanceSq center parameters :=
        sum_sq_hiddenCoordinate_displacement_le_succ_mul_trainableDistanceSq
          (decodeInitialization sample).1 center parameters x
      _ ≤ ((n : ℝ) + 1) * ballRadius ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hdist : Real.sqrt (trainableDistanceSq center parameters) ≤ ballRadius := by
          simpa [trainableEuclideanDistance_eq_sqrt_trainableDistanceSq] using hball
        calc
          trainableDistanceSq center parameters =
              Real.sqrt (trainableDistanceSq center parameters) ^ 2 :=
            (Real.sq_sqrt (trainableDistanceSq_nonneg center parameters)).symm
          _ ≤ ballRadius ^ 2 := (sq_le_sq₀ (Real.sqrt_nonneg _) hballRadius).mpr hdist
      _ = _ := hEampSq.symm
  have hAmpBudget : R * (Real.sqrt ((n : ℝ) + 1) * ballRadius) ^ 2 ≤
      (n : ℝ) * d ^ 2 := by
    dsimp [d]
    rw [hEampSq]
    calc
      R * (((n : ℝ) + 1) * ballRadius ^ 2) =
          (R * ((n : ℝ) + 1)) * ballRadius ^ 2 := by ring
      _ ≤ (4 * (n : ℝ) ^ 2 / (r : ℝ)) * ballRadius ^ 2 :=
        mul_le_mul_of_nonneg_right hrowCalibration (sq_nonneg ballRadius)
      _ = (n : ℝ) *
          (2 * Real.sqrt ((n : ℝ) / (r : ℝ)) * ballRadius) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
        field_simp [ne_of_gt hrReal]
        ring
  have hAmplitudeScale (p : TrainableParameters n r) :
      tangentAmplitudeBlockSynthesis (decodeInitialization sample).1 p =
        Real.sqrt (n : ℝ) • normalizedOutputFeatureEuclideanSynthesis
          (decodeInitialization sample).1 p := by
    apply ContinuousLinearMap.ext
    intro ξ
    change (∑ k, (EuclideanSpace.equiv (Fin n) ℝ ξ) k •
        tangentCoordinateFeatureL2 (decodeInitialization sample).1 p (.outputAmplitude k)) =
      Real.sqrt (n : ℝ) • normalizedOutputFeatureEuclideanSynthesis
        (decodeInitialization sample).1 p ξ
    rw [normalizedOutputFeatureEuclideanSynthesis_apply, smul_smul,
      mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.2 hnReal)), one_smul,
      outerFeatureSynthesis]
    apply Finset.sum_congr rfl
    intro k _
    rw [outerFeatureL2_eq_tangentCoordinateFeatureL2_outputAmplitude]
  have hnormalizedAmplitude :=
    norm_sub_normalizedOutputFeatureEuclideanSynthesis_le_of_projectedRowEnergy
      (Nat.ne_of_gt hn) (decodeInitialization sample).1 center parameters R
      (Real.sqrt ((n : ℝ) + 1) * ballRadius) d hd hR hrow hhiddenAmp hAmpBudget
  have hAdiff :
      ‖tangentAmplitudeBlockSynthesis (decodeInitialization sample).1 parameters -
        tangentAmplitudeBlockSynthesis (decodeInitialization sample).1 center‖ ≤ 2 * s * d := by
    rw [hAmplitudeScale parameters, hAmplitudeScale center, ← smul_sub, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg hsNonneg]
    calc
      Real.sqrt (n : ℝ) *
          ‖normalizedOutputFeatureEuclideanSynthesis (decodeInitialization sample).1 parameters -
            normalizedOutputFeatureEuclideanSynthesis (decodeInitialization sample).1 center‖ ≤
        Real.sqrt (n : ℝ) * (2 * Real.sqrt ((n : ℝ) / (r : ℝ)) * ballRadius) :=
          mul_le_mul_of_nonneg_left hnormalizedAmplitude (Real.sqrt_nonneg _)
      _ ≤ 2 * Real.sqrt (n : ℝ) *
          (2 * Real.sqrt ((n : ℝ) / (r : ℝ)) * ballRadius) := by
            have hnonneg : 0 ≤ 2 * Real.sqrt ((n : ℝ) / (r : ℝ)) * ballRadius := by
              positivity
            have hsroot : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
            nlinarith
      _ = 2 * s * d := by dsimp [s, d]
  have hHbase := hiddenBlockSynthesis_norm_le_on_trainableBall_of_firstFieldEvent
    sample center ballRadius siteRadius Tfirst H R Q hfirst hC hR hrow hsite hamplitudeQ
  have hHpoint := hHbase parameters hball
  have hH : ‖tangentHiddenBlockSynthesis (decodeInitialization sample).1 parameters‖ ≤
      2 * s * (L + u) := by
    have h := hHpoint
    calc
      _ ≤ Real.sqrt ((n : ℝ) + 1) * L := h
      _ ≤ 2 * s * L := mul_le_mul_of_nonneg_right hsize hL
      _ ≤ 2 * s * (L + u) := by
        have hs2 : 0 ≤ 2 * s := by positivity
        nlinarith [mul_nonneg hs2 hu]
  have hH₁base := hiddenBlockSynthesis_norm_le_on_trainableBall_of_firstFieldEvent
    sample center ballRadius siteRadius Tfirst H R Q hfirst hC hR hrow hsite hamplitudeQ
  have hH₁point := hH₁base center hcenterBall
  have hH₁ : ‖tangentHiddenBlockSynthesis (decodeInitialization sample).1 center‖ ≤
      2 * s * L := by
    have h := hH₁point
    calc
      _ ≤ Real.sqrt ((n : ℝ) + 1) * L := h
      _ ≤ 2 * s * L := mul_le_mul_of_nonneg_right hsize hL
  have hHdiffBase := norm_tangentHiddenBlockSynthesis_sub_le_of_ballEvent_trainableBall
    sample center parameters hmatrix hcenter hballRadius hball hR hM hrow hMΔ hfourth
    hamplitude
  have hHdiff :
      ‖tangentHiddenBlockSynthesis (decodeInitialization sample).1 parameters -
        tangentHiddenBlockSynthesis (decodeInitialization sample).1 center‖ ≤ 2 * s * u := by
    have h := hHdiffBase
    calc
      _ ≤ Real.sqrt ((n : ℝ) + 1) * u := h
      _ ≤ 2 * s * u := mul_le_mul_of_nonneg_right hsize hu
  exact norm_normalizedL2TangentOperator_sub_le_of_actual_synthesis_bounds
    hn s d u L hsNonneg hsSq (by exact hd) hu hL (decodeInitialization sample).1
    parameters center hA hA₁ hAdiff hH hH₁ hHdiff

/-- The scheduled regularity-ball event gives the paper-scale kernel motion
around the actual first post-entry iterate.  The field radii, projected-row
cap, row-fourth cap, and center/site/amplitude bounds are instantiated from
the scheduled event and full-entry core; only the explicit scalar schedule
caps in the hypotheses remain. -/
theorem initializedPostEntry_kernelMovement_le_of_scheduledRegularityBallEvent_of_centerAmplitudeEnergy_of_netGoodEvent
    (target : RealTrigPolynomial) {n d L netN : ℕ} (rankScale D : ℝ)
    (B A W H coreRadius step epsilonNet scoreRadius
      etaKick etaInfinity ballRadius centerAmplitudeEnergy : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH0 : 0 ≤ H)
    (hetaKick : 0 ≤ etaKick) (hballRadius : 0 ≤ ballRadius)
    (hn : 40 ≤ n)
    (hBcap : B ≤ 2) (hAcap : A ≤ 2) (hWcap : W ≤ 2)
    (hHcap : H ≤ 2)
    (hrank : (logarithmicHiddenRank rankScale n : ℝ) ≤ 2 * (n : ℝ))
    (htarget : target.coefficientSum ≤ (n : ℝ)) (hetaKickCap : etaKick ≤ 1)
    (hballRadiusCap : ballRadius ≤ (n : ℝ))
    (sample : InitializationCoordinate n (logarithmicHiddenRank rankScale n) → ℝ)
    (hnet : sample ∈ initializationPostKickAnalyticCurveNetGoodEvent
      n (logarithmicHiddenRank rankScale n) d L netN B A W H coreRadius step epsilonNet)
    (hgood : sample ∈ initializationPostKickRegularityBallScheduledGoodEvent
      rankScale D n)
    (hcenterAmplitude :
      (∑ k, (((initializedPopulationGradientRun target etaKick etaInfinity sample).postEntryTrajectory
        0).outputAmplitude k -
        initializationOutputAmplitudeVector n (logarithmicHiddenRank rankScale n) sample k) ^ 2) ≤
          centerAmplitudeEnergy) :
    let r := logarithmicHiddenRank rankScale n
    let rowCap := 2 * (n : ℝ) / (r : ℝ)
    let fourthCap := 2 * (n : ℝ) / (r : ℝ) ^ 2
    let amplitudeCap := 2 * ballRadius ^ 2 + 2 * centerAmplitudeEnergy
    let amplitudeKickCap := Real.sqrt (fourthCap * centerAmplitudeEnergy)
    let Tfirst := postKickFirstFieldGaussianGridThreshold n D
    let Tmatrix := postKickMatrixFieldGaussianGridThreshold n r D
    let Hfield := 1 / (n : ℝ)
    let dρ := 2 * Real.sqrt ((n : ℝ) / (r : ℝ)) * ballRadius
    let Lρ := Real.sqrt (2 * ((Tfirst + Hfield) ^ 2 + rowCap * amplitudeCap))
    let uρ := fun parameters : TrainableParameters n r ↦
      Real.sqrt rowCap * Real.sqrt (∑ k,
        (parameters.outputAmplitude k -
          ((initializedPopulationGradientRun target etaKick etaInfinity sample).postEntryTrajectory
            0).outputAmplitude k) ^ 2) +
        (Tmatrix + Hfield + amplitudeKickCap) *
          Real.sqrt (2 * ((n : ℝ) + 1) * ballRadius ^ 2)
    ∀ parameters,
      trainableEuclideanDistance
        ((initializedPopulationGradientRun target etaKick etaInfinity sample).postEntryTrajectory
          0) parameters ≤ ballRadius →
      ‖normalizedL2TangentOperator (decodeInitialization sample).1 parameters -
        normalizedL2TangentOperator (decodeInitialization sample).1
          ((initializedPopulationGradientRun target etaKick etaInfinity sample).postEntryTrajectory 0)‖ ≤
        8 * dρ + 4 * uρ parameters * (2 * Lρ + uρ parameters) := by
  dsimp only
  intro parameters hparameters
  classical
  let r := logarithmicHiddenRank rankScale n
  let fixed := (decodeInitialization sample).1
  let initial := (decodeInitialization sample).2
  let center :=
    (initializedPopulationGradientRun target etaKick etaInfinity sample).postEntryTrajectory 0
  let kickRadius := etaKick *
    Real.sqrt (fullEntryGradientNormSqCap target n r B A W)
  let centerSiteRadius := initializedPostEntryCenterHiddenSiteRadius n r H kickRadius
  let centerEnergy := centerSiteRadius ^ 2
  let siteRadius := initializedPostEntryBallHiddenSiteRadius n r H kickRadius ballRadius
  let rowCap := 2 * (n : ℝ) / (r : ℝ)
  let fourthCap := 2 * (n : ℝ) / (r : ℝ) ^ 2
  let amplitudeCap := 2 * ballRadius ^ 2 + 2 * centerAmplitudeEnergy
  let amplitudeKickCap := Real.sqrt (fourthCap * centerAmplitudeEnergy)
  let Tfirst := postKickFirstFieldGaussianGridThreshold n D
  let Tmatrix := postKickMatrixFieldGaussianGridThreshold n r D
  let Hfield := 1 / (n : ℝ)
  let dρ := 2 * Real.sqrt ((n : ℝ) / (r : ℝ)) * ballRadius
  let Lρ := Real.sqrt (2 * ((Tfirst + Hfield) ^ 2 + rowCap * amplitudeCap))
  have hnReal : 0 < (n : ℝ) := by
    exact_mod_cast (show 0 < n by omega)
  have hnOne : 1 ≤ (n : ℝ) := by
    exact_mod_cast (show 1 ≤ n by omega)
  have hr : 0 < r := by
    have hnreal40 : (40 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    unfold r logarithmicHiddenRank
    exact Nat.ceil_pos.2 (Real.rpow_pos_of_pos hlog rankScale)
  have hrReal : 0 < (r : ℝ) := by exact_mod_cast hr
  have hfullGood : sample ∈ fullEntryEvent n r B A W H :=
    (mem_initializationPostKickAnalyticCurveNetGoodEvent hnet).1
  have hkicked := fullEntryEvent_trainableEuclideanDistance_initial_to_postEntry_zero_le
    target B A W H etaKick etaInfinity hB hA hW hetaKick sample hfullGood
  have hkicked' : trainableEuclideanDistance initial center ≤ kickRadius := by
    simpa only [initial, center, kickRadius, r] using hkicked
  have hkickedNonneg : 0 ≤ kickRadius := by
    dsimp [kickRadius]
    exact mul_nonneg hetaKick (Real.sqrt_nonneg _)
  have hcenterSq : 0 ≤ 2 * (r : ℝ) * (((n : ℝ) + 1) * H) ^ 2 +
      4 * ((n : ℝ) + 1) * kickRadius ^ 2 := by
    positivity
  have hcenter : ∀ x : ℝ,
      (∑ i, hiddenCurve fixed center x i ^ 2) ≤ centerEnergy := by
    intro x
    have hinitial := fullEntryEvent_sum_sq_decoded_hiddenCoordinate_le
      B A W H sample hfullGood x
    have hinitial' :
        (∑ i, hiddenCurve fixed initial x i ^ 2) ≤
          (r : ℝ) * (((n : ℝ) + 1) * H) ^ 2 := by
      simpa only [hiddenCurve, fixed, initial] using hinitial
    have hmove := hiddenCurve_trainableBall_increment_sq_le
      fixed initial center kickRadius x hkickedNonneg hkicked'
    have hpoint (i : Fin r) :
        hiddenCurve fixed center x i ^ 2 ≤
          2 * hiddenCurve fixed initial x i ^ 2 +
            2 * (hiddenCurve fixed center x i - hiddenCurve fixed initial x i) ^ 2 := by
      have heq : hiddenCurve fixed center x i = hiddenCurve fixed initial x i +
          (hiddenCurve fixed center x i - hiddenCurve fixed initial x i) := by ring
      rw [heq]
      nlinarith [sq_nonneg (hiddenCurve fixed initial x i -
        (hiddenCurve fixed center x i - hiddenCurve fixed initial x i))]
    have hsum :
        (∑ i, hiddenCurve fixed center x i ^ 2) ≤
          2 * (∑ i, hiddenCurve fixed initial x i ^ 2) +
            2 * (∑ i, (hiddenCurve fixed center x i - hiddenCurve fixed initial x i) ^ 2) := by
      calc
        _ ≤ ∑ i, (2 * hiddenCurve fixed initial x i ^ 2 +
            2 * (hiddenCurve fixed center x i - hiddenCurve fixed initial x i) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hpoint i
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    calc
      _ ≤ 2 * ((r : ℝ) * (((n : ℝ) + 1) * H) ^ 2) +
          2 * (2 * ((n : ℝ) + 1) * kickRadius ^ 2) := by
        exact hsum.trans (add_le_add
          (mul_le_mul_of_nonneg_left hinitial' (by norm_num))
          (mul_le_mul_of_nonneg_left hmove (by norm_num)))
      _ = centerEnergy := by
        dsimp [centerEnergy, centerSiteRadius]
        rw [initializedPostEntryCenterHiddenSiteRadius, Real.sq_sqrt hcenterSq]
        ring
  have hcenterAmplitudeEnergyNonneg : 0 ≤ centerAmplitudeEnergy := by
    have hsum : 0 ≤ ∑ k, (center.outputAmplitude k -
        initializationOutputAmplitudeVector n r sample k) ^ 2 :=
      Finset.sum_nonneg fun k _ ↦ sq_nonneg _
    have hcenterAmplitude' :
        (∑ k, (center.outputAmplitude k -
          initializationOutputAmplitudeVector n r sample k) ^ 2) ≤ centerAmplitudeEnergy := by
      simpa only [center, r] using hcenterAmplitude
    linarith
  have hfourthNonneg : 0 ≤ fourthCap := by
    dsimp [fourthCap]
    positivity
  have hkickRoot := sqrt_fullEntryGradientNormSqCap_le_pow_four_of_caps
    target hn B A W hB hBcap hA hAcap hW hWcap hrank htarget
  have hkickCap : kickRadius ≤ (n : ℝ) ^ 4 := by
    dsimp [kickRadius]
    calc
      _ ≤ 1 * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) :=
        mul_le_mul_of_nonneg_right hetaKickCap (Real.sqrt_nonneg _)
      _ ≤ (n : ℝ) ^ 4 := by simpa [r] using hkickRoot
  have hHfield0 : 0 ≤ Hfield := by
    dsimp [Hfield]
    positivity
  have hHfieldCap : Hfield ≤ 2 := by
    dsimp [Hfield]
    apply (div_le_iff₀ hnReal).2
    nlinarith [hnOne]
  have hsiteRadiusCap := initializedPostEntryBallHiddenSiteRadius_le_two_mul_pow_five_of_kickCap
    hn H kickRadius ballRadius hH0 hHcap hrank hkickedNonneg
    hkickCap hballRadius hballRadiusCap
  have hrow : ∀ u : Fin r → ℝ,
      (∑ k, (∑ i, u i * fixed.outerWeight k i) ^ 2) ≤ rowCap * ∑ i, u i ^ 2 := by
    simpa only [r, rowCap, fixed] using
      initializationPostKickRegularityBallScheduledGoodEvent_projectedRowEnergy hgood hr
  have hfourth : ∀ u : Fin r → ℝ,
      (∑ k, (∑ i, u i * fixed.outerWeight k i) ^ 4) ≤
        fourthCap * (∑ i, u i ^ 2) ^ 2 := by
    have hrowEvent := (initializationPostKickRegularityBallScheduledGoodEvent_elim hgood).2
    have h := (initializationOuterRowFourthConcreteGoodEvent_bounds sample hrowEvent).2
    simpa only [r, fourthCap, fixed] using h
  have hrowCalibration : rowCap * ((n : ℝ) + 1) ≤ 4 * (n : ℝ) ^ 2 / (r : ℝ) := by
    have hbase : 2 * (n : ℝ) * ((n : ℝ) + 1) ≤ 4 * (n : ℝ) ^ 2 := by
      nlinarith [hnOne]
    calc
      rowCap * ((n : ℝ) + 1) =
          (2 * (n : ℝ) * ((n : ℝ) + 1)) / (r : ℝ) := by
        dsimp [rowCap]
        ring
      _ ≤ 4 * (n : ℝ) ^ 2 / (r : ℝ) :=
        div_le_div_of_nonneg_right hbase hrReal.le
  have hQ : ∀ p, trainableEuclideanDistance center p ≤ ballRadius →
      (∑ k, (p.outputAmplitude k -
        initializationOutputAmplitudeVector n r sample k) ^ 2) ≤ amplitudeCap := by
    intro p hp
    have h := outputAmplitudeEnergy_trainableBall_le center p
      (initializationOutputAmplitudeVector n r sample) ballRadius centerAmplitudeEnergy
      hballRadius hcenterAmplitude hp
    simpa only [amplitudeCap] using h
  have hMDeltaNonneg : 0 ≤ amplitudeKickCap := by
    dsimp [amplitudeKickCap, fourthCap]
    positivity
  have hMDeltaSq : amplitudeKickCap ^ 2 = fourthCap * centerAmplitudeEnergy := by
    dsimp [amplitudeKickCap]
    exact Real.sq_sqrt (mul_nonneg hfourthNonneg hcenterAmplitudeEnergyNonneg)
  have hamplitude : fourthCap *
      (∑ k, (center.outputAmplitude k -
        initializationOutputAmplitudeVector n r sample k) ^ 2) ≤ amplitudeKickCap ^ 2 := by
    calc
      _ ≤ fourthCap * centerAmplitudeEnergy :=
        mul_le_mul_of_nonneg_left hcenterAmplitude hfourthNonneg
      _ = amplitudeKickCap ^ 2 := hMDeltaSq.symm
  have hfieldBase : sample ∈ initializationPostKickCombinedFieldGoodEvent n r
      (2 * (n : ℝ) ^ 5) Tfirst Tmatrix Hfield := by
    simpa only [r, Tfirst, Tmatrix, Hfield] using
      (initializationPostKickRegularityBallScheduledGoodEvent_elim hgood).1
  have hfieldSmall : sample ∈ initializationPostKickCombinedFieldGoodEvent n r
      siteRadius Tfirst Tmatrix Hfield := by
    have hsiteRadiusNonneg : 0 ≤ siteRadius := by
      dsimp [siteRadius, initializedPostEntryBallHiddenSiteRadius]
      positivity
    have hsq : siteRadius ^ 2 ≤ (2 * (n : ℝ) ^ 5) ^ 2 :=
      (sq_le_sq₀ hsiteRadiusNonneg (by positivity)).2 hsiteRadiusCap
    change sample ∉ initializationPostKickFirstFieldBallBadEvent n r
        (2 * (n : ℝ) ^ 5) Tfirst Hfield ∧
      sample ∉ initializationPostKickMatrixFieldBallBadEvent n r
        (2 * (n : ℝ) ^ 5) Tmatrix Hfield at hfieldBase
    change sample ∉ initializationPostKickFirstFieldBallBadEvent n r
        siteRadius Tfirst Hfield ∧
      sample ∉ initializationPostKickMatrixFieldBallBadEvent n r
        siteRadius Tmatrix Hfield
    constructor
    · intro hbad
      apply hfieldBase.1
      rcases hbad with ⟨z, u, hz, hu, hvalue⟩
      exact ⟨z, u, hz.trans hsq, hu, hvalue⟩
    · intro hbad
      apply hfieldBase.2
      rcases hbad with ⟨z, u, hz, hu, hvalue⟩
      exact ⟨z, u, hz.trans hsq, hu, hvalue⟩
  have hfirst : sample ∉ initializationPostKickFirstFieldBallBadEvent n r
      siteRadius Tfirst Hfield := hfieldSmall.1
  have hmatrixRadius :
      Real.sqrt (2 * centerEnergy + 4 * ((n : ℝ) + 1) * ballRadius ^ 2) = siteRadius := by
    dsimp [siteRadius, centerEnergy, centerSiteRadius]
    rfl
  have hmatrix : sample ∉ initializationPostKickMatrixFieldBallBadEvent n r
      (Real.sqrt (2 * centerEnergy + 4 * ((n : ℝ) + 1) * ballRadius ^ 2)) Tmatrix Hfield := by
    rw [hmatrixRadius]
    exact hfieldSmall.2
  have hC : 0 ≤ Tfirst + Hfield := by
    exact add_nonneg (postKickFirstFieldGaussianGridThreshold_nonneg n D) hHfield0
  have hR : 0 ≤ rowCap := by positivity
  have hM : 0 ≤ Tmatrix + Hfield + amplitudeKickCap :=
    add_nonneg (add_nonneg (postKickMatrixFieldGaussianGridThreshold_nonneg n r D)
      hHfield0) hMDeltaNonneg
  have hmove := norm_normalizedL2TangentOperator_sub_le_of_firstAndMatrixFieldBallEvents
    (by omega) hr sample center parameters hballRadius hcenter hfirst hmatrix
    hparameters hC hR hrow hrowCalibration
    (by
      intro p hp x hx
      have hsite := hiddenCurve_trainableBall_energy_le_of_centerEnergy
        fixed center p ballRadius centerEnergy x hballRadius (hcenter x) hp
      have hrad : 0 ≤ 2 * centerEnergy + 4 * ((n : ℝ) + 1) * ballRadius ^ 2 := by
        positivity
      calc
        _ ≤ 2 * centerEnergy + 4 * ((n : ℝ) + 1) * ballRadius ^ 2 := hsite
        _ = siteRadius ^ 2 := by
          rw [← hmatrixRadius, Real.sq_sqrt hrad])
    hQ hM hMDeltaNonneg hfourth hamplitude
  simpa [r, center, kickRadius, rowCap, fourthCap, amplitudeCap, amplitudeKickCap,
    Tfirst, Tmatrix, Hfield, dρ, Lρ] using hmove

/-- Compatibility wrapper retaining the source-shell API. -/
theorem initializedPostEntry_kernelMovement_le_of_scheduledRegularityBallEvent_of_centerAmplitudeEnergy
    (target : RealTrigPolynomial) {n d L netN : ℕ} (rankScale D : ℝ)
    (B A W H coreRadius step epsilonNet scoreRadius residualFloor sourceRadius
      etaKick etaInfinity ballRadius centerAmplitudeEnergy : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH0 : 0 ≤ H)
    (hetaKick : 0 ≤ etaKick) (hballRadius : 0 ≤ ballRadius)
    (hn : 40 ≤ n)
    (hBcap : B ≤ 2) (hAcap : A ≤ 2) (hWcap : W ≤ 2)
    (hHcap : H ≤ 2)
    (hrank : (logarithmicHiddenRank rankScale n : ℝ) ≤ 2 * (n : ℝ))
    (htarget : target.coefficientSum ≤ (n : ℝ)) (hetaKickCap : etaKick ≤ 1)
    (hballRadiusCap : ballRadius ≤ (n : ℝ))
    (sample : InitializationCoordinate n (logarithmicHiddenRank rankScale n) → ℝ)
    (hcore : sample ∈ target.initializationPostKickAnalyticCurveNetCoreGoodEvent
      n (logarithmicHiddenRank rankScale n) d L netN B A W H coreRadius step epsilonNet
      scoreRadius residualFloor sourceRadius)
    (hgood : sample ∈ initializationPostKickRegularityBallScheduledGoodEvent
      rankScale D n)
    (hcenterAmplitude :
      (∑ k, (((initializedPopulationGradientRun target etaKick etaInfinity sample).postEntryTrajectory
        0).outputAmplitude k -
        initializationOutputAmplitudeVector n (logarithmicHiddenRank rankScale n) sample k) ^ 2) ≤
          centerAmplitudeEnergy) :
    let r := logarithmicHiddenRank rankScale n
    let rowCap := 2 * (n : ℝ) / (r : ℝ)
    let fourthCap := 2 * (n : ℝ) / (r : ℝ) ^ 2
    let amplitudeCap := 2 * ballRadius ^ 2 + 2 * centerAmplitudeEnergy
    let amplitudeKickCap := Real.sqrt (fourthCap * centerAmplitudeEnergy)
    let Tfirst := postKickFirstFieldGaussianGridThreshold n D
    let Tmatrix := postKickMatrixFieldGaussianGridThreshold n r D
    let Hfield := 1 / (n : ℝ)
    let dρ := 2 * Real.sqrt ((n : ℝ) / (r : ℝ)) * ballRadius
    let Lρ := Real.sqrt (2 * ((Tfirst + Hfield) ^ 2 + rowCap * amplitudeCap))
    let uρ := fun parameters : TrainableParameters n r ↦
      Real.sqrt rowCap * Real.sqrt (∑ k,
        (parameters.outputAmplitude k -
          ((initializedPopulationGradientRun target etaKick etaInfinity sample).postEntryTrajectory
            0).outputAmplitude k) ^ 2) +
        (Tmatrix + Hfield + amplitudeKickCap) *
          Real.sqrt (2 * ((n : ℝ) + 1) * ballRadius ^ 2)
    ∀ parameters,
      trainableEuclideanDistance
        ((initializedPopulationGradientRun target etaKick etaInfinity sample).postEntryTrajectory
          0) parameters ≤ ballRadius →
      ‖normalizedL2TangentOperator (decodeInitialization sample).1 parameters -
        normalizedL2TangentOperator (decodeInitialization sample).1
          ((initializedPopulationGradientRun target etaKick etaInfinity sample).postEntryTrajectory 0)‖ ≤
        8 * dρ + 4 * uρ parameters * (2 * Lρ + uρ parameters) := by
  exact initializedPostEntry_kernelMovement_le_of_scheduledRegularityBallEvent_of_centerAmplitudeEnergy_of_netGoodEvent
    target rankScale D B A W H coreRadius step epsilonNet scoreRadius etaKick etaInfinity
    ballRadius centerAmplitudeEnergy hB hA hW hH0 hetaKick hballRadius hn hBcap hAcap
    hWcap hHcap hrank htarget hetaKickCap hballRadiusCap sample hcore.1.1 hgood
    hcenterAmplitude

/-- The original coarse-kick specialization remains available for callers
that have not yet supplied the sharper first-kick amplitude estimate. -/
theorem initializedPostEntry_kernelMovement_le_of_scheduledRegularityBallEvent
    (target : RealTrigPolynomial) {n d L netN : ℕ} (rankScale D : ℝ)
    (B A W H coreRadius step epsilonNet scoreRadius residualFloor sourceRadius
      etaKick etaInfinity ballRadius : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH0 : 0 ≤ H)
    (hetaKick : 0 ≤ etaKick) (hballRadius : 0 ≤ ballRadius)
    (hn : 40 ≤ n)
    (hBcap : B ≤ 2) (hAcap : A ≤ 2) (hWcap : W ≤ 2)
    (hHcap : H ≤ 2)
    (hrank : (logarithmicHiddenRank rankScale n : ℝ) ≤ 2 * (n : ℝ))
    (htarget : target.coefficientSum ≤ (n : ℝ)) (hetaKickCap : etaKick ≤ 1)
    (hballRadiusCap : ballRadius ≤ (n : ℝ))
    (sample : InitializationCoordinate n (logarithmicHiddenRank rankScale n) → ℝ)
    (hcore : sample ∈ target.initializationPostKickAnalyticCurveNetCoreGoodEvent
      n (logarithmicHiddenRank rankScale n) d L netN B A W H coreRadius step epsilonNet
      scoreRadius residualFloor sourceRadius)
    (hgood : sample ∈ initializationPostKickRegularityBallScheduledGoodEvent
      rankScale D n) :
    let r := logarithmicHiddenRank rankScale n
    let kickRadius := etaKick *
      Real.sqrt (fullEntryGradientNormSqCap target n r B A W)
    let rowCap := 2 * (n : ℝ) / (r : ℝ)
    let fourthCap := 2 * (n : ℝ) / (r : ℝ) ^ 2
    let amplitudeCap := initializedPostEntryBallAmplitudeEnergy kickRadius ballRadius
    let amplitudeKickCap := Real.sqrt (fourthCap * (2 * kickRadius ^ 2))
    let Tfirst := postKickFirstFieldGaussianGridThreshold n D
    let Tmatrix := postKickMatrixFieldGaussianGridThreshold n r D
    let Hfield := 1 / (n : ℝ)
    let dρ := 2 * Real.sqrt ((n : ℝ) / (r : ℝ)) * ballRadius
    let Lρ := Real.sqrt (2 * ((Tfirst + Hfield) ^ 2 + rowCap * amplitudeCap))
    let uρ := fun parameters : TrainableParameters n r ↦
      Real.sqrt rowCap * Real.sqrt (∑ k,
        (parameters.outputAmplitude k -
          ((initializedPopulationGradientRun target etaKick etaInfinity sample).postEntryTrajectory
            0).outputAmplitude k) ^ 2) +
        (Tmatrix + Hfield + amplitudeKickCap) *
          Real.sqrt (2 * ((n : ℝ) + 1) * ballRadius ^ 2)
    ∀ parameters,
      trainableEuclideanDistance
        ((initializedPopulationGradientRun target etaKick etaInfinity sample).postEntryTrajectory
          0) parameters ≤ ballRadius →
      ‖normalizedL2TangentOperator (decodeInitialization sample).1 parameters -
        normalizedL2TangentOperator (decodeInitialization sample).1
          ((initializedPopulationGradientRun target etaKick etaInfinity sample).postEntryTrajectory 0)‖ ≤
        8 * dρ + 4 * uρ parameters * (2 * Lρ + uρ parameters) := by
  let r := logarithmicHiddenRank rankScale n
  let kickRadius := etaKick *
    Real.sqrt (fullEntryGradientNormSqCap target n r B A W)
  let initial := (decodeInitialization sample).2
  let center :=
    (initializedPopulationGradientRun target etaKick etaInfinity sample).postEntryTrajectory 0
  have hcoreGood : sample ∈ initializationPostKickAnalyticCurveNetGoodEvent
      n r d L netN B A W H coreRadius step epsilonNet := hcore.1.1
  have hfullGood : sample ∈ fullEntryEvent n r B A W H :=
    (mem_initializationPostKickAnalyticCurveNetGoodEvent hcoreGood).1
  have hkicked := fullEntryEvent_trainableEuclideanDistance_initial_to_postEntry_zero_le
    target B A W H etaKick etaInfinity hB hA hW hetaKick sample hfullGood
  have hkicked' : trainableEuclideanDistance initial center ≤ kickRadius := by
    simpa only [initial, center, kickRadius, r] using hkicked
  have hkickedNonneg : 0 ≤ kickRadius := by
    dsimp [kickRadius]
    exact mul_nonneg hetaKick (Real.sqrt_nonneg _)
  have hinitialAmplitude :
      (∑ k, (initial.outputAmplitude k -
        initializationOutputAmplitudeVector n r sample k) ^ 2) ≤ 0 := by
    simp [initial, initializationOutputAmplitudeVector, decodeInitialization]
  have hcenterAmplitude :
      (∑ k, (center.outputAmplitude k -
        initializationOutputAmplitudeVector n r sample k) ^ 2) ≤ 2 * kickRadius ^ 2 := by
    have hbound := outputAmplitudeEnergy_trainableBall_le initial center
      (initializationOutputAmplitudeVector n r sample) kickRadius 0
      hkickedNonneg hinitialAmplitude hkicked'
    simpa [mul_zero, add_zero] using hbound
  have hgeneral :=
    initializedPostEntry_kernelMovement_le_of_scheduledRegularityBallEvent_of_centerAmplitudeEnergy
      target rankScale D B A W H coreRadius step epsilonNet scoreRadius residualFloor
      sourceRadius etaKick etaInfinity ballRadius (2 * kickRadius ^ 2)
      hB hA hW hH0 hetaKick hballRadius hn hBcap hAcap hWcap hHcap hrank htarget hetaKickCap
      hballRadiusCap sample hcore hgood (by simpa only [r] using hcenterAmplitude)
  simpa [r, kickRadius, initializedPostEntryBallAmplitudeEnergy] using hgeneral

#print axioms postKick_centerAmplitude_matrixFieldSegment_quadratic_le_of_ballEvent
#print axioms sum_sq_hiddenBiasFeatureL2_sub_le_of_ballEvent_and_rowFourth
#print axioms hiddenCurve_interpolationEnergy_le_of_trainableBall
#print axioms postKick_centerAmplitude_matrixFieldSegment_quadratic_le_of_ballEvent_and_trainableBall
#print axioms sum_sq_hiddenBiasFeatureL2_sub_le_of_ballEvent_trainableBall
#print axioms norm_tangentHiddenBlockSynthesis_sub_le_of_ballEvent_trainableBall
#print axioms norm_normalizedL2TangentOperator_sub_le_of_firstAndMatrixFieldBallEvents
#print axioms initializedPostEntry_kernelMovement_le_of_scheduledRegularityBallEvent
#print axioms initializedPostEntry_kernelMovement_le_of_scheduledRegularityBallEvent_of_centerAmplitudeEnergy
#print axioms initializedPostEntry_kernelMovement_le_of_scheduledRegularityBallEvent_of_centerAmplitudeEnergy_of_netGoodEvent

end

end MMNNTrain
