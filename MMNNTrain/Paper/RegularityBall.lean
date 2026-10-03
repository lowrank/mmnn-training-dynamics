import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickCombinedFieldGoodEvent
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickAnchoredResponseSegment
import MMNNTrain.Model.Calculus.PopulationLossTrainableBallRegularity
import MMNNTrain.Model.Network.TrainableMetric
import MMNNTrain.Model.Operators.TangentKernelBounds
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickRowFourthMatrixCap
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickAmplitudeSplitMatrixFieldBridge
import MMNNTrain.Model.Calculus.OuterPhaseDirectionalEnvelopeQuadratic
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryPostEntryBallBridge
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryStaticCurvatureSchedule
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryGaussianTrainableUniformBound
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryHiddenPointEnergy
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterRowFourthEnvironmentEvent
import MMNNTrain.Dynamics.Descent.CandidateRadiusBudget
import MMNNTrain.Dynamics.Schedules.ExponentLedger
import MMNNTrain.Dynamics.Schedules.ManuscriptExponentSchedule
import MMNNTrain.Initialization.Reference.InitializationPositiveStrictLocalizedProjectionErrorScale
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickNormalizedKernelTransport

/-!
## Mathematical correspondence

Role: Paper-proposition estimates.
Mathematical content: Whole-ball Gaussian field and row-energy caps bound the Jacobian and network
Hessian and assemble selected-schedule regularity estimates.
Lean entry:
`eventually_initializedPostEntryRegularityBounds_on_trainableBall_of_selectedLedgerEvent`.
Manuscript references (secondary): `prop: regularity ball`.
A supporting module is not by itself a proof of the full referenced paper statement.
-/

/-!
# Proposition `prop: regularity ball`: Jacobian and network-Hessian components

The whole-hidden-ball first-field event controls the initialized response at
every possibly adaptive hidden site.  Projected-row energy then controls the
moving-amplitude correction in the Euclidean norm of the *entire* hidden
response, without a factor of the hidden rank.  This yields the Jacobian
bound required for the stopped-step estimate.
-/

namespace MMNNTrain

open Filter MeasureTheory Set Topology

noncomputable section

/-- The first two tangent blocks contribute `1+n`, while the two hidden
blocks cost exactly `n+1` times the hidden-response energy. -/
theorem tangentKernel_diagonal_le_hiddenResponseEnergy
    {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) (x : ℝ) :
    tangentKernel fixed parameters x x ≤
      1 + (n : ℝ) + ((n : ℝ) + 1) *
        ∑ i, hiddenTangentCoefficient fixed parameters i x ^ 2 := by
  classical
  have houter (k : Fin n) : outerFeature fixed parameters k x ^ 2 ≤ 1 := by
    unfold outerFeature
    exact Real.sin_sq_le_one _
  have hinner (j : Fin n) : innerFeature fixed j x ^ 2 ≤ 1 := by
    unfold innerFeature
    exact Real.sin_sq_le_one _
  have hweight (i : Fin r) (j : Fin n) :
      (hiddenTangentCoefficient fixed parameters i x * innerFeature fixed j x) ^ 2 ≤
        hiddenTangentCoefficient fixed parameters i x ^ 2 := by
    rw [mul_pow]
    nlinarith [mul_nonneg (sq_nonneg (hiddenTangentCoefficient fixed parameters i x))
      (sub_nonneg.mpr (hinner j))]
  have houterSum : (∑ k, outerFeature fixed parameters k x ^ 2) ≤ (n : ℝ) := by
    calc
      _ ≤ ∑ _k : Fin n, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ houter k
      _ = (n : ℝ) := by simp
  have hweightSum :
      (∑ i, ∑ j,
        (hiddenTangentCoefficient fixed parameters i x * innerFeature fixed j x) ^ 2) ≤
        (n : ℝ) * ∑ i, hiddenTangentCoefficient fixed parameters i x ^ 2 := by
    calc
      _ ≤ ∑ i, ∑ _j : Fin n, hiddenTangentCoefficient fixed parameters i x ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        exact Finset.sum_le_sum fun j _ ↦ hweight i j
      _ = ∑ i, (n : ℝ) * hiddenTangentCoefficient fixed parameters i x ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        simp
      _ = (n : ℝ) * ∑ i, hiddenTangentCoefficient fixed parameters i x ^ 2 := by
        rw [Finset.mul_sum]
  change trainableNormSq (networkTangentFeature fixed parameters x) ≤ _
  rw [trainableNormSq_eq_sum_squares]
  change 1 ^ 2 + (∑ k, outerFeature fixed parameters k x ^ 2) +
      (∑ i, hiddenTangentCoefficient fixed parameters i x ^ 2) +
      (∑ i, ∑ j,
        (hiddenTangentCoefficient fixed parameters i x * innerFeature fixed j x) ^ 2) ≤ _
  calc
    _ ≤ 1 ^ 2 + (n : ℝ) +
          (∑ i, hiddenTangentCoefficient fixed parameters i x ^ 2) +
          (n : ℝ) * ∑ i, hiddenTangentCoefficient fixed parameters i x ^ 2 := by
          exact add_le_add
            (add_le_add (add_le_add (le_refl _) houterSum) (le_refl _)) hweightSum
    _ = 1 + (n : ℝ) + ((n : ℝ) + 1) *
          ∑ i, hiddenTangentCoefficient fixed parameters i x ^ 2 := by ring

/-- Cauchy--Schwarz in the four actual trainable parameter blocks. -/
theorem networkFirstVariation_sq_le_tangentKernel_diagonal_mul_trainableNormSq
    {n r : ℕ} (fixed : FixedParameters n r)
    (parameters direction : TrainableParameters n r) (x : ℝ) :
    networkFirstVariation fixed parameters direction x ^ 2 ≤
      tangentKernel fixed parameters x x * trainableNormSq direction := by
  classical
  let v := networkTangentFeature fixed parameters x
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ : Finset (TrainableCoordinate n r))
    (trainableCoordinateValue v) (trainableCoordinateValue direction)
  have hdot :
      (∑ c : TrainableCoordinate n r,
        trainableCoordinateValue v c * trainableCoordinateValue direction c) =
        trainableInner v direction := by
    simp only [Fintype.sum_sum_type, trainableCoordinateValue,
      Fintype.sum_unique, Fintype.sum_prod_type, trainableInner]
    ring
  have hv : (∑ c : TrainableCoordinate n r,
      trainableCoordinateValue v c ^ 2) = trainableNormSq v := by
    simp only [Fintype.sum_sum_type, trainableCoordinateValue,
      Fintype.sum_unique, Fintype.sum_prod_type, trainableNormSq_eq_sum_squares]
    ring
  have hd : (∑ c : TrainableCoordinate n r,
      trainableCoordinateValue direction c ^ 2) = trainableNormSq direction := by
    simp only [Fintype.sum_sum_type, trainableCoordinateValue,
      Fintype.sum_unique, Fintype.sum_prod_type, trainableNormSq_eq_sum_squares]
    ring
  rw [hdot, hv, hd] at hcs
  rw [networkFirstVariation_eq_trainableInner]
  change trainableInner v direction ^ 2 ≤
    trainableNormSq v * trainableNormSq direction
  exact hcs

/-- Finite-dimensional duality converts the unit-direction first-field event
into an energy bound on the initialized hidden tangent coefficient vector. -/
theorem initialized_hiddenResponseEnergy_le_of_firstFieldBallEvent
    {n r : ℕ} (sample : InitializationCoordinate n r → ℝ)
    (parameters : TrainableParameters n r) (x radius T H : ℝ)
    (hgood : sample ∉ initializationPostKickFirstFieldBallBadEvent n r radius T H)
    (hsite : ∑ i, hiddenCurve (decodeInitialization sample).1 parameters x i ^ 2 ≤
      radius ^ 2) (hC : 0 ≤ T + H) :
    (∑ i, hiddenTangentCoefficient (decodeInitialization sample).1
      {parameters with outputAmplitude := initializationOutputAmplitudeVector n r sample}
      i x ^ 2) ≤ (T + H) ^ 2 := by
  let fixed := (decodeInitialization sample).1
  let frozen : TrainableParameters n r :=
    {parameters with outputAmplitude := initializationOutputAmplitudeVector n r sample}
  let v : Fin r → ℝ := fun i ↦ hiddenTangentCoefficient fixed frozen i x
  let S : ℝ := ∑ i, v i ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ sq_nonneg (v i)
  by_cases hzero : S = 0
  · change S ≤ (T + H) ^ 2
    rw [hzero]
    exact sq_nonneg _
  have hSpos : 0 < S := lt_of_le_of_ne hS (Ne.symm hzero)
  let s := Real.sqrt S
  have hs : 0 < s := Real.sqrt_pos.2 hSpos
  let u : Fin r → ℝ := fun i ↦ v i / s
  have hu : (∑ i, u i ^ 2) = 1 := by
    dsimp [u]
    calc
      (∑ i, (v i / s) ^ 2) = S / s ^ 2 := by
        simp only [div_pow, ← Finset.sum_div]
        rfl
      _ = 1 := by rw [Real.sq_sqrt hSpos.le]; exact div_self hzero
  have hprojection : |∑ i, u i * v i| ≤ T + H := by
    have hcurve : hiddenCurve fixed frozen x = hiddenCurve fixed parameters x := rfl
    have hbridge :=
      postKickAnchoredResponseProjection_hiddenCurve_eq_hiddenTangentCoefficient_sum
        fixed frozen u x
    rw [hcurve] at hbridge
    have hbound : |postKickAnchoredResponseProjection fixed.outerWeight fixed.outerBias
        (hiddenCurve fixed parameters x) u
        (initializationOutputAmplitudeVector n r sample)| ≤ T + H :=
      le_of_not_gt fun hbad ↦ hgood ⟨hiddenCurve fixed parameters x, u,
        by simpa only [fixed] using hsite, hu, hbad⟩
    rw [hbridge] at hbound
    simpa only [v, frozen, fixed] using hbound
  have hdot : (∑ i, u i * v i) = s := by
    calc
      (∑ i, u i * v i) = ∑ i, v i ^ 2 / s := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp [u]
        ring
      _ = S / s := by rw [Finset.sum_div]
      _ = s := by
        have hss : s * s = S := by
          dsimp [s]
          nlinarith [Real.sq_sqrt hSpos.le]
        exact (div_eq_iff (ne_of_gt hs)).mpr hss.symm
  have hsC : s ≤ T + H := by simpa only [hdot, abs_of_pos hs] using hprojection
  have hsq : S ≤ (T + H) ^ 2 := by
    have := (sq_le_sq₀ hs.le hC).mpr hsC
    simpa only [s, Real.sq_sqrt hSpos.le] using this
  simpa only [S, v, frozen, fixed] using hsq

/-- The amplitude motion has an operator-norm, rather than coordinatewise,
cost.  This is the other ingredient in the regularity-ball Jacobian bound. -/
theorem movingAmplitude_hiddenResponseEnergy_le_projectedRowEnergy
    {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) (A₀ : Fin n → ℝ) (x R Q : ℝ)
    (hR : 0 ≤ R)
    (hrow : ∀ u : Fin r → ℝ,
      (∑ k, (∑ i, u i * fixed.outerWeight k i) ^ 2) ≤
        R * ∑ i, u i ^ 2)
    (henergy : ∑ k, (parameters.outputAmplitude k - A₀ k) ^ 2 ≤ Q) :
    (∑ i, (hiddenTangentCoefficient fixed parameters i x -
      hiddenTangentCoefficient fixed
        {parameters with outputAmplitude := A₀} i x) ^ 2) ≤ R * Q := by
  let a : Fin n → ℝ := fun k ↦ parameters.outputAmplitude k - A₀ k
  let c : Fin n → ℝ := fun k ↦ Real.cos (outerPhase fixed parameters k x)
  have hcos (k : Fin n) : |c k| ≤ 1 := Real.abs_cos_le_one _
  have hbound := sqrt_sum_sq_amplitudeResponse_le_of_projectedRowEnergy
    fixed.outerWeight a c R hR hrow hcos
  have hsum : 0 ≤ ∑ i, (∑ k, a k * c k * fixed.outerWeight k i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have ha : 0 ≤ ∑ k, a k ^ 2 := Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  have hsq := (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mpr hbound
  rw [Real.sq_sqrt hsum, mul_pow, Real.sq_sqrt hR, Real.sq_sqrt ha] at hsq
  have hmotion : ∀ i,
      hiddenTangentCoefficient fixed parameters i x -
        hiddenTangentCoefficient fixed {parameters with outputAmplitude := A₀} i x =
        ∑ k, a k * c k * fixed.outerWeight k i := by
    intro i
    have hphase (k : Fin n) :
        outerPhase fixed {parameters with outputAmplitude := A₀} k x =
          outerPhase fixed parameters k x := rfl
    simp only [hiddenTangentCoefficient, a, c, hphase, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  calc
    _ = ∑ i, (∑ k, a k * c k * fixed.outerWeight k i) ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hmotion i]
    _ ≤ R * ∑ k, a k ^ 2 := hsq
    _ ≤ R * Q := mul_le_mul_of_nonneg_left (by simpa only [a] using henergy) hR

/-- Sharp hidden-response energy throughout the actual trainable ball.  The
initialized whole-ball event controls the frozen-amplitude response, and the
projected-row estimate controls the amplitude displacement. -/
theorem hiddenResponseEnergy_le_on_trainableBall_of_firstFieldEvent
    {n r : ℕ} (sample : InitializationCoordinate n r → ℝ)
    (center parameters : TrainableParameters n r)
    (ballRadius siteRadius T H R Q : ℝ)
    (hgood : sample ∉ initializationPostKickFirstFieldBallBadEvent
      n r siteRadius T H)
    (hC : 0 ≤ T + H) (hR : 0 ≤ R)
    (hrow : ∀ u : Fin r → ℝ,
      (∑ k, (∑ i, u i * (decodeInitialization sample).1.outerWeight k i) ^ 2) ≤
        R * ∑ i, u i ^ 2)
    (hsite : ∀ p, trainableEuclideanDistance center p ≤ ballRadius →
      ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        (∑ i, hiddenCurve (decodeInitialization sample).1 p x i ^ 2) ≤
          siteRadius ^ 2)
    (hamplitude : ∀ p, trainableEuclideanDistance center p ≤ ballRadius →
      (∑ k, (p.outputAmplitude k -
        initializationOutputAmplitudeVector n r sample k) ^ 2) ≤ Q)
    (hball : trainableEuclideanDistance center parameters ≤ ballRadius)
    (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (∑ i, hiddenTangentCoefficient (decodeInitialization sample).1
      parameters i x ^ 2) ≤ 2 * ((T + H) ^ 2 + R * Q) := by
  let fixed := (decodeInitialization sample).1
  let A₀ := initializationOutputAmplitudeVector n r sample
  let frozen : TrainableParameters n r := {parameters with outputAmplitude := A₀}
  have hinit : (∑ i, hiddenTangentCoefficient fixed frozen i x ^ 2) ≤
      (T + H) ^ 2 := by
    simpa only [fixed, frozen, A₀] using
      initialized_hiddenResponseEnergy_le_of_firstFieldBallEvent
        sample parameters x siteRadius T H hgood (hsite parameters hball x hx) hC
  have hmove :
      (∑ i, (hiddenTangentCoefficient fixed parameters i x -
        hiddenTangentCoefficient fixed frozen i x) ^ 2) ≤ R * Q := by
    exact movingAmplitude_hiddenResponseEnergy_le_projectedRowEnergy
      fixed parameters A₀ x R Q hR hrow (hamplitude parameters hball)
  have hpoint (i : Fin r) :
      hiddenTangentCoefficient fixed parameters i x ^ 2 ≤
        2 * hiddenTangentCoefficient fixed frozen i x ^ 2 +
          2 * (hiddenTangentCoefficient fixed parameters i x -
            hiddenTangentCoefficient fixed frozen i x) ^ 2 := by
    nlinarith [sq_nonneg (hiddenTangentCoefficient fixed parameters i x -
      2 * hiddenTangentCoefficient fixed frozen i x)]
  calc
    _ ≤ ∑ i, (2 * hiddenTangentCoefficient fixed frozen i x ^ 2 +
          2 * (hiddenTangentCoefficient fixed parameters i x -
            hiddenTangentCoefficient fixed frozen i x) ^ 2) :=
      Finset.sum_le_sum fun i _ ↦ hpoint i
    _ = 2 * (∑ i, hiddenTangentCoefficient fixed frozen i x ^ 2) +
          2 * (∑ i, (hiddenTangentCoefficient fixed parameters i x -
            hiddenTangentCoefficient fixed frozen i x) ^ 2) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 2 * ((T + H) ^ 2 + R * Q) := by nlinarith

/-- The same whole-ball first-field event bounds the absolute synthesis norm
of every hidden tangent block in the ball. The source-`L²` conversion and the
`√(n+1)` finite-column lift are reused from the kernel-transport owner. -/
theorem hiddenBlockSynthesis_norm_le_on_trainableBall_of_firstFieldEvent
    {n r : ℕ} (sample : InitializationCoordinate n r → ℝ)
    (center : TrainableParameters n r)
    (ballRadius siteRadius T H R Q : ℝ)
    (hgood : sample ∉ initializationPostKickFirstFieldBallBadEvent n r siteRadius T H)
    (hC : 0 ≤ T + H) (hR : 0 ≤ R)
    (hrow : ∀ u : Fin r → ℝ,
      (∑ k, (∑ i, u i * (decodeInitialization sample).1.outerWeight k i) ^ 2) ≤
        R * ∑ i, u i ^ 2)
    (hsite : ∀ p, trainableEuclideanDistance center p ≤ ballRadius →
      ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        (∑ i, hiddenCurve (decodeInitialization sample).1 p x i ^ 2) ≤ siteRadius ^ 2)
    (hamplitude : ∀ p, trainableEuclideanDistance center p ≤ ballRadius →
      (∑ k, (p.outputAmplitude k -
        initializationOutputAmplitudeVector n r sample k) ^ 2) ≤ Q) :
    ∀ p, trainableEuclideanDistance center p ≤ ballRadius →
      ‖tangentHiddenBlockSynthesis (decodeInitialization sample).1 p‖ ≤
        Real.sqrt ((n : ℝ) + 1) *
          Real.sqrt (2 * ((T + H) ^ 2 + R * Q)) := by
  intro parameters hball
  apply norm_tangentHiddenBlockSynthesis_le_of_pointwise_hiddenResponseEnergy
  intro x hx
  exact hiddenResponseEnergy_le_on_trainableBall_of_firstFieldEvent
    sample center parameters ballRadius siteRadius T H R Q hgood hC hR hrow hsite
    hamplitude hball x hx

/-- The Jacobian conclusion of Proposition `prop: regularity ball`, at the
sharp whole-ball first-field/projected-row scale. -/
theorem networkJacobianEnergyBound_on_trainableBall_of_firstFieldEvent
    {n r : ℕ} (sample : InitializationCoordinate n r → ℝ)
    (center : TrainableParameters n r)
    (ballRadius siteRadius T H R Q : ℝ)
    (hgood : sample ∉ initializationPostKickFirstFieldBallBadEvent
      n r siteRadius T H)
    (hC : 0 ≤ T + H) (hR : 0 ≤ R) (hQ : 0 ≤ Q)
    (hrow : ∀ u : Fin r → ℝ,
      (∑ k, (∑ i, u i * (decodeInitialization sample).1.outerWeight k i) ^ 2) ≤
        R * ∑ i, u i ^ 2)
    (hsite : ∀ p, trainableEuclideanDistance center p ≤ ballRadius →
      ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        (∑ i, hiddenCurve (decodeInitialization sample).1 p x i ^ 2) ≤
          siteRadius ^ 2)
    (hamplitude : ∀ p, trainableEuclideanDistance center p ≤ ballRadius →
      (∑ k, (p.outputAmplitude k -
        initializationOutputAmplitudeVector n r sample k) ^ 2) ≤ Q) :
    ∀ p, trainableEuclideanDistance center p ≤ ballRadius →
      NetworkJacobianEnergyBound (decodeInitialization sample).1 p
        (Real.sqrt (1 + (n : ℝ) + ((n : ℝ) + 1) *
          (2 * ((T + H) ^ 2 + R * Q)))) := by
  intro parameters hball direction
  let fixed := (decodeInitialization sample).1
  let K : ℝ := 1 + (n : ℝ) + ((n : ℝ) + 1) *
    (2 * ((T + H) ^ 2 + R * Q))
  have hK : 0 ≤ K := by
    dsimp [K]
    positivity
  have hpoint (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
      networkFirstVariation fixed parameters direction x ^ 2 ≤
        K * trainableNormSq direction := by
    have hresponse := hiddenResponseEnergy_le_on_trainableBall_of_firstFieldEvent
      sample center parameters ballRadius siteRadius T H R Q
      hgood hC hR hrow hsite hamplitude hball x hx
    have hkernel := tangentKernel_diagonal_le_hiddenResponseEnergy
      fixed parameters x
    have hcoef : tangentKernel fixed parameters x x ≤ K := by
      dsimp [K]
      have hn : 0 ≤ (n : ℝ) + 1 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hresponse hn
      nlinarith
    calc
      _ ≤ tangentKernel fixed parameters x x * trainableNormSq direction :=
        networkFirstVariation_sq_le_tangentKernel_diagonal_mul_trainableNormSq
          fixed parameters direction x
      _ ≤ K * trainableNormSq direction :=
        mul_le_mul_of_nonneg_right hcoef (trainableNormSq_nonneg direction)
  have hintegrable : Integrable
      (fun x ↦ networkFirstVariation fixed parameters direction x ^ 2)
      normalizedIntervalMeasure := by
    rw [normalizedIntervalMeasure]
    exact ((continuous_networkFirstVariation fixed parameters direction).pow 2)
      |>.integrableOn_Icc |>.smul_measure (by norm_num)
  change (∫ x, networkFirstVariation fixed parameters direction x ^ 2
    ∂normalizedIntervalMeasure) ≤ Real.sqrt K ^ 2 * trainableNormSq direction
  letI : IsFiniteMeasure normalizedIntervalMeasure :=
    ⟨by rw [normalizedIntervalMeasure_univ]; norm_num⟩
  have hconstant : Integrable (fun _ : ℝ ↦ K * trainableNormSq direction)
      normalizedIntervalMeasure := integrable_const _
  have haeSource : ∀ᵐ x ∂normalizedIntervalMeasure, x ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [normalizedIntervalMeasure]
    exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) (1 / 2 : ENNReal)
  have haePoint : ∀ᵐ x ∂normalizedIntervalMeasure,
      networkFirstVariation fixed parameters direction x ^ 2 ≤
        K * trainableNormSq direction := by
    filter_upwards [haeSource] with x hx
    exact hpoint x hx
  have hresult := integral_mono_ae hintegrable hconstant haePoint
  simpa only [integral_const, normalizedIntervalMeasure_univ, Measure.real,
    ENNReal.toReal_one, one_smul, Real.sq_sqrt hK, K] using hresult

/-- The exact second-variation formula at a fixed parameter has only a
cross term and the sine-weighted quadratic matrix field.  This is the
deterministic core of the Hessian estimate in Proposition
`prop: regularity ball`; no coordinatewise row maximum is used. -/
theorem abs_networkSecondVariationAlong_zero_le_of_projectedRow_and_matrixField
    {n r : ℕ} (fixed : FixedParameters n r)
    (parameters direction : TrainableParameters n r) (x R M : ℝ)
    (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hrow : ∀ u : Fin r → ℝ,
      (∑ k, (∑ i, u i * fixed.outerWeight k i) ^ 2) ≤
        R * ∑ i, u i ^ 2)
    (hfield : |postKickAnchoredMatrixFieldQuadratic fixed.outerWeight
      fixed.outerBias (hiddenCurve fixed parameters x)
      (fun i ↦ hiddenDirectionalVariation fixed direction i x)
      parameters.outputAmplitude| ≤
        M * ∑ i, hiddenDirectionalVariation fixed direction i x ^ 2) :
    |networkSecondVariationAlong fixed parameters direction 0 x| ≤
      (2 * Real.sqrt (R * ((n : ℝ) + 1)) +
        ((n : ℝ) + 1) * M) * trainableNormSq direction := by
  let q := trainableNormSq direction
  let v : Fin r → ℝ := fun i ↦ hiddenDirectionalVariation fixed direction i x
  let vel : Fin n → ℝ := fun k ↦ outerPhaseDirectionalVariation fixed direction k x
  let a : Fin n → ℝ := fun k ↦ direction.outputAmplitude k
  let cross : ℝ := ∑ k, a k * (Real.cos (outerPhase fixed parameters k x) * vel k)
  let matrix : ℝ := postKickAnchoredMatrixFieldQuadratic fixed.outerWeight
    fixed.outerBias (hiddenCurve fixed parameters x) v parameters.outputAmplitude
  let beta : ℝ := R * ((n : ℝ) + 1)
  have hq : 0 ≤ q := trainableNormSq_nonneg direction
  have hn : 0 ≤ (n : ℝ) + 1 := by positivity
  have hbeta : 0 ≤ beta := mul_nonneg hR hn
  have hvnonneg : 0 ≤ ∑ i, v i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hvSq : (∑ i, v i ^ 2) ≤ ((n : ℝ) + 1) * q := by
    calc
      _ ≤ ∑ i, hiddenDirectionalEnvelope direction i ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        have hi := abs_hiddenDirectionalVariation_le_hiddenDirectionalEnvelope
          fixed direction i x
        simpa only [v, sq_abs] using
          (sq_le_sq₀ (abs_nonneg _) (hiddenDirectionalEnvelope_nonneg direction i)).mpr hi
      _ ≤ ((n : ℝ) + 1) * q :=
        sum_hiddenDirectionalEnvelope_sq_le_succ_mul_trainableNormSq direction
  have hvel (k : Fin n) : vel k = ∑ i, v i * fixed.outerWeight k i := by
    dsimp [vel, v, outerPhaseDirectionalVariation]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hphase : (∑ k, vel k ^ 2) ≤ beta * q := by
    calc
      _ = ∑ k, (∑ i, v i * fixed.outerWeight k i) ^ 2 := by
        apply Finset.sum_congr rfl
        intro k _
        rw [hvel k]
      _ ≤ R * ∑ i, v i ^ 2 := hrow v
      _ ≤ beta * q := by
        dsimp [beta]
        calc
          R * ∑ i, v i ^ 2 ≤ R * (((n : ℝ) + 1) * q) :=
            mul_le_mul_of_nonneg_left hvSq hR
          _ = R * ((n : ℝ) + 1) * q := by ring
  have hamp : (∑ k, a k ^ 2) ≤ q := by
    dsimp [a, q]
    rw [trainableNormSq_eq_sum_squares]
    have hb : 0 ≤ direction.outputBias ^ 2 := sq_nonneg _
    have hh : 0 ≤ ∑ i, direction.hiddenBias i ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hw : 0 ≤ ∑ i, ∑ j, direction.hiddenWeight i j ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    linarith
  have ha0 : 0 ≤ ∑ k, a k ^ 2 := Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  have hvel0 : 0 ≤ ∑ k, vel k ^ 2 := Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  have hcosSq (k : Fin n) :
      (Real.cos (outerPhase fixed parameters k x) * vel k) ^ 2 ≤ vel k ^ 2 := by
    rw [mul_pow]
    have hc : Real.cos (outerPhase fixed parameters k x) ^ 2 ≤ 1 :=
      Real.cos_sq_le_one _
    nlinarith [mul_nonneg (sq_nonneg (vel k)) (sub_nonneg.mpr hc)]
  have hcrossCS : cross ^ 2 ≤
      (∑ k, a k ^ 2) * (∑ k, vel k ^ 2) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ : Finset (Fin n)) a
      (fun k ↦ Real.cos (outerPhase fixed parameters k x) * vel k)
    have hsum : (∑ k,
      (Real.cos (outerPhase fixed parameters k x) * vel k) ^ 2) ≤
        ∑ k, vel k ^ 2 := Finset.sum_le_sum fun k _ ↦ hcosSq k
    exact hcs.trans (mul_le_mul_of_nonneg_left hsum ha0)
  have hcrossSq : cross ^ 2 ≤ beta * q ^ 2 := by
    calc
      _ ≤ (∑ k, a k ^ 2) * (∑ k, vel k ^ 2) := hcrossCS
      _ ≤ q * (∑ k, vel k ^ 2) :=
        mul_le_mul_of_nonneg_right hamp hvel0
      _ ≤ q * (beta * q) := mul_le_mul_of_nonneg_left hphase hq
      _ = beta * q ^ 2 := by ring
  have hcross : |cross| ≤ Real.sqrt beta * q := by
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hq)).mp
    rw [sq_abs, mul_pow, Real.sq_sqrt hbeta]
    exact hcrossSq
  have hmatrix : |matrix| ≤ M * ((n : ℝ) + 1) * q := by
    calc
      _ ≤ M * ∑ i, v i ^ 2 := hfield
      _ ≤ M * (((n : ℝ) + 1) * q) := mul_le_mul_of_nonneg_left hvSq hM
      _ = M * ((n : ℝ) + 1) * q := by ring
  have hmatrixEq : matrix = ∑ k, vel k ^ 2 *
      Real.sin (outerPhase fixed parameters k x) * parameters.outputAmplitude k := by
    simpa only [matrix, vel, v] using
      postKickAnchoredMatrixFieldQuadratic_hiddenCurve_eq_outerPhaseVariation
        fixed parameters direction x
  have hrep : networkSecondVariationAlong fixed parameters direction 0 x =
      2 * cross - matrix := by
    simp only [networkSecondVariationAlong, parameterPerturb_zero]
    rw [hmatrixEq]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    dsimp [cross, a, vel]
    ring
  rw [hrep]
  calc
    |2 * cross - matrix| ≤ 2 * |cross| + |matrix| := by
      simpa only [sub_eq_add_neg, abs_neg, abs_mul, abs_of_nonneg (by norm_num :
        (0 : ℝ) ≤ 2)] using abs_add_le (2 * cross) (-matrix)
    _ ≤ 2 * (Real.sqrt beta * q) + M * ((n : ℝ) + 1) * q := by
      gcongr
    _ = (2 * Real.sqrt (R * ((n : ℝ) + 1)) +
          ((n : ℝ) + 1) * M) * q := by dsimp [beta]; ring

/-- The initialized whole-ball matrix event, directional row-fourth control,
and amplitude energy bound give the pointwise network-Hessian part of
Proposition `prop: regularity ball` throughout the stopped trainable ball. -/
theorem pointwiseNetworkHessianBound_on_trainableBall_of_matrixFieldEvent
    {n r : ℕ} (sample : InitializationCoordinate n r → ℝ)
    (center : TrainableParameters n r)
    (ballRadius siteRadius Tfirst Tmatrix H R F Q : ℝ)
    (hgood : sample ∈ initializationPostKickCombinedFieldGoodEvent
      n r siteRadius Tfirst Tmatrix H)
    (hR : 0 ≤ R) (hF : 0 ≤ F) (hQ : 0 ≤ Q) (hC : 0 ≤ Tmatrix + H)
    (hrow : ∀ u : Fin r → ℝ,
      (∑ k, (∑ i, u i * (decodeInitialization sample).1.outerWeight k i) ^ 2) ≤
        R * ∑ i, u i ^ 2)
    (hfourth : ∀ u : Fin r → ℝ,
      (∑ k, (∑ i, u i * (decodeInitialization sample).1.outerWeight k i) ^ 4) ≤
        F * (∑ i, u i ^ 2) ^ 2)
    (hsite : ∀ p, trainableEuclideanDistance center p ≤ ballRadius →
      ∀ x : ℝ,
        (∑ i, hiddenCurve (decodeInitialization sample).1 p x i ^ 2) ≤
          siteRadius ^ 2)
    (hamplitude : ∀ p, trainableEuclideanDistance center p ≤ ballRadius →
      (∑ k, (p.outputAmplitude k -
        initializationOutputAmplitudeVector n r sample k) ^ 2) ≤ Q) :
    ∀ p, trainableEuclideanDistance center p ≤ ballRadius →
      PointwiseNetworkHessianBound (decodeInitialization sample).1 p
        (2 * Real.sqrt (R * ((n : ℝ) + 1)) +
          ((n : ℝ) + 1) * (Tmatrix + H + Real.sqrt (F * Q))) := by
  intro parameters hball direction x
  let fixed := (decodeInitialization sample).1
  let A₀ := initializationOutputAmplitudeVector n r sample
  let v : Fin r → ℝ := fun i ↦ hiddenDirectionalVariation fixed direction i x
  let z : Fin r → ℝ := hiddenCurve fixed parameters x
  let MΔ := Real.sqrt (F * Q)
  have hMΔ : 0 ≤ MΔ := Real.sqrt_nonneg _
  have henergy : F * (∑ k, (parameters.outputAmplitude k - A₀ k) ^ 2) ≤
      MΔ ^ 2 := by
    rw [Real.sq_sqrt (mul_nonneg hF hQ)]
    exact mul_le_mul_of_nonneg_left (hamplitude parameters hball) hF
  have hmatrixGood : sample ∉ initializationPostKickMatrixFieldBallBadEvent
      n r siteRadius Tmatrix H := by
    exact hgood.2
  have hinit := postKickInitializedMatrixField_ball_abs_le_homogeneous
    sample hmatrixGood z v (hsite parameters hball x)
  have hperturb :=
    postKickAnchoredMatrixFieldQuadratic_abs_le_of_rowFourth_amplitudeEnergy
      fixed.outerWeight fixed.outerBias
      (fun k ↦ parameters.outputAmplitude k - A₀ k) F MΔ hMΔ
      hfourth henergy z v
  have hsplit := postKickAnchoredMatrixFieldQuadratic_amplitude_split
    fixed.outerWeight fixed.outerBias z v A₀ parameters.outputAmplitude
  have htri := abs_add_le
    (postKickAnchoredMatrixFieldQuadratic fixed.outerWeight fixed.outerBias z v A₀)
    (postKickAnchoredMatrixFieldQuadratic fixed.outerWeight fixed.outerBias z v
      (fun k ↦ parameters.outputAmplitude k - A₀ k))
  rw [← hsplit] at htri
  have hmatrix :
      |postKickAnchoredMatrixFieldQuadratic fixed.outerWeight fixed.outerBias z v
        parameters.outputAmplitude| ≤
        (Tmatrix + H + MΔ) * ∑ i, v i ^ 2 := by
    nlinarith [hinit, hperturb, htri]
  have hM : 0 ≤ Tmatrix + H + MΔ := add_nonneg hC hMΔ
  simpa only [PointwiseNetworkHessianBound, fixed, z, v, MΔ] using
    abs_networkSecondVariationAlong_zero_le_of_projectedRow_and_matrixField
      fixed parameters direction x R (Tmatrix + H + MΔ)
      hR hM hrow hmatrix

/-- Euclidean distance on all four trainable blocks bounds the hidden-curve
displacement uniformly in the source point. The factor `2(n+1)` comes from
one bias block and Cauchy--Schwarz on the `n` fixed sine features. -/
theorem hiddenCurve_trainableBall_increment_sq_le
    {n r : ℕ} (fixed : FixedParameters n r)
    (center parameters : TrainableParameters n r) (radius x : ℝ)
    (hradius : 0 ≤ radius)
    (hball : trainableEuclideanDistance center parameters ≤ radius) :
    (∑ i, (hiddenCurve fixed parameters x i -
      hiddenCurve fixed center x i) ^ 2) ≤
      2 * ((n : ℝ) + 1) * radius ^ 2 := by
  have hdist := hball
  rw [trainableEuclideanDistance_eq_sqrt_trainableDistanceSq] at hdist
  have hD0 := trainableDistanceSq_nonneg center parameters
  have hD : trainableDistanceSq center parameters ≤ radius ^ 2 := by
    have hsquare := (sq_le_sq₀ (Real.sqrt_nonneg _) hradius).mpr hdist
    rw [Real.sq_sqrt hD0] at hsquare
    exact hsquare
  let B : ℝ := ∑ i, (parameters.hiddenBias i - center.hiddenBias i) ^ 2
  let W : ℝ := ∑ i, ∑ j,
    (parameters.hiddenWeight i j - center.hiddenWeight i j) ^ 2
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hBW : B + W ≤ trainableDistanceSq center parameters := by
    dsimp [B, W, trainableDistanceSq]
    have hbias : 0 ≤ (parameters.outputBias - center.outputBias) ^ 2 := sq_nonneg _
    have hamp : 0 ≤ ∑ k,
        (parameters.outputAmplitude k - center.outputAmplitude k) ^ 2 :=
      Finset.sum_nonneg fun k _ ↦ sq_nonneg _
    linarith
  have hsin : (∑ j, innerFeature fixed j x ^ 2) ≤ (n : ℝ) := by
    calc
      _ ≤ ∑ _j : Fin n, (1 : ℝ) :=
        Finset.sum_le_sum fun j _ ↦ by
          unfold innerFeature
          exact Real.sin_sq_le_one _
      _ = (n : ℝ) := by simp
  let db : Fin r → ℝ := fun i ↦ parameters.hiddenBias i - center.hiddenBias i
  let dw : Fin r → Fin n → ℝ := fun i j ↦
    parameters.hiddenWeight i j - center.hiddenWeight i j
  let lin : Fin r → ℝ := fun i ↦ ∑ j, dw i j * innerFeature fixed j x
  have hlin (i : Fin r) :
      lin i ^ 2 ≤ (∑ j, dw i j ^ 2) * (∑ j, innerFeature fixed j x ^ 2) := by
    simpa only [lin] using
      (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
        (dw i) (fun j ↦ innerFeature fixed j x))
  have hlinSum : (∑ i, lin i ^ 2) ≤ (n : ℝ) * W := by
    calc
      _ ≤ ∑ i, (∑ j, dw i j ^ 2) * (∑ j, innerFeature fixed j x ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ hlin i
      _ ≤ ∑ i, (∑ j, dw i j ^ 2) * (n : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left hsin
          (Finset.sum_nonneg fun j _ ↦ sq_nonneg (dw i j))
      _ = (n : ℝ) * W := by
        simp only [W, ← Finset.sum_mul]
        ring
  have hdecomp (i : Fin r) :
      hiddenCurve fixed parameters x i - hiddenCurve fixed center x i = db i + lin i := by
    simp only [hiddenCurve, hiddenCoordinate]
    calc
      _ = (parameters.hiddenBias i - center.hiddenBias i) +
          ((∑ j, parameters.hiddenWeight i j * innerFeature fixed j x) -
            ∑ j, center.hiddenWeight i j * innerFeature fixed j x) := by ring
      _ = db i + lin i := by
        dsimp [db, lin, dw]
        rw [← Finset.sum_sub_distrib]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        ring
  have hpoint (i : Fin r) :
      (hiddenCurve fixed parameters x i - hiddenCurve fixed center x i) ^ 2 ≤
        2 * db i ^ 2 + 2 * lin i ^ 2 := by
    rw [hdecomp i]
    nlinarith [sq_nonneg (db i - lin i)]
  calc
    _ ≤ 2 * B + 2 * (∑ i, lin i ^ 2) := by
      calc
        _ ≤ ∑ i, (2 * db i ^ 2 + 2 * lin i ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hpoint i
        _ = 2 * B + 2 * (∑ i, lin i ^ 2) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, B, db]
    _ ≤ 2 * B + 2 * ((n : ℝ) * W) := by nlinarith [hlinSum]
    _ ≤ 2 * ((n : ℝ) + 1) * (B + W) := by
      nlinarith [hB0, hW0]
    _ ≤ 2 * ((n : ℝ) + 1) * trainableDistanceSq center parameters :=
      mul_le_mul_of_nonneg_left hBW (by positivity)
    _ ≤ 2 * ((n : ℝ) + 1) * radius ^ 2 := by
      exact mul_le_mul_of_nonneg_left hD (by positivity)

/-- A center hidden-site energy bound extends across a trainable ball, using
the exact hidden-curve increment estimate. -/
theorem hiddenCurve_trainableBall_energy_le_of_centerEnergy
    {n r : ℕ} (fixed : FixedParameters n r)
    (center parameters : TrainableParameters n r) (radius centerEnergy x : ℝ)
    (hradius : 0 ≤ radius)
    (hcenter : (∑ i, hiddenCurve fixed center x i ^ 2) ≤ centerEnergy)
    (hball : trainableEuclideanDistance center parameters ≤ radius) :
    (∑ i, hiddenCurve fixed parameters x i ^ 2) ≤
      2 * centerEnergy + 4 * ((n : ℝ) + 1) * radius ^ 2 := by
  have hmove := hiddenCurve_trainableBall_increment_sq_le
    fixed center parameters radius x hradius hball
  have hpoint (i : Fin r) :
      hiddenCurve fixed parameters x i ^ 2 ≤
        2 * hiddenCurve fixed center x i ^ 2 +
          2 * (hiddenCurve fixed parameters x i - hiddenCurve fixed center x i) ^ 2 := by
    have heq : hiddenCurve fixed parameters x i = hiddenCurve fixed center x i +
        (hiddenCurve fixed parameters x i - hiddenCurve fixed center x i) := by ring
    rw [heq]
    nlinarith [sq_nonneg (hiddenCurve fixed center x i -
      (hiddenCurve fixed parameters x i - hiddenCurve fixed center x i))]
  calc
    _ ≤ 2 * (∑ i, hiddenCurve fixed center x i ^ 2) +
        2 * (∑ i, (hiddenCurve fixed parameters x i -
          hiddenCurve fixed center x i) ^ 2) := by
      calc
        _ ≤ ∑ i, (2 * hiddenCurve fixed center x i ^ 2 +
            2 * (hiddenCurve fixed parameters x i - hiddenCurve fixed center x i) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hpoint i
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 2 * centerEnergy + 2 * (2 * ((n : ℝ) + 1) * radius ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_left hcenter (by norm_num))
        (mul_le_mul_of_nonneg_left hmove (by norm_num))
    _ = 2 * centerEnergy + 4 * ((n : ℝ) + 1) * radius ^ 2 := by ring

/-- The output-amplitude displacement from the initialized vector is bounded
by its center displacement plus the trainable-ball radius. -/
theorem outputAmplitudeEnergy_trainableBall_le
    {n r : ℕ} (center parameters : TrainableParameters n r)
    (A₀ : Fin n → ℝ) (radius centerEnergy : ℝ)
    (hradius : 0 ≤ radius)
    (hcenter : (∑ k, (center.outputAmplitude k - A₀ k) ^ 2) ≤ centerEnergy)
    (hball : trainableEuclideanDistance center parameters ≤ radius) :
    (∑ k, (parameters.outputAmplitude k - A₀ k) ^ 2) ≤
      2 * radius ^ 2 + 2 * centerEnergy := by
  have hdist := hball
  rw [trainableEuclideanDistance_eq_sqrt_trainableDistanceSq] at hdist
  have hD0 := trainableDistanceSq_nonneg center parameters
  have hD : trainableDistanceSq center parameters ≤ radius ^ 2 := by
    have hsquare := (sq_le_sq₀ (Real.sqrt_nonneg _) hradius).mpr hdist
    rw [Real.sq_sqrt hD0] at hsquare
    exact hsquare
  have hamp : (∑ k, (parameters.outputAmplitude k - center.outputAmplitude k) ^ 2) ≤
      trainableDistanceSq center parameters := by
    unfold trainableDistanceSq
    have hbias : 0 ≤ (parameters.outputBias - center.outputBias) ^ 2 := sq_nonneg _
    have hhiddenBias : 0 ≤ ∑ i,
        (parameters.hiddenBias i - center.hiddenBias i) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hhiddenWeight : 0 ≤ ∑ i, ∑ j,
        (parameters.hiddenWeight i j - center.hiddenWeight i j) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    linarith
  have hterm (k : Fin n) :
      (parameters.outputAmplitude k - A₀ k) ^ 2 ≤
        2 * (parameters.outputAmplitude k - center.outputAmplitude k) ^ 2 +
        2 * (center.outputAmplitude k - A₀ k) ^ 2 := by
    have heq : parameters.outputAmplitude k - A₀ k =
        (parameters.outputAmplitude k - center.outputAmplitude k) +
          (center.outputAmplitude k - A₀ k) := by ring
    rw [heq]
    nlinarith [sq_nonneg ((parameters.outputAmplitude k - center.outputAmplitude k) -
      (center.outputAmplitude k - A₀ k))]
  calc
    _ ≤ 2 * (∑ k, (parameters.outputAmplitude k - center.outputAmplitude k) ^ 2) +
        2 * (∑ k, (center.outputAmplitude k - A₀ k) ^ 2) := by
      calc
        _ ≤ ∑ k, (2 * (parameters.outputAmplitude k - center.outputAmplitude k) ^ 2 +
            2 * (center.outputAmplitude k - A₀ k) ^ 2) :=
          Finset.sum_le_sum fun k _ ↦ hterm k
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 2 * radius ^ 2 + 2 * centerEnergy := by
      have hfirst := mul_le_mul_of_nonneg_left (hamp.trans hD)
        (by norm_num : (0 : ℝ) ≤ 2)
      have hsecond := mul_le_mul_of_nonneg_left hcenter
        (by norm_num : (0 : ℝ) ≤ 2)
      linarith

/-- Center bounds and the trainable-ball radius instantiate all geometric
premises of the paper's regularity estimates. The hidden-site radius follows
from the exact hidden-curve formula; the amplitude radius follows from the
Euclidean amplitude block. -/
theorem networkRegularityBounds_on_trainableBall_of_centerCaps
    {n r : ℕ} (sample : InitializationCoordinate n r → ℝ)
    (center : TrainableParameters n r)
    (ballRadius centerSiteBound centerAmplitudeEnergy Tfirst Tmatrix H R F : ℝ)
    (hgood : sample ∈ initializationPostKickCombinedFieldGoodEvent
      n r (Real.sqrt (2 * centerSiteBound ^ 2 +
        4 * ((n : ℝ) + 1) * ballRadius ^ 2)) Tfirst Tmatrix H)
    (hballRadius : 0 ≤ ballRadius) (hcenterSiteBound : 0 ≤ centerSiteBound)
    (hfirst : 0 ≤ Tfirst + H) (hmatrix : 0 ≤ Tmatrix + H)
    (hR : 0 ≤ R) (hF : 0 ≤ F)
    (hcenterSite : ∀ x : ℝ,
      (∑ i, hiddenCurve (decodeInitialization sample).1 center x i ^ 2) ≤
        centerSiteBound ^ 2)
    (hcenterAmplitude :
      (∑ k, (center.outputAmplitude k -
        initializationOutputAmplitudeVector n r sample k) ^ 2) ≤ centerAmplitudeEnergy)
    (hrow : ∀ u : Fin r → ℝ,
      (∑ k, (∑ i, u i * (decodeInitialization sample).1.outerWeight k i) ^ 2) ≤
        R * ∑ i, u i ^ 2)
    (hfourth : ∀ u : Fin r → ℝ,
      (∑ k, (∑ i, u i * (decodeInitialization sample).1.outerWeight k i) ^ 4) ≤
        F * (∑ i, u i ^ 2) ^ 2) :
    ∀ parameters, trainableEuclideanDistance center parameters ≤ ballRadius →
      NetworkJacobianEnergyBound (decodeInitialization sample).1 parameters
        (Real.sqrt (1 + (n : ℝ) + ((n : ℝ) + 1) *
          (2 * ((Tfirst + H) ^ 2 + R *
            (2 * ballRadius ^ 2 + 2 * centerAmplitudeEnergy))))) ∧
      PointwiseNetworkHessianBound (decodeInitialization sample).1 parameters
        (2 * Real.sqrt (R * ((n : ℝ) + 1)) + ((n : ℝ) + 1) *
          (Tmatrix + H + Real.sqrt
            (F * (2 * ballRadius ^ 2 + 2 * centerAmplitudeEnergy)))) := by
  have hsiteBoundSq : 0 ≤ 2 * centerSiteBound ^ 2 +
      4 * ((n : ℝ) + 1) * ballRadius ^ 2 := by positivity
  have hsiteRadius : 0 ≤ Real.sqrt (2 * centerSiteBound ^ 2 +
      4 * ((n : ℝ) + 1) * ballRadius ^ 2) := Real.sqrt_nonneg _
  have hcenterEnergy : 0 ≤ centerAmplitudeEnergy := by
    have hsum : 0 ≤ ∑ k, (center.outputAmplitude k -
        initializationOutputAmplitudeVector n r sample k) ^ 2 :=
      Finset.sum_nonneg fun k _ ↦ sq_nonneg _
    linarith
  have hQ : 0 ≤ 2 * ballRadius ^ 2 + 2 * centerAmplitudeEnergy := by positivity
  have hsite : ∀ parameters,
      trainableEuclideanDistance center parameters ≤ ballRadius →
      ∀ x : ℝ,
        (∑ i, hiddenCurve (decodeInitialization sample).1 parameters x i ^ 2) ≤
          (Real.sqrt (2 * centerSiteBound ^ 2 +
            4 * ((n : ℝ) + 1) * ballRadius ^ 2)) ^ 2 := by
    intro parameters hparameters x
    have henergy := hiddenCurve_trainableBall_energy_le_of_centerEnergy
      (decodeInitialization sample).1 center parameters ballRadius (centerSiteBound ^ 2) x
      hballRadius (hcenterSite x) hparameters
    calc
      _ ≤ 2 * centerSiteBound ^ 2 + 4 * ((n : ℝ) + 1) * ballRadius ^ 2 := henergy
      _ = (Real.sqrt (2 * centerSiteBound ^ 2 +
          4 * ((n : ℝ) + 1) * ballRadius ^ 2)) ^ 2 := by
        rw [Real.sq_sqrt hsiteBoundSq]
  have hamp : ∀ parameters,
      trainableEuclideanDistance center parameters ≤ ballRadius →
      (∑ k, (parameters.outputAmplitude k -
        initializationOutputAmplitudeVector n r sample k) ^ 2) ≤
          2 * ballRadius ^ 2 + 2 * centerAmplitudeEnergy := by
    intro parameters hparameters
    exact outputAmplitudeEnergy_trainableBall_le center parameters
      (initializationOutputAmplitudeVector n r sample) ballRadius centerAmplitudeEnergy
      hballRadius hcenterAmplitude hparameters
  intro parameters hparameters
  have hJ := networkJacobianEnergyBound_on_trainableBall_of_firstFieldEvent
    sample center ballRadius
    (Real.sqrt (2 * centerSiteBound ^ 2 +
      4 * ((n : ℝ) + 1) * ballRadius ^ 2)) Tfirst H R
    (2 * ballRadius ^ 2 + 2 * centerAmplitudeEnergy)
    hgood.1 hfirst hR hQ hrow (fun p hp x _ ↦ hsite p hp x) hamp
  have hH := pointwiseNetworkHessianBound_on_trainableBall_of_matrixFieldEvent
    sample center ballRadius
    (Real.sqrt (2 * centerSiteBound ^ 2 +
      4 * ((n : ℝ) + 1) * ballRadius ^ 2)) Tfirst Tmatrix H R F
    (2 * ballRadius ^ 2 + 2 * centerAmplitudeEnergy)
    hgood hR hF hQ hmatrix hrow hfourth hsite hamp
  exact ⟨hJ parameters hparameters, hH parameters hparameters⟩

/-- Hidden-site radius at the first post-entry iterate, obtained from the
full-entry hidden-coordinate cap and the exact first-kick distance. -/
def initializedPostEntryCenterHiddenSiteRadius
    (n r : ℕ) (H kickRadius : ℝ) : ℝ :=
  Real.sqrt (2 * (r : ℝ) * (((n : ℝ) + 1) * H) ^ 2 +
    4 * ((n : ℝ) + 1) * kickRadius ^ 2)

/-- Hidden-site radius on a trainable ball around the first post-entry iterate. -/
def initializedPostEntryBallHiddenSiteRadius
    (n r : ℕ) (H kickRadius ballRadius : ℝ) : ℝ :=
  Real.sqrt (2 * initializedPostEntryCenterHiddenSiteRadius n r H kickRadius ^ 2 +
    4 * ((n : ℝ) + 1) * ballRadius ^ 2)

/-- Amplitude energy on a ball around the first kick, measured from the
initialized amplitude vector. -/
def initializedPostEntryBallAmplitudeEnergy (kickRadius ballRadius : ℝ) : ℝ :=
  2 * ballRadius ^ 2 + 2 * (2 * kickRadius ^ 2)

/-- The deterministic geometry in Proposition `prop: regularity ball` reduces
the selected radius fit to a polynomial bound on the first kick. -/
theorem initializedPostEntryBallHiddenSiteRadius_le_two_mul_pow_five_of_kickCap
    {n r : ℕ} (hn : 40 ≤ n) (H kickRadius ballRadius : ℝ)
    (hH0 : 0 ≤ H) (hH : H ≤ 2)
    (hrank : (r : ℝ) ≤ 2 * (n : ℝ))
    (hkick0 : 0 ≤ kickRadius) (hkick : kickRadius ≤ (n : ℝ) ^ 4)
    (hball0 : 0 ≤ ballRadius) (hball : ballRadius ≤ (n : ℝ)) :
    initializedPostEntryBallHiddenSiteRadius n r H kickRadius ballRadius ≤
      2 * (n : ℝ) ^ 5 := by
  let N : ℝ := n
  have hN40 : 40 ≤ N := by dsimp [N]; exact_mod_cast hn
  have hN1 : 1 ≤ N := by linarith
  have hrank' : (r : ℝ) ≤ 2 * N := by simpa only [N] using hrank
  have hkick' : kickRadius ≤ N ^ 4 := by simpa only [N] using hkick
  have hball' : ballRadius ≤ N := by simpa only [N] using hball
  have hNplus : N + 1 ≤ 2 * N := by linarith
  have hHfactor : (N + 1) * H ≤ 4 * N := by
    calc
      (N + 1) * H ≤ (2 * N) * 2 := mul_le_mul hNplus hH (by positivity) (by positivity)
      _ = 4 * N := by ring
  have hkickSq : kickRadius ^ 2 ≤ N ^ 8 := by
    calc
      kickRadius ^ 2 ≤ (N ^ 4) ^ 2 :=
        (sq_le_sq₀ hkick0 (by positivity)).2 hkick'
      _ = N ^ 8 := by ring
  have hcenterRad : 0 ≤ 2 * (r : ℝ) * ((N + 1) * H) ^ 2 +
      4 * (N + 1) * kickRadius ^ 2 := by positivity
  have hcenterSq : initializedPostEntryCenterHiddenSiteRadius n r H kickRadius ^ 2 ≤
      72 * N ^ 9 := by
    have hcenterFirst : 2 * (r : ℝ) * ((N + 1) * H) ^ 2 ≤ 64 * N ^ 3 := by
      have h2r : 2 * (r : ℝ) ≤ 4 * N := by nlinarith [hrank']
      have hfactorSq : ((N + 1) * H) ^ 2 ≤ (4 * N) ^ 2 :=
        (sq_le_sq₀ (by positivity) (by positivity)).2 hHfactor
      calc
        _ ≤ (4 * N) * (4 * N) ^ 2 :=
          mul_le_mul h2r hfactorSq (by positivity) (by positivity)
        _ = 64 * N ^ 3 := by ring
    have hcenterSecond : 4 * (N + 1) * kickRadius ^ 2 ≤ 8 * N ^ 9 := by
      calc
        _ ≤ (8 * N) * N ^ 8 :=
          mul_le_mul (by nlinarith [hNplus]) hkickSq (by positivity) (by positivity)
        _ = 8 * N ^ 9 := by ring
    unfold initializedPostEntryCenterHiddenSiteRadius
    rw [Real.sq_sqrt hcenterRad]
    calc
      _ ≤ 64 * N ^ 3 + 8 * N ^ 9 := add_le_add hcenterFirst hcenterSecond
      _ ≤ 72 * N ^ 9 := by
        calc
          _ ≤ 64 * N ^ 9 + 8 * N ^ 9 := by gcongr <;> norm_num
          _ = 72 * N ^ 9 := by ring
  have hballSq : ballRadius ^ 2 ≤ N ^ 2 :=
    (sq_le_sq₀ hball0 (by positivity)).2 hball'
  have hsiteRad : 0 ≤ 2 * initializedPostEntryCenterHiddenSiteRadius n r H kickRadius ^ 2 +
      4 * (N + 1) * ballRadius ^ 2 := by positivity
  have hsiteSq : 2 * initializedPostEntryCenterHiddenSiteRadius n r H kickRadius ^ 2 +
      4 * (N + 1) * ballRadius ^ 2 ≤ 152 * N ^ 9 := by
    have hcenterTerm : 2 * initializedPostEntryCenterHiddenSiteRadius n r H kickRadius ^ 2 ≤
        144 * N ^ 9 := by nlinarith [hcenterSq]
    have hballTerm : 4 * (N + 1) * ballRadius ^ 2 ≤ 8 * N ^ 3 := by
      calc
        _ ≤ (8 * N) * N ^ 2 :=
          mul_le_mul (by nlinarith [hNplus]) hballSq (by positivity) (by positivity)
        _ = 8 * N ^ 3 := by ring
    calc
      _ ≤ 144 * N ^ 9 + 8 * N ^ 3 := add_le_add hcenterTerm hballTerm
      _ ≤ 152 * N ^ 9 := by
        calc
          _ ≤ 144 * N ^ 9 + 8 * N ^ 9 := by gcongr <;> norm_num
          _ = 152 * N ^ 9 := by ring
  have hfinal : 152 * N ^ 9 ≤ (2 * N ^ 5) ^ 2 := by
    have hN38 : 38 ≤ N := by linarith
    calc
      152 * N ^ 9 ≤ 4 * N * N ^ 9 := by
        nlinarith [mul_le_mul_of_nonneg_left hN38 (show 0 ≤ 4 * N ^ 9 by positivity)]
      _ = (2 * N ^ 5) ^ 2 := by ring
  unfold initializedPostEntryBallHiddenSiteRadius
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · exact (hsiteSq.trans hfinal)

/-- The full-entry cap supplies the center bounds required by the sharp
regularity theorem throughout a trainable ball around the actual first kick.
The stochastic input is the common initialized field event on the resulting
hidden-site ball. -/
theorem initializedPostEntryRegularityBounds_on_trainableBall_of_fullEntry
    (target : RealTrigPolynomial) {n r : ℕ}
    (B A W H etaKick etaInfinity ballRadius Tfirst Tmatrix Hfield R F : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hetaKick : 0 ≤ etaKick)
    (hballRadius : 0 ≤ ballRadius) (hfirst : 0 ≤ Tfirst + Hfield)
    (hmatrix : 0 ≤ Tmatrix + Hfield) (hR : 0 ≤ R) (hF : 0 ≤ F)
    (sample : InitializationCoordinate n r → ℝ)
    (hfull : sample ∈ fullEntryEvent n r B A W H)
    (hfield : sample ∈ initializationPostKickCombinedFieldGoodEvent n r
      (initializedPostEntryBallHiddenSiteRadius n r H
        (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W)) ballRadius)
      Tfirst Tmatrix Hfield)
    (hrow : ∀ u : Fin r → ℝ,
      (∑ k, (∑ i, u i * (decodeInitialization sample).1.outerWeight k i) ^ 2) ≤
        R * ∑ i, u i ^ 2)
    (hfourth : ∀ u : Fin r → ℝ,
      (∑ k, (∑ i, u i * (decodeInitialization sample).1.outerWeight k i) ^ 4) ≤
        F * (∑ i, u i ^ 2) ^ 2) :
    ∀ parameters,
      trainableEuclideanDistance
        ((initializedPopulationGradientRun target etaKick etaInfinity sample).postEntryTrajectory 0)
        parameters ≤ ballRadius →
      NetworkJacobianEnergyBound (decodeInitialization sample).1 parameters
        (Real.sqrt (1 + (n : ℝ) + ((n : ℝ) + 1) *
          (2 * ((Tfirst + Hfield) ^ 2 + R *
            initializedPostEntryBallAmplitudeEnergy
              (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W))
              ballRadius)))) ∧
      PointwiseNetworkHessianBound (decodeInitialization sample).1 parameters
        (2 * Real.sqrt (R * ((n : ℝ) + 1)) + ((n : ℝ) + 1) *
          (Tmatrix + Hfield + Real.sqrt (F *
            initializedPostEntryBallAmplitudeEnergy
              (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W))
              ballRadius))) := by
  let fixed := (decodeInitialization sample).1
  let initial := (decodeInitialization sample).2
  let center :=
    (initializedPopulationGradientRun target etaKick etaInfinity sample).postEntryTrajectory 0
  let kickRadius := etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W)
  let centerSiteRadius := initializedPostEntryCenterHiddenSiteRadius n r H kickRadius
  have hkicked := fullEntryEvent_trainableEuclideanDistance_initial_to_postEntry_zero_le
    target B A W H etaKick etaInfinity hB hA hW hetaKick sample hfull
  have hkicked' : trainableEuclideanDistance initial center ≤ kickRadius := by
    simpa only [fixed, initial, center, kickRadius] using hkicked
  have hkickedNonneg : 0 ≤ kickRadius := mul_nonneg hetaKick (Real.sqrt_nonneg _)
  have hcenterRadius : 0 ≤ centerSiteRadius := Real.sqrt_nonneg _
  have hcenterSq : 0 ≤ 2 * (r : ℝ) * (((n : ℝ) + 1) * H) ^ 2 +
      4 * ((n : ℝ) + 1) * kickRadius ^ 2 := by positivity
  have hcenterSite : ∀ x : ℝ,
      (∑ i, hiddenCurve fixed center x i ^ 2) ≤ centerSiteRadius ^ 2 := by
    intro x
    have hinitial := fullEntryEvent_sum_sq_decoded_hiddenCoordinate_le
      B A W H sample hfull x
    have hinitial' :
        (∑ i, hiddenCurve fixed initial x i ^ 2) ≤
          (r : ℝ) * (((n : ℝ) + 1) * H) ^ 2 := by
      simpa only [hiddenCurve, fixed, initial] using hinitial
    have hmove := hiddenCurve_trainableBall_increment_sq_le
      fixed initial center kickRadius x hkickedNonneg hkicked'
    have hpoint (i : Fin r) :
        hiddenCurve fixed center x i = hiddenCurve fixed initial x i +
          (hiddenCurve fixed center x i - hiddenCurve fixed initial x i) := by ring
    have hsum :
        (∑ i, hiddenCurve fixed center x i ^ 2) ≤
          2 * (∑ i, hiddenCurve fixed initial x i ^ 2) +
            2 * (∑ i, (hiddenCurve fixed center x i -
              hiddenCurve fixed initial x i) ^ 2) := by
      calc
        _ ≤ ∑ i, (2 * hiddenCurve fixed initial x i ^ 2 +
            2 * (hiddenCurve fixed center x i - hiddenCurve fixed initial x i) ^ 2) := by
          apply Finset.sum_le_sum
          intro i _
          rw [hpoint i]
          nlinarith [sq_nonneg (hiddenCurve fixed initial x i -
            (hiddenCurve fixed center x i - hiddenCurve fixed initial x i))]
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    calc
      _ ≤ 2 * (∑ i, hiddenCurve fixed initial x i ^ 2) +
          2 * (∑ i, (hiddenCurve fixed center x i -
            hiddenCurve fixed initial x i) ^ 2) := hsum
      _ ≤ 2 * ((r : ℝ) * (((n : ℝ) + 1) * H) ^ 2) +
          2 * (2 * ((n : ℝ) + 1) * kickRadius ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hinitial' (by norm_num))
          (mul_le_mul_of_nonneg_left hmove (by norm_num))
      _ = centerSiteRadius ^ 2 := by
        dsimp only [centerSiteRadius]
        rw [initializedPostEntryCenterHiddenSiteRadius, Real.sq_sqrt hcenterSq]
        ring
  have hcenterAmplitude :
      (∑ k, (center.outputAmplitude k -
        initializationOutputAmplitudeVector n r sample k) ^ 2) ≤
          2 * kickRadius ^ 2 := by
    have hinitialAmplitude :
        (∑ k, (initial.outputAmplitude k -
          initializationOutputAmplitudeVector n r sample k) ^ 2) ≤ 0 := by
      simp [initial, initializationOutputAmplitudeVector, decodeInitialization]
    have hbound := outputAmplitudeEnergy_trainableBall_le initial center
      (initializationOutputAmplitudeVector n r sample) kickRadius 0
      hkickedNonneg hinitialAmplitude hkicked'
    simpa [mul_zero, add_zero] using hbound
  have hfield' : sample ∈ initializationPostKickCombinedFieldGoodEvent n r
      (Real.sqrt (2 * centerSiteRadius ^ 2 +
        4 * ((n : ℝ) + 1) * ballRadius ^ 2)) Tfirst Tmatrix Hfield := by
    simpa only [centerSiteRadius, kickRadius, initializedPostEntryBallHiddenSiteRadius] using
      hfield
  simpa only [fixed, center, kickRadius, initializedPostEntryBallAmplitudeEnergy] using
    networkRegularityBounds_on_trainableBall_of_centerCaps sample center ballRadius
      centerSiteRadius (2 * kickRadius ^ 2) Tfirst Tmatrix Hfield R F hfield'
      hballRadius hcenterRadius hfirst hmatrix hR hF hcenterSite hcenterAmplitude hrow hfourth

private theorem initializationPostKickCombinedFieldGoodEvent_of_largerRadius
    {n r : ℕ} {sample : InitializationCoordinate n r → ℝ}
    {small large Tfirst Tmatrix Hfield : ℝ}
    (hsmall : 0 ≤ small) (hle : small ≤ large)
    (hgood : sample ∈ initializationPostKickCombinedFieldGoodEvent n r large
      Tfirst Tmatrix Hfield) :
    sample ∈ initializationPostKickCombinedFieldGoodEvent n r small
      Tfirst Tmatrix Hfield := by
  change sample ∉ initializationPostKickFirstFieldBallBadEvent n r large Tfirst Hfield ∧
    sample ∉ initializationPostKickMatrixFieldBallBadEvent n r large Tmatrix Hfield at hgood
  change sample ∉ initializationPostKickFirstFieldBallBadEvent n r small Tfirst Hfield ∧
    sample ∉ initializationPostKickMatrixFieldBallBadEvent n r small Tmatrix Hfield
  have hsq : small ^ 2 ≤ large ^ 2 := by nlinarith
  constructor
  · intro hbad
    apply hgood.1
    rcases hbad with ⟨z, u, hz, hu, hvalue⟩
    exact ⟨z, u, hz.trans hsq, hu, hvalue⟩
  · intro hbad
    apply hgood.2
    rcases hbad with ⟨z, u, hz, hu, hvalue⟩
    exact ⟨z, u, hz.trans hsq, hu, hvalue⟩

/-- The selected logarithmic-rank Gaussian quantiles eventually satisfy the
scalar bounds used by Proposition `prop: regularity ball`. -/
theorem eventually_initializedPostEntryRegularityBall_selectedScheduleCaps
    (target : RealTrigPolynomial) {rankScale D : ℝ}
    (hrankScale : 2 ≤ rankScale) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank rankScale n
      let δ := logarithmicTailTolerance n D
      let B := fullEntryGaussianTrainableThreshold n r δ
      let A := fullEntryGaussianTrainableThreshold n r δ
      let W := fullEntryGaussianOuterThreshold n r δ
      let H := fullEntryGaussianTrainableThreshold n r δ
      40 ≤ n ∧
      (r : ℝ) ≤ 2 * (n : ℝ) ∧
      target.coefficientSum ≤ (n : ℝ) ∧
      0 ≤ B ∧ B ≤ 2 ∧ 0 ≤ A ∧ A ≤ 2 ∧
      0 ≤ W ∧ W ≤ 2 ∧ 0 ≤ H ∧ H ≤ 2 := by
  have hB := eventually_fullEntryGaussianTrainableThreshold_logarithmicRank_le_two
    (R := rankScale) (D := D) hD.le
  have hW := eventually_fullEntryGaussianOuterThreshold_logarithmicRank_le_two
    hrankScale hD
  have hrank := eventually_logarithmicHiddenRank_cast_le_two_mul (R := rankScale)
  have htarget : ∀ᶠ n : ℕ in atTop, target.coefficientSum ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop target.coefficientSum)
  filter_upwards [eventually_ge_atTop 40, hB, hW, hrank, htarget]
    with n hn hB hW hrank htarget
  let r := logarithmicHiddenRank rankScale n
  let δ := logarithmicTailTolerance n D
  let B := fullEntryGaussianTrainableThreshold n r δ
  let A := fullEntryGaussianTrainableThreshold n r δ
  let W := fullEntryGaussianOuterThreshold n r δ
  let H := fullEntryGaussianTrainableThreshold n r δ
  refine ⟨hn, ?_, htarget, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [r] using hrank
  · exact Real.sqrt_nonneg _
  · simpa only [B, r, δ] using hB
  · exact Real.sqrt_nonneg _
  · simpa only [A, r, δ] using hB
  · exact Real.sqrt_nonneg _
  · simpa only [W, r, δ] using hW
  · exact Real.sqrt_nonneg _
  · simpa only [H, r, δ] using hB

set_option maxHeartbeats 1000000 in
/-- The literal first-kick and stopped-radius schedules in `lem: final scalar
check` eventually fit the coarse scalar caps consumed by the regularity-ball
bridge.  The energy argument is uniform for `epsilon ≤ E ≤ energyCap`. -/
theorem eventually_paperRegularityBall_selectedKickAndRadiusCaps
    {rankScale Q lambda zeta energyCap : ℝ}
    (hrankScale : 2 ≤ rankScale) (henergyCap : 0 < energyCap) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank rankScale n
      let ell := Real.log (n : ℝ)
      let epsilon := logarithmicTailTolerance n zeta
      let nmu := (n : ℝ) * ell ^ (-(Q + lambda))
      etaKick n r (ell ^ lambda) ≤ 1 ∧
        ∀ E, epsilon ≤ E → E ≤ energyCap →
          0 ≤ paperStoppedRadius E epsilon nmu ∧
            paperStoppedRadius E epsilon nmu ≤ (n : ℝ) := by
  have hrankOne : ∀ᶠ n : ℕ in atTop, 1 ≤ logarithmicHiddenRank rankScale n :=
    (tendsto_logarithmicHiddenRank_atTop (by linarith : 0 < rankScale)).eventually
      (eventually_ge_atTop 1)
  have hrankSub := eventually_logarithmicHiddenRank_cast_le_fortiethPower rankScale
  have hexpSub := eventually_abs_log_rpow_le_fortiethPower lambda
  have hzetaSub := eventually_abs_log_rpow_le_fortiethPower zeta
  have hkSub := eventually_abs_log_rpow_le_fortiethPower (Q + lambda)
  have hellSub := eventually_abs_log_rpow_le_fortiethPower 1
  have hnCap : ∀ᶠ n : ℕ in atTop, 8 * energyCap ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (8 * energyCap))
  filter_upwards [eventually_ge_atTop (40 : ℕ), hrankOne, hrankSub, hexpSub,
    hzetaSub, hkSub, hellSub, hnCap] with n hn hrankOne hrankSub hexpSub hzetaSub
      hkSub hellSub hnCap
  let r := logarithmicHiddenRank rankScale n
  let ell := Real.log (n : ℝ)
  let epsilon := logarithmicTailTolerance n zeta
  let nmu := (n : ℝ) * ell ^ (-(Q + lambda))
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hnrealOne : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hellpos : 0 < ell := by
    dsimp [ell]
    exact Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hrankOne' : 1 ≤ r := by simpa only [r] using hrankOne
  have hrankSmall : (r : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 40) := by
    simpa only [r] using hrankSub
  have hrankOneReal : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrankOne'
  have hroot : Real.sqrt (r : ℝ) ≤ (r : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith [hrankOneReal]
  have hrootSmall : Real.sqrt (r : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 40) :=
    hroot.trans hrankSmall
  have hexpNonneg : 0 ≤ ell ^ lambda := Real.rpow_nonneg hellpos.le _
  have hexpSmall : ell ^ lambda ≤ (n : ℝ) ^ ((1 : ℝ) / 40) := by
    simpa only [ell, abs_of_nonneg hexpNonneg] using hexpSub
  have hnPowProduct :
      (n : ℝ) ^ ((1 : ℝ) / 40) * (n : ℝ) ^ ((1 : ℝ) / 40) =
        (n : ℝ) ^ ((1 : ℝ) / 20) := by
    rw [← Real.rpow_add hnreal]
    congr 1
    norm_num
  have hnPowLe : (n : ℝ) ^ ((1 : ℝ) / 20) ≤ (n : ℝ) := by
    have hpow := Real.rpow_le_rpow_of_exponent_le hnrealOne
      (show (1 : ℝ) / 20 ≤ 1 by norm_num)
    simpa only [Real.rpow_one] using hpow
  have hkickNumerator :
      Real.sqrt (r : ℝ) * ell ^ lambda ≤ (n : ℝ) := by
    calc
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / 40) * (n : ℝ) ^ ((1 : ℝ) / 40) :=
        mul_le_mul hrootSmall hexpSmall hexpNonneg (by positivity)
      _ = (n : ℝ) ^ ((1 : ℝ) / 20) := hnPowProduct
      _ ≤ (n : ℝ) := hnPowLe
  have hkick : etaKick n r (ell ^ lambda) ≤ 1 := by
    unfold etaKick
    apply (div_le_iff₀ hnreal).2
    simpa only [one_mul] using hkickNumerator
  have hlogPower : 0 ≤ ell ^ (Q + lambda) := Real.rpow_nonneg hellpos.le _
  have hlogPowerSmall : ell ^ (Q + lambda) ≤ (n : ℝ) ^ ((1 : ℝ) / 40) := by
    simpa only [ell, abs_of_nonneg hlogPower] using hkSub
  have hzetaPower : 0 ≤ ell ^ zeta := Real.rpow_nonneg hellpos.le _
  have hzetaPowerSmall : ell ^ zeta ≤ (n : ℝ) ^ ((1 : ℝ) / 40) := by
    simpa only [ell, abs_of_nonneg hzetaPower] using hzetaSub
  have hellSmall : ell ≤ (n : ℝ) ^ ((1 : ℝ) / 40) := by
    have hpow : 0 ≤ ell ^ (1 : ℝ) := Real.rpow_nonneg hellpos.le _
    simpa only [ell, Real.rpow_one, abs_of_nonneg hellpos.le] using hellSub
  have hepsilonPos : 0 < epsilon := by
    dsimp only [epsilon]
    exact logarithmicTailTolerance_pos (by omega) zeta
  have hepsilonInv : epsilon⁻¹ = ell ^ zeta := by
    dsimp only [epsilon, logarithmicTailTolerance]
    rw [Real.rpow_neg hellpos.le]
    simp
  have hnmuPos : 0 < nmu := by
    dsimp only [nmu]
    exact mul_pos hnreal (Real.rpow_pos_of_pos hellpos _)
  have hlogRatio : ∀ E, epsilon ≤ E → E ≤ energyCap →
      0 ≤ Real.log (2 * E / epsilon) ∧
        Real.log (2 * E / epsilon) ≤ 2 * energyCap * (n : ℝ) ^ ((1 : ℝ) / 40) := by
    intro E hEmin hEcap
    have hEpos : 0 < E := lt_of_lt_of_le hepsilonPos hEmin
    have hratioPos : 0 < 2 * E / epsilon := by positivity
    have hratioOne : 1 ≤ 2 * E / epsilon := by
      apply (le_div_iff₀ hepsilonPos).2
      nlinarith
    have hratioEq : 2 * E / epsilon = 2 * E * ell ^ zeta := by
      rw [div_eq_mul_inv, hepsilonInv]
    have hratioCap : 2 * E / epsilon ≤ 2 * energyCap * (n : ℝ) ^ ((1 : ℝ) / 40) := by
      rw [hratioEq]
      have hmul := mul_le_mul hEcap hzetaPowerSmall hzetaPower henergyCap.le
      calc
        2 * E * ell ^ zeta = 2 * (E * ell ^ zeta) := by ring
        _ ≤ 2 * (energyCap * (n : ℝ) ^ ((1 : ℝ) / 40)) :=
          mul_le_mul_of_nonneg_left hmul (by norm_num)
        _ = 2 * energyCap * (n : ℝ) ^ ((1 : ℝ) / 40) := by ring
    refine ⟨Real.log_nonneg hratioOne, ?_⟩
    exact (Real.log_le_self hratioPos.le).trans hratioCap
  have hratioScale : nmu = (n : ℝ) / ell ^ (Q + lambda) := by
    dsimp only [nmu]
    rw [Real.rpow_neg hellpos.le]
    ring
  have hradiusSq : ∀ E, epsilon ≤ E → E ≤ energyCap →
      paperStoppedRadius E epsilon nmu ^ 2 ≤ (n : ℝ) ^ 2 := by
    intro E hEmin hEcap
    have hEpos : 0 < E := lt_of_lt_of_le hepsilonPos hEmin
    have hlog := (hlogRatio E hEmin hEcap).1
    have hlogUpper := (hlogRatio E hEmin hEcap).2
    have hformula := paperStoppedRadius_sq hEpos.le hnmuPos hlog
    have hKpos : 0 < ell ^ (Q + lambda) := Real.rpow_pos_of_pos hellpos _
    have hratio :
        32 * E / nmu * Real.log (2 * E / epsilon) =
          (32 * E * ell ^ (Q + lambda) / (n : ℝ)) *
            Real.log (2 * E / epsilon) := by
      rw [hratioScale]
      field_simp [hnreal.ne', hKpos.ne']
    rw [hformula, hratio]
    have hcoefficient :
        32 * E * ell ^ (Q + lambda) / (n : ℝ) ≤
          32 * energyCap * (n : ℝ) ^ ((1 : ℝ) / 40) / (n : ℝ) := by
      apply div_le_div_of_nonneg_right _ hnreal.le
      have hmul := mul_le_mul hEcap hlogPowerSmall hlogPower henergyCap.le
      calc
        32 * E * ell ^ (Q + lambda) = 32 * (E * ell ^ (Q + lambda)) := by ring
        _ ≤ 32 * (energyCap * (n : ℝ) ^ ((1 : ℝ) / 40)) :=
          mul_le_mul_of_nonneg_left hmul (by norm_num)
        _ = 32 * energyCap * (n : ℝ) ^ ((1 : ℝ) / 40) := by ring
    have hcoeffNonneg : 0 ≤ 32 * E * ell ^ (Q + lambda) / (n : ℝ) := by positivity
    have hcoeffCapNonneg :
        0 ≤ 32 * energyCap * (n : ℝ) ^ ((1 : ℝ) / 40) / (n : ℝ) := by positivity
    have hproduct := mul_le_mul hcoefficient hlogUpper hlog hcoeffCapNonneg
    have hpowprod :
        (n : ℝ) ^ ((1 : ℝ) / 40) * (n : ℝ) ^ ((1 : ℝ) / 40) =
          (n : ℝ) ^ ((1 : ℝ) / 20) := hnPowProduct
    have hpowratio : (n : ℝ) ^ ((1 : ℝ) / 20) / (n : ℝ) ≤ 1 :=
      (div_le_iff₀ hnreal).2 (by nlinarith [hnPowLe])
    have hconstant :
        (32 * energyCap * (n : ℝ) ^ ((1 : ℝ) / 40) / (n : ℝ)) *
            (2 * energyCap * (n : ℝ) ^ ((1 : ℝ) / 40)) ≤ 64 * energyCap ^ 2 := by
      calc
        _ = 64 * energyCap ^ 2 *
            (((n : ℝ) ^ ((1 : ℝ) / 40) * (n : ℝ) ^ ((1 : ℝ) / 40)) /
              (n : ℝ)) := by ring
        _ = 64 * energyCap ^ 2 * ((n : ℝ) ^ ((1 : ℝ) / 20) / (n : ℝ)) := by
          rw [hnPowProduct]
        _ ≤ 64 * energyCap ^ 2 := by
          exact (mul_le_mul_of_nonneg_left hpowratio (by positivity)).trans_eq (by ring)
    have hfinal : 64 * energyCap ^ 2 ≤ (n : ℝ) ^ 2 := by
      have hnCap' : 8 * energyCap ≤ (n : ℝ) := by simpa using hnCap
      have hsquare := (sq_le_sq₀ (by positivity : 0 ≤ 8 * energyCap)
        (by positivity : 0 ≤ (n : ℝ))).2 hnCap'
      nlinarith [hsquare]
    exact hproduct.trans (hconstant.trans hfinal)
  refine ⟨hkick, ?_⟩
  intro E hEmin hEcap
  refine ⟨paperStoppedRadius_nonneg E epsilon nmu, ?_⟩
  have hsquares := hradiusSq E hEmin hEcap
  exact (sq_le_sq₀ (paperStoppedRadius_nonneg E epsilon nmu) (Nat.cast_nonneg n)).mp
    hsquares

/-- The actual choices from `lem: final scalar check` fit the scalar
caps used in Proposition `prop: regularity ball`.  Here `Q`, `lambda`, the
anchor exponent, and the rank exponent are substituted from the manuscript's
selected ledger; the stopped-radius estimate is uniform over the entry-energy
range `epsilon ≤ E ≤ energyCap`. -/
theorem eventually_paperRegularityBall_selectedLedgerCaps
    {zeta Keff Ktgt Ksh deltaExp energyCap : ℝ}
    (hzeta : 0 < zeta) (hKeff : 0 ≤ Keff) (hKtgt : 0 ≤ Ktgt)
    (hKsh : 0 ≤ Ksh) (hdelta : 0 < deltaExp) (henergyCap : 0 < energyCap) :
    ∀ᶠ n : ℕ in atTop,
      let Q := selectedQExponent zeta Keff deltaExp
      let lambda := selectedLambdaExponent zeta Ktgt Ksh deltaExp
      let Kanc := selectedAnchorExponent lambda
      let R := selectedRankExponent Kanc Q lambda zeta deltaExp
      let r := logarithmicHiddenRank R n
      let ell := Real.log (n : ℝ)
      let epsilon := logarithmicTailTolerance n zeta
      let nmu := (n : ℝ) * ell ^ (-(Q + lambda))
      etaKick n r (ell ^ lambda) ≤ 1 ∧
        ∀ E, epsilon ≤ E → E ≤ energyCap →
          0 ≤ paperStoppedRadius E epsilon nmu ∧
            paperStoppedRadius E epsilon nmu ≤ (n : ℝ) := by
  have hQ : 0 < selectedQExponent zeta Keff deltaExp :=
    selectedQExponent_pos hzeta.le hKeff hdelta
  have hlambda :
      0 < selectedLambdaExponent zeta Ktgt Ksh deltaExp :=
    selectedLambdaExponent_pos hzeta.le hKtgt hKsh hdelta
  have hKanc :
      1 ≤ selectedAnchorExponent
        (selectedLambdaExponent zeta Ktgt Ksh deltaExp) := le_max_left _ _
  have hR : 2 ≤ selectedRankExponent
      (selectedAnchorExponent (selectedLambdaExponent zeta Ktgt Ksh deltaExp))
      (selectedQExponent zeta Keff deltaExp)
      (selectedLambdaExponent zeta Ktgt Ksh deltaExp) zeta deltaExp := by
    simp only [selectedRankExponent]
    linarith
  have hgeneric := eventually_paperRegularityBall_selectedKickAndRadiusCaps
    (rankScale := selectedRankExponent
      (selectedAnchorExponent (selectedLambdaExponent zeta Ktgt Ksh deltaExp))
      (selectedQExponent zeta Keff deltaExp)
      (selectedLambdaExponent zeta Ktgt Ksh deltaExp) zeta deltaExp)
    (Q := selectedQExponent zeta Keff deltaExp)
    (lambda := selectedLambdaExponent zeta Ktgt Ksh deltaExp)
    (zeta := zeta) (energyCap := energyCap) hR henergyCap
  simpa only [selectedQExponent, selectedLambdaExponent,
    selectedAnchorExponent, selectedRankExponent] using hgeneric

/-- The scheduled analytic-core, derivative-field, and row-moment events
instantiate Proposition `prop: regularity ball` on the first post-entry ball.
The scalar schedule supplies the first-kick polynomial cap; no event is
strengthened by assumption. -/
theorem initializedPostEntryRegularityBounds_on_trainableBall_of_scheduledNetGoodEvent_of_centerAmplitudeEnergy_withRowEnergy
    (target : RealTrigPolynomial) {n d L netN : ℕ} (rankScale D : ℝ)
    (B A W H coreRadius step epsilonNet scoreRadius
      etaKick etaInfinity ballRadius centerAmplitudeEnergy : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH0 : 0 ≤ H)
    (hetaKick : 0 ≤ etaKick)
    (hballRadius : 0 ≤ ballRadius)
    (hn : 40 ≤ n) (hBcap : B ≤ 2) (hAcap : A ≤ 2) (hWcap : W ≤ 2)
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
          centerAmplitudeEnergy)
    (Rrow : ℝ) (hRrow : 0 ≤ Rrow)
    (hrow : ∀ u : Fin (logarithmicHiddenRank rankScale n) → ℝ,
      (∑ k, (∑ i, u i * (decodeInitialization sample).1.outerWeight k i) ^ 2) ≤
        Rrow * ∑ i, u i ^ 2) :
    ∀ parameters,
      trainableEuclideanDistance
        ((initializedPopulationGradientRun target etaKick etaInfinity sample).postEntryTrajectory 0)
        parameters ≤ ballRadius →
      NetworkJacobianEnergyBound (decodeInitialization sample).1 parameters
        (Real.sqrt (1 + (n : ℝ) + ((n : ℝ) + 1) *
          (2 * ((postKickFirstFieldGaussianGridThreshold n D + 1 / (n : ℝ)) ^ 2 +
            Rrow * (2 * ballRadius ^ 2 + 2 * centerAmplitudeEnergy))))) ∧
      PointwiseNetworkHessianBound (decodeInitialization sample).1 parameters
        (2 * Real.sqrt (Rrow * ((n : ℝ) + 1)) + ((n : ℝ) + 1) *
          (postKickMatrixFieldGaussianGridThreshold n
              (logarithmicHiddenRank rankScale n) D + 1 / (n : ℝ) +
            Real.sqrt ((2 * (n : ℝ) /
              (logarithmicHiddenRank rankScale n : ℝ) ^ 2) *
              (2 * ballRadius ^ 2 + 2 * centerAmplitudeEnergy)))) := by
  let r := logarithmicHiddenRank rankScale n
  let fixed := (decodeInitialization sample).1
  let initial := (decodeInitialization sample).2
  let center :=
    (initializedPopulationGradientRun target etaKick etaInfinity sample).postEntryTrajectory 0
  let kickRadius := etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W)
  let centerSiteRadius := initializedPostEntryCenterHiddenSiteRadius n r H kickRadius
  let Tfirst := postKickFirstFieldGaussianGridThreshold n D
  let Tmatrix := postKickMatrixFieldGaussianGridThreshold n r D
  let Hfield := 1 / (n : ℝ)
  let Ffourth := 2 * (n : ℝ) / (r : ℝ) ^ 2
  have hfull : sample ∈ fullEntryEvent n r B A W H :=
    (mem_initializationPostKickAnalyticCurveNetGoodEvent hnet).1
  have hevents := initializationPostKickRegularityBallScheduledGoodEvent_elim hgood
  have hkicked := fullEntryEvent_trainableEuclideanDistance_initial_to_postEntry_zero_le
    target B A W H etaKick etaInfinity hB hA hW hetaKick sample hfull
  have hkicked' : trainableEuclideanDistance initial center ≤ kickRadius := by
    simpa only [initial, center, kickRadius, r] using hkicked
  have hkickedNonneg : 0 ≤ kickRadius := mul_nonneg hetaKick (Real.sqrt_nonneg _)
  have hcenterSq : 0 ≤ 2 * (r : ℝ) * (((n : ℝ) + 1) * H) ^ 2 +
      4 * ((n : ℝ) + 1) * kickRadius ^ 2 := by positivity
  have hcenterSite : ∀ x : ℝ,
      (∑ i, hiddenCurve fixed center x i ^ 2) ≤ centerSiteRadius ^ 2 := by
    intro x
    have hinitial := fullEntryEvent_sum_sq_decoded_hiddenCoordinate_le
      B A W H sample hfull x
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
            2 * (∑ i, (hiddenCurve fixed center x i -
              hiddenCurve fixed initial x i) ^ 2) := by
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
      _ = centerSiteRadius ^ 2 := by
        dsimp only [centerSiteRadius]
        rw [initializedPostEntryCenterHiddenSiteRadius, Real.sq_sqrt hcenterSq]
        ring
  have hcenterAmplitude' :
      (∑ k, (center.outputAmplitude k -
        initializationOutputAmplitudeVector n r sample k) ^ 2) ≤ centerAmplitudeEnergy := by
    simpa only [center, r] using hcenterAmplitude
  have hkickRoot := sqrt_fullEntryGradientNormSqCap_le_pow_four_of_caps
    target hn B A W hB hBcap hA hAcap hW hWcap hrank htarget
  have hkickCap : kickRadius ≤ (n : ℝ) ^ 4 := by
    dsimp [kickRadius]
    calc
      _ ≤ 1 * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) :=
        mul_le_mul_of_nonneg_right hetaKickCap (Real.sqrt_nonneg _)
      _ ≤ (n : ℝ) ^ 4 := by simpa [r] using hkickRoot
  have hsiteRadiusCap := initializedPostEntryBallHiddenSiteRadius_le_two_mul_pow_five_of_kickCap
    hn H kickRadius ballRadius hH0 hHcap hrank hkickedNonneg
      hkickCap hballRadius hballRadiusCap
  have hfieldRadius : 0 ≤ initializedPostEntryBallHiddenSiteRadius n r H kickRadius ballRadius :=
    Real.sqrt_nonneg _
  have hfield := initializationPostKickCombinedFieldGoodEvent_of_largerRadius
    hfieldRadius hsiteRadiusCap hevents.1
  have hmoments := initializationOuterRowFourthConcreteGoodEvent_bounds sample hevents.2
  have hfirst : 0 ≤ Tfirst + Hfield :=
    add_nonneg (postKickFirstFieldGaussianGridThreshold_nonneg n D) (by positivity)
  have hmatrix : 0 ≤ Tmatrix + Hfield :=
    add_nonneg (postKickMatrixFieldGaussianGridThreshold_nonneg n r D) (by positivity)
  have hR : 0 ≤ Rrow := hRrow
  have hF : 0 ≤ Ffourth := by dsimp [Ffourth]; positivity
  have hregularity := networkRegularityBounds_on_trainableBall_of_centerCaps
    sample center ballRadius centerSiteRadius centerAmplitudeEnergy Tfirst Tmatrix Hfield
    Rrow Ffourth hfield hballRadius (Real.sqrt_nonneg _) hfirst hmatrix hR hF
    hcenterSite hcenterAmplitude' hrow hmoments.2
  simpa [r, fixed, center, Tfirst, Tmatrix, Hfield, Ffourth] using hregularity

/-- Compatibility wrapper for callers that already provide the stronger
analytic-core event.  The regularity proof itself only needs its net-good
component; source alignment is not used here. -/
theorem initializedPostEntryRegularityBounds_on_trainableBall_of_scheduledEvent_of_centerAmplitudeEnergy_withRowEnergy
    (target : RealTrigPolynomial) {n d L netN : ℕ} (rankScale D : ℝ)
    (B A W H coreRadius step epsilonNet scoreRadius residualFloor sourceRadius
      etaKick etaInfinity ballRadius centerAmplitudeEnergy : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH0 : 0 ≤ H)
    (hetaKick : 0 ≤ etaKick)
    (hballRadius : 0 ≤ ballRadius)
    (hn : 40 ≤ n) (hBcap : B ≤ 2) (hAcap : A ≤ 2) (hWcap : W ≤ 2)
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
          centerAmplitudeEnergy)
    (Rrow : ℝ) (hRrow : 0 ≤ Rrow)
    (hrow : ∀ u : Fin (logarithmicHiddenRank rankScale n) → ℝ,
      (∑ k, (∑ i, u i * (decodeInitialization sample).1.outerWeight k i) ^ 2) ≤
        Rrow * ∑ i, u i ^ 2) :
    ∀ parameters,
      trainableEuclideanDistance
        ((initializedPopulationGradientRun target etaKick etaInfinity sample).postEntryTrajectory 0)
        parameters ≤ ballRadius →
      NetworkJacobianEnergyBound (decodeInitialization sample).1 parameters
        (Real.sqrt (1 + (n : ℝ) + ((n : ℝ) + 1) *
          (2 * ((postKickFirstFieldGaussianGridThreshold n D + 1 / (n : ℝ)) ^ 2 +
            Rrow * (2 * ballRadius ^ 2 + 2 * centerAmplitudeEnergy))))) ∧
      PointwiseNetworkHessianBound (decodeInitialization sample).1 parameters
        (2 * Real.sqrt (Rrow * ((n : ℝ) + 1)) + ((n : ℝ) + 1) *
          (postKickMatrixFieldGaussianGridThreshold n
              (logarithmicHiddenRank rankScale n) D + 1 / (n : ℝ) +
            Real.sqrt ((2 * (n : ℝ) /
              (logarithmicHiddenRank rankScale n : ℝ) ^ 2) *
              (2 * ballRadius ^ 2 + 2 * centerAmplitudeEnergy)))) := by
  exact initializedPostEntryRegularityBounds_on_trainableBall_of_scheduledNetGoodEvent_of_centerAmplitudeEnergy_withRowEnergy
    target rankScale D B A W H coreRadius step epsilonNet scoreRadius etaKick etaInfinity
    ballRadius centerAmplitudeEnergy hB hA hW hH0 hetaKick hballRadius hn hBcap hAcap
    hWcap hHcap hrank htarget hetaKickCap hballRadiusCap sample hcore.1.1 hgood
    hcenterAmplitude Rrow hRrow hrow

/-- The scheduled regularity estimate with the original row-energy cap `n`.
This compatibility interface keeps existing callers unchanged. -/
theorem initializedPostEntryRegularityBounds_on_trainableBall_of_scheduledEvent_of_centerAmplitudeEnergy
    (target : RealTrigPolynomial) {n d L netN : ℕ} (rankScale D : ℝ)
    (B A W H coreRadius step epsilonNet scoreRadius residualFloor sourceRadius
      etaKick etaInfinity ballRadius centerAmplitudeEnergy : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH0 : 0 ≤ H)
    (hetaKick : 0 ≤ etaKick)
    (hballRadius : 0 ≤ ballRadius)
    (hn : 40 ≤ n) (hBcap : B ≤ 2) (hAcap : A ≤ 2) (hWcap : W ≤ 2)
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
    ∀ parameters,
      trainableEuclideanDistance
        ((initializedPopulationGradientRun target etaKick etaInfinity sample).postEntryTrajectory 0)
        parameters ≤ ballRadius →
      NetworkJacobianEnergyBound (decodeInitialization sample).1 parameters
        (Real.sqrt (1 + (n : ℝ) + ((n : ℝ) + 1) *
          (2 * ((postKickFirstFieldGaussianGridThreshold n D + 1 / (n : ℝ)) ^ 2 +
            (n : ℝ) * (2 * ballRadius ^ 2 + 2 * centerAmplitudeEnergy))))) ∧
      PointwiseNetworkHessianBound (decodeInitialization sample).1 parameters
        (2 * Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) + ((n : ℝ) + 1) *
          (postKickMatrixFieldGaussianGridThreshold n
              (logarithmicHiddenRank rankScale n) D + 1 / (n : ℝ) +
            Real.sqrt ((2 * (n : ℝ) /
              (logarithmicHiddenRank rankScale n : ℝ) ^ 2) *
              (2 * ballRadius ^ 2 + 2 * centerAmplitudeEnergy)))) := by
  let r := logarithmicHiddenRank rankScale n
  have hrow : ∀ u : Fin r → ℝ,
      (∑ k, (∑ i, u i * (decodeInitialization sample).1.outerWeight k i) ^ 2) ≤
        (n : ℝ) * ∑ i, u i ^ 2 := by
    exact (initializationOuterRowFourthConcreteGoodEvent_bounds sample
      (initializationPostKickRegularityBallScheduledGoodEvent_elim hgood).2).1
  simpa only [r] using
    initializedPostEntryRegularityBounds_on_trainableBall_of_scheduledEvent_of_centerAmplitudeEnergy_withRowEnergy
      target rankScale D B A W H coreRadius step epsilonNet scoreRadius residualFloor
      sourceRadius etaKick etaInfinity ballRadius centerAmplitudeEnergy hB hA hW hH0
      hetaKick hballRadius hn hBcap hAcap hWcap hHcap hrank htarget hetaKickCap
      hballRadiusCap sample hcore hgood hcenterAmplitude (n : ℝ)
      (Nat.cast_nonneg n) hrow

/-- The row-fourth event also gives the sharp aggregate projected-row bound
`2n/r`; this version feeds that bound into the paper's same regularity lemmas. -/
theorem initializedPostEntryRegularityBounds_on_trainableBall_of_scheduledNetGoodEvent_of_centerAmplitudeEnergy_sharpRows
    (target : RealTrigPolynomial) {n d L netN : ℕ} (rankScale D : ℝ)
    (B A W H coreRadius step epsilonNet scoreRadius
      etaKick etaInfinity ballRadius centerAmplitudeEnergy : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH0 : 0 ≤ H)
    (hetaKick : 0 ≤ etaKick)
    (hballRadius : 0 ≤ ballRadius)
    (hn : 40 ≤ n) (hBcap : B ≤ 2) (hAcap : A ≤ 2) (hWcap : W ≤ 2)
    (hHcap : H ≤ 2)
    (hrank : (logarithmicHiddenRank rankScale n : ℝ) ≤ 2 * (n : ℝ))
    (htarget : target.coefficientSum ≤ (n : ℝ)) (hetaKickCap : etaKick ≤ 1)
    (hballRadiusCap : ballRadius ≤ (n : ℝ))
    (sample : InitializationCoordinate n (logarithmicHiddenRank rankScale n) → ℝ)
    (hnet : sample ∈ initializationPostKickAnalyticCurveNetGoodEvent
      n (logarithmicHiddenRank rankScale n) d L netN B A W H coreRadius step epsilonNet)
    (hgood : sample ∈ initializationPostKickRegularityBallScheduledGoodEvent
      rankScale D n)
    (hr : 0 < logarithmicHiddenRank rankScale n)
    (hcenterAmplitude :
      (∑ k, (((initializedPopulationGradientRun target etaKick etaInfinity sample).postEntryTrajectory
        0).outputAmplitude k -
        initializationOutputAmplitudeVector n (logarithmicHiddenRank rankScale n) sample k) ^ 2) ≤
          centerAmplitudeEnergy) :
    ∀ parameters,
      trainableEuclideanDistance
        ((initializedPopulationGradientRun target etaKick etaInfinity sample).postEntryTrajectory 0)
        parameters ≤ ballRadius →
      NetworkJacobianEnergyBound (decodeInitialization sample).1 parameters
        (Real.sqrt (1 + (n : ℝ) + ((n : ℝ) + 1) *
          (2 * ((postKickFirstFieldGaussianGridThreshold n D + 1 / (n : ℝ)) ^ 2 +
            (2 * (n : ℝ) / (logarithmicHiddenRank rankScale n : ℝ)) *
              (2 * ballRadius ^ 2 + 2 * centerAmplitudeEnergy))))) ∧
      PointwiseNetworkHessianBound (decodeInitialization sample).1 parameters
        (2 * Real.sqrt (((2 * (n : ℝ) /
          (logarithmicHiddenRank rankScale n : ℝ)) * ((n : ℝ) + 1))) +
          ((n : ℝ) + 1) *
            (postKickMatrixFieldGaussianGridThreshold n
                (logarithmicHiddenRank rankScale n) D + 1 / (n : ℝ) +
              Real.sqrt ((2 * (n : ℝ) /
                (logarithmicHiddenRank rankScale n : ℝ) ^ 2) *
                (2 * ballRadius ^ 2 + 2 * centerAmplitudeEnergy)))) := by
  let r := logarithmicHiddenRank rankScale n
  have hrow : ∀ u : Fin r → ℝ,
      (∑ k, (∑ i, u i * (decodeInitialization sample).1.outerWeight k i) ^ 2) ≤
        (2 * (n : ℝ) / (r : ℝ)) * ∑ i, u i ^ 2 := by
    simpa only [r] using
      initializationPostKickRegularityBallScheduledGoodEvent_projectedRowEnergy hgood
        (by simpa only [r] using hr)
  have hRrow : 0 ≤ 2 * (n : ℝ) / (r : ℝ) :=
    div_nonneg (by positivity) (Nat.cast_nonneg r)
  simpa only [r] using
    initializedPostEntryRegularityBounds_on_trainableBall_of_scheduledNetGoodEvent_of_centerAmplitudeEnergy_withRowEnergy
      target rankScale D B A W H coreRadius step epsilonNet scoreRadius etaKick etaInfinity
      ballRadius centerAmplitudeEnergy hB hA hW hH0
      hetaKick hballRadius hn hBcap hAcap hWcap hHcap hrank htarget hetaKickCap
      hballRadiusCap sample hnet hgood hcenterAmplitude (2 * (n : ℝ) / (r : ℝ))
      hRrow hrow

/-- Compatibility wrapper for the analytic-core event API. -/
theorem initializedPostEntryRegularityBounds_on_trainableBall_of_scheduledEvent_of_centerAmplitudeEnergy_sharpRows
    (target : RealTrigPolynomial) {n d L netN : ℕ} (rankScale D : ℝ)
    (B A W H coreRadius step epsilonNet scoreRadius residualFloor sourceRadius
      etaKick etaInfinity ballRadius centerAmplitudeEnergy : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH0 : 0 ≤ H)
    (hetaKick : 0 ≤ etaKick)
    (hballRadius : 0 ≤ ballRadius)
    (hn : 40 ≤ n) (hBcap : B ≤ 2) (hAcap : A ≤ 2) (hWcap : W ≤ 2)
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
    (hr : 0 < logarithmicHiddenRank rankScale n)
    (hcenterAmplitude :
      (∑ k, (((initializedPopulationGradientRun target etaKick etaInfinity sample).postEntryTrajectory
        0).outputAmplitude k -
        initializationOutputAmplitudeVector n (logarithmicHiddenRank rankScale n) sample k) ^ 2) ≤
          centerAmplitudeEnergy) :
    ∀ parameters,
      trainableEuclideanDistance
        ((initializedPopulationGradientRun target etaKick etaInfinity sample).postEntryTrajectory 0)
        parameters ≤ ballRadius →
      NetworkJacobianEnergyBound (decodeInitialization sample).1 parameters
        (Real.sqrt (1 + (n : ℝ) + ((n : ℝ) + 1) *
          (2 * ((postKickFirstFieldGaussianGridThreshold n D + 1 / (n : ℝ)) ^ 2 +
            (2 * (n : ℝ) / (logarithmicHiddenRank rankScale n : ℝ)) *
              (2 * ballRadius ^ 2 + 2 * centerAmplitudeEnergy))))) ∧
      PointwiseNetworkHessianBound (decodeInitialization sample).1 parameters
        (2 * Real.sqrt (((2 * (n : ℝ) /
          (logarithmicHiddenRank rankScale n : ℝ)) * ((n : ℝ) + 1))) +
          ((n : ℝ) + 1) *
            (postKickMatrixFieldGaussianGridThreshold n
                (logarithmicHiddenRank rankScale n) D + 1 / (n : ℝ) +
              Real.sqrt ((2 * (n : ℝ) /
                (logarithmicHiddenRank rankScale n : ℝ) ^ 2) *
                (2 * ballRadius ^ 2 + 2 * centerAmplitudeEnergy)))) := by
  exact initializedPostEntryRegularityBounds_on_trainableBall_of_scheduledNetGoodEvent_of_centerAmplitudeEnergy_sharpRows
    target rankScale D B A W H coreRadius step epsilonNet scoreRadius etaKick etaInfinity
    ballRadius centerAmplitudeEnergy hB hA hW hH0 hetaKick hballRadius hn hBcap hAcap
    hWcap hHcap hrank htarget hetaKickCap hballRadiusCap sample hcore.1.1 hgood hr
    hcenterAmplitude

/-- The scheduled regularity bound in its original coarse-kick form. -/
theorem initializedPostEntryRegularityBounds_on_trainableBall_of_scheduledEvent
    (target : RealTrigPolynomial) {n d L netN : ℕ} (rankScale D : ℝ)
    (B A W H coreRadius step epsilonNet scoreRadius residualFloor sourceRadius
      etaKick etaInfinity ballRadius : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH0 : 0 ≤ H)
    (hetaKick : 0 ≤ etaKick)
    (hballRadius : 0 ≤ ballRadius)
    (hn : 40 ≤ n) (hBcap : B ≤ 2) (hAcap : A ≤ 2) (hWcap : W ≤ 2)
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
    ∀ parameters,
      trainableEuclideanDistance
        ((initializedPopulationGradientRun target etaKick etaInfinity sample).postEntryTrajectory 0)
        parameters ≤ ballRadius →
      NetworkJacobianEnergyBound (decodeInitialization sample).1 parameters
        (Real.sqrt (1 + (n : ℝ) + ((n : ℝ) + 1) *
          (2 * ((postKickFirstFieldGaussianGridThreshold n D + 1 / (n : ℝ)) ^ 2 +
            (n : ℝ) * initializedPostEntryBallAmplitudeEnergy
              (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n
                (logarithmicHiddenRank rankScale n) B A W)) ballRadius)))) ∧
      PointwiseNetworkHessianBound (decodeInitialization sample).1 parameters
        (2 * Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) + ((n : ℝ) + 1) *
          (postKickMatrixFieldGaussianGridThreshold n
              (logarithmicHiddenRank rankScale n) D + 1 / (n : ℝ) +
            Real.sqrt ((2 * (n : ℝ) /
              (logarithmicHiddenRank rankScale n : ℝ) ^ 2) *
              initializedPostEntryBallAmplitudeEnergy
                (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n
                  (logarithmicHiddenRank rankScale n) B A W)) ballRadius))) := by
  let r := logarithmicHiddenRank rankScale n
  let initial := (decodeInitialization sample).2
  let center :=
    (initializedPopulationGradientRun target etaKick etaInfinity sample).postEntryTrajectory 0
  let kickRadius := etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W)
  have hfull : sample ∈ fullEntryEvent n r B A W H :=
    (mem_initializationPostKickAnalyticCurveNetGoodEvent hcore.1.1).1
  have hkicked := fullEntryEvent_trainableEuclideanDistance_initial_to_postEntry_zero_le
    target B A W H etaKick etaInfinity hB hA hW hetaKick sample hfull
  have hkicked' : trainableEuclideanDistance initial center ≤ kickRadius := by
    simpa only [initial, center, kickRadius, r] using hkicked
  have hkickedNonneg : 0 ≤ kickRadius := mul_nonneg hetaKick (Real.sqrt_nonneg _)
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
    initializedPostEntryRegularityBounds_on_trainableBall_of_scheduledEvent_of_centerAmplitudeEnergy
      target rankScale D B A W H coreRadius step epsilonNet scoreRadius residualFloor
      sourceRadius etaKick etaInfinity ballRadius (2 * kickRadius ^ 2)
      hB hA hW hH0 hetaKick hballRadius hn hBcap hAcap hWcap hHcap hrank htarget hetaKickCap
      hballRadiusCap sample hcore hgood (by simpa only [r] using hcenterAmplitude)
  simpa [r, kickRadius, initializedPostEntryBallAmplitudeEnergy] using hgeneral

/-- The selected manuscript ledger closes all scalar side conditions needed
to apply the regularity-ball proposition at the first post-entry iterate.
The analytic curve-net core event and the scheduled derivative-field event
remain explicit inputs; this theorem only removes the redundant scalar-cap
hypotheses from the paper-facing regularity implication. -/
theorem eventually_initializedPostEntryRegularityBounds_on_trainableBall_of_selectedLedgerEvent
    (target : RealTrigPolynomial)
    {zeta Keff Ktgt Ksh deltaExp Dfield energyCap : ℝ}
    (hzeta : 0 < zeta) (hKeff : 0 ≤ Keff) (hKtgt : 0 ≤ Ktgt)
    (hKsh : 0 ≤ Ksh) (hdelta : 0 < deltaExp) (hDfield : 0 < Dfield)
    (henergyCap : 0 < energyCap) :
    ∀ᶠ n : ℕ in atTop,
      let Q := selectedQExponent zeta Keff deltaExp
      let lambda := selectedLambdaExponent zeta Ktgt Ksh deltaExp
      let Kanc := selectedAnchorExponent lambda
      let rankScale := selectedRankExponent Kanc Q lambda zeta deltaExp
      let r := logarithmicHiddenRank rankScale n
      let ell := Real.log (n : ℝ)
      let epsilon := logarithmicTailTolerance n zeta
      let nmu := (n : ℝ) * ell ^ (-(Q + lambda))
      let delta := logarithmicTailTolerance n Dfield
      let B := fullEntryGaussianTrainableThreshold n r delta
      let A := fullEntryGaussianTrainableThreshold n r delta
      let W := fullEntryGaussianOuterThreshold n r delta
      let H := fullEntryGaussianTrainableThreshold n r delta
      etaKick n r (ell ^ lambda) ≤ 1 ∧
        ∀ E, epsilon ≤ E → E ≤ energyCap →
          0 ≤ paperStoppedRadius E epsilon nmu ∧
            paperStoppedRadius E epsilon nmu ≤ (n : ℝ) ∧
            ∀ d L netN (coreRadius step epsilonNet scoreRadius residualFloor
                sourceRadius : ℝ)
              (sample : InitializationCoordinate n r → ℝ),
              sample ∈ target.initializationPostKickAnalyticCurveNetCoreGoodEvent
                n r d L netN B A W H coreRadius step epsilonNet scoreRadius residualFloor
                sourceRadius →
              sample ∈ initializationPostKickRegularityBallScheduledGoodEvent
                rankScale Dfield n →
              ∀ parameters,
                trainableEuclideanDistance
                  ((initializedPopulationGradientRun target
                    (etaKick n r (ell ^ lambda))
                    (etaInfinity n (selectedStepExponent Kanc deltaExp))
                    sample).postEntryTrajectory 0)
                  parameters ≤ paperStoppedRadius E epsilon nmu →
                NetworkJacobianEnergyBound (decodeInitialization sample).1 parameters
                  (Real.sqrt (1 + (n : ℝ) + ((n : ℝ) + 1) *
                    (2 * ((postKickFirstFieldGaussianGridThreshold n Dfield +
                      1 / (n : ℝ)) ^ 2 +
                      (n : ℝ) * initializedPostEntryBallAmplitudeEnergy
                        (etaKick n r (ell ^ lambda) *
                          Real.sqrt (fullEntryGradientNormSqCap target n r B A W))
                        (paperStoppedRadius E epsilon nmu))))) ∧
                PointwiseNetworkHessianBound (decodeInitialization sample).1 parameters
                  (2 * Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) + ((n : ℝ) + 1) *
                    (postKickMatrixFieldGaussianGridThreshold n r Dfield +
                      1 / (n : ℝ) +
                    Real.sqrt ((2 * (n : ℝ) / (r : ℝ) ^ 2) *
                      initializedPostEntryBallAmplitudeEnergy
                        (etaKick n r (ell ^ lambda) *
                          Real.sqrt (fullEntryGradientNormSqCap target n r B A W))
                        (paperStoppedRadius E epsilon nmu)))) := by
  have hQ : 0 < selectedQExponent zeta Keff deltaExp :=
    selectedQExponent_pos hzeta.le hKeff hdelta
  have hlambda : 0 < selectedLambdaExponent zeta Ktgt Ksh deltaExp :=
    selectedLambdaExponent_pos hzeta.le hKtgt hKsh hdelta
  have hKanc : 1 ≤ selectedAnchorExponent
      (selectedLambdaExponent zeta Ktgt Ksh deltaExp) := le_max_left _ _
  have hRankScale : 2 ≤ selectedRankExponent
      (selectedAnchorExponent (selectedLambdaExponent zeta Ktgt Ksh deltaExp))
      (selectedQExponent zeta Keff deltaExp)
      (selectedLambdaExponent zeta Ktgt Ksh deltaExp) zeta deltaExp := by
    simp only [selectedRankExponent]
    have hQnonneg : 0 ≤ selectedQExponent zeta Keff deltaExp := hQ.le
    have hlamNonneg : 0 ≤ selectedLambdaExponent zeta Ktgt Ksh deltaExp := hlambda.le
    nlinarith [hKanc, hzeta.le, hdelta.le, hQnonneg, hlamNonneg]
  have hquantiles := eventually_initializedPostEntryRegularityBall_selectedScheduleCaps
    target (rankScale := selectedRankExponent
      (selectedAnchorExponent (selectedLambdaExponent zeta Ktgt Ksh deltaExp))
      (selectedQExponent zeta Keff deltaExp)
      (selectedLambdaExponent zeta Ktgt Ksh deltaExp) zeta deltaExp)
      (D := Dfield) hRankScale hDfield
  have hledger := eventually_paperRegularityBall_selectedLedgerCaps
    hzeta hKeff hKtgt hKsh hdelta henergyCap
  filter_upwards [hquantiles, hledger] with n hquantiles hledger
  let Q := selectedQExponent zeta Keff deltaExp
  let lambda := selectedLambdaExponent zeta Ktgt Ksh deltaExp
  let Kanc := selectedAnchorExponent lambda
  let rankScale := selectedRankExponent Kanc Q lambda zeta deltaExp
  let r := logarithmicHiddenRank rankScale n
  let ell := Real.log (n : ℝ)
  let epsilon := logarithmicTailTolerance n zeta
  let nmu := (n : ℝ) * ell ^ (-(Q + lambda))
  let delta := logarithmicTailTolerance n Dfield
  let B := fullEntryGaussianTrainableThreshold n r delta
  let A := fullEntryGaussianTrainableThreshold n r delta
  let W := fullEntryGaussianOuterThreshold n r delta
  let H := fullEntryGaussianTrainableThreshold n r delta
  have hquantiles' :
      40 ≤ n ∧ (r : ℝ) ≤ 2 * (n : ℝ) ∧ target.coefficientSum ≤ (n : ℝ) ∧
      0 ≤ B ∧ B ≤ 2 ∧ 0 ≤ A ∧ A ≤ 2 ∧ 0 ≤ W ∧ W ≤ 2 ∧ 0 ≤ H ∧ H ≤ 2 := by
    simpa only [r, delta, B, A, W, H, rankScale] using hquantiles
  rcases hquantiles' with
    ⟨hn, hrank, htarget, hB0, hBcap, hA0, hAcap, hW0, hWcap, hH0, hHcap⟩
  have hledger' :
      etaKick n r (ell ^ lambda) ≤ 1 ∧
        ∀ E, epsilon ≤ E → E ≤ energyCap →
          0 ≤ paperStoppedRadius E epsilon nmu ∧
            paperStoppedRadius E epsilon nmu ≤ (n : ℝ) := by
    simpa only [Q, lambda, Kanc, rankScale, r, ell, epsilon, nmu] using hledger
  rcases hledger' with ⟨hkickCap, hradiusCaps⟩
  refine ⟨hkickCap, ?_⟩
  intro E hEmin hEcap
  have hradius := hradiusCaps E hEmin hEcap
  refine ⟨hradius.1, hradius.2, ?_⟩
  intro d L netN coreRadius step epsilonNet scoreRadius residualFloor sourceRadius
      sample hcore hgood parameters hparameters
  have hell : 0 < ell := by
    dsimp only [ell]
    exact Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hkickNonneg : 0 ≤ etaKick n r (ell ^ lambda) := by
    unfold etaKick
    exact div_nonneg
      (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hell.le _))
      (Nat.cast_nonneg n)
  have hregularity := initializedPostEntryRegularityBounds_on_trainableBall_of_scheduledEvent
    target rankScale Dfield B A W H coreRadius step epsilonNet scoreRadius residualFloor
      sourceRadius (etaKick n r (ell ^ lambda))
      (etaInfinity n (selectedStepExponent Kanc deltaExp))
      (paperStoppedRadius E epsilon nmu)
      hB0 hA0 hW0 hH0 hkickNonneg hradius.1 hn hBcap hAcap hWcap hHcap
      hrank htarget hkickCap hradius.2 sample hcore hgood
  exact hregularity parameters hparameters

#print axioms tangentKernel_diagonal_le_hiddenResponseEnergy
#print axioms hiddenBlockSynthesis_norm_le_on_trainableBall_of_firstFieldEvent
#print axioms networkJacobianEnergyBound_on_trainableBall_of_firstFieldEvent
#print axioms pointwiseNetworkHessianBound_on_trainableBall_of_matrixFieldEvent
#print axioms hiddenCurve_trainableBall_increment_sq_le
#print axioms outputAmplitudeEnergy_trainableBall_le
#print axioms networkRegularityBounds_on_trainableBall_of_centerCaps
#print axioms initializedPostEntryBallHiddenSiteRadius_le_two_mul_pow_five_of_kickCap
#print axioms eventually_initializedPostEntryRegularityBall_selectedScheduleCaps
#print axioms eventually_paperRegularityBall_selectedKickAndRadiusCaps
#print axioms eventually_paperRegularityBall_selectedLedgerCaps
#print axioms initializedPostEntryRegularityBounds_on_trainableBall_of_fullEntry
#print axioms initializedPostEntryRegularityBounds_on_trainableBall_of_scheduledEvent
#print axioms initializedPostEntryRegularityBounds_on_trainableBall_of_scheduledNetGoodEvent_of_centerAmplitudeEnergy_withRowEnergy
#print axioms initializedPostEntryRegularityBounds_on_trainableBall_of_scheduledNetGoodEvent_of_centerAmplitudeEnergy_sharpRows
#print axioms
  eventually_initializedPostEntryRegularityBounds_on_trainableBall_of_selectedLedgerEvent

end

end MMNNTrain
