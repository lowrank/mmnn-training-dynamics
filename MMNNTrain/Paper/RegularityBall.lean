import MMNNTrain.InitializationPostKickCombinedFieldGoodEvent
import MMNNTrain.InitializationPostKickAnchoredResponseSegment
import MMNNTrain.PopulationLossTrainableBallRegularity
import MMNNTrain.TrainableMetric
import MMNNTrain.TangentKernelBounds
import MMNNTrain.InitializationPostKickRowFourthMatrixCap
import MMNNTrain.InitializationPostKickAmplitudeSplitMatrixFieldBridge
import MMNNTrain.OuterPhaseDirectionalEnvelopeQuadratic

/-!
# Proposition `prop: regularity ball`: Jacobian and network-Hessian components

The whole-hidden-ball first-field event controls the initialized response at
every possibly adaptive hidden site.  Projected-row energy then controls the
moving-amplitude correction in the Euclidean norm of the *entire* hidden
response, without a factor of the hidden rank.  This yields the Jacobian
bound required for the stopped-step estimate.
-/

namespace MMNNTrain

open MeasureTheory Set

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

#print axioms tangentKernel_diagonal_le_hiddenResponseEnergy
#print axioms networkJacobianEnergyBound_on_trainableBall_of_firstFieldEvent
#print axioms pointwiseNetworkHessianBound_on_trainableBall_of_matrixFieldEvent

end

end MMNNTrain
