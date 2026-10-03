import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightUniformProjectedEnergySharp
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickConcreteAmplitudeBlockTransport
import MMNNTrain.Model.Calculus.OuterPhaseDirectionalEnvelopeQuadratic

/-!
# Projected-row transport of the amplitude block

The simultaneous unit-direction outer-row event controls the squared motion of
all output features against a common hidden-coordinate displacement.  The
homogeneous matrix estimate below is the deterministic core of this transfer.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- A unit-direction quadratic bound on a finite row matrix is homogeneous in
the direction; it is not a sum of coordinatewise row bounds. -/
theorem sum_sq_row_projection_le_of_unit_projection_bound
    {n r : ℕ} (a : Fin n → Fin r → ℝ) (C : ℝ)
    (hunit : ∀ w : Fin r → ℝ, (∑ i, w i ^ 2 = 1) →
      (∑ k, (∑ i, w i * a k i) ^ 2) ≤ C)
    (w : Fin r → ℝ) :
    (∑ k, (∑ i, w i * a k i) ^ 2) ≤ C * ∑ i, w i ^ 2 := by
  let S : ℝ := ∑ i, w i ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  by_cases hzero : S = 0
  · have hwzero (i : Fin r) : w i = 0 := by
      have hi : w i ^ 2 ≤ S :=
        Finset.single_le_sum (fun j _ ↦ sq_nonneg (w j)) (Finset.mem_univ i)
      have : w i ^ 2 = 0 := le_antisymm (by simpa [hzero] using hi) (sq_nonneg _)
      nlinarith
    simp [hwzero]
  · have hSpos : 0 < S := lt_of_le_of_ne hS (Ne.symm hzero)
    let s := Real.sqrt S
    have hs : 0 < s := Real.sqrt_pos.2 hSpos
    let v : Fin r → ℝ := fun i ↦ w i / s
    have hvunit : (∑ i, v i ^ 2) = 1 := by
      dsimp [v]
      calc
        (∑ i, (w i / s) ^ 2) = S / s ^ 2 := by
          simp only [div_pow, ← Finset.sum_div]
          rfl
        _ = 1 := by rw [Real.sq_sqrt hSpos.le]; exact div_self (ne_of_gt hSpos)
    have hscale (k : Fin n) :
        (∑ i, w i * a k i) = s * (∑ i, v i * a k i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [v]
      field_simp [ne_of_gt hs]
    have hbound := hunit v hvunit
    calc
      (∑ k, (∑ i, w i * a k i) ^ 2) = S * ∑ k, (∑ i, v i * a k i) ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [hscale, ← Real.sq_sqrt hSpos.le]
        ring
      _ ≤ S * C := mul_le_mul_of_nonneg_left hbound hS
      _ = C * ∑ i, w i ^ 2 := by rw [mul_comm]

/-- The initialized simultaneous good event gives the sharp aggregated
outer-phase motion bound for any, possibly sample-dependent, hidden vector. -/
theorem initialization_outerPhase_displacement_sq_sum_le_projectedEnergy
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) (τ T : ℝ)
    (hgood : z ∉ initializationOuterWeightUniformProjectedEnergySharpBadEvent n r τ T)
    (w : Fin r → ℝ) :
    (∑ k, (∑ i, w i * (decodeInitialization z).1.outerWeight k i) ^ 2) ≤
      (2 * T + 2 * (1 / (4 * (r : ℝ))) * ((n : ℝ) * τ)) *
        ∑ i, w i ^ 2 := by
  apply sum_sq_row_projection_le_of_unit_projection_bound
  intro v hv
  have hprojection : initializationOuterWeightProjectedEnergy n r v z ≤
      2 * T + 2 * (1 / (4 * (r : ℝ))) * ((n : ℝ) * τ) := by
    by_contra hnot
    exact hgood ⟨v, hv, lt_of_not_ge hnot⟩
  simpa only [initializationOuterWeightProjectedEnergy,
    decodeInitialization_outerWeight] using hprojection

/-- The squared `L²` norm of a concrete outer-feature difference is its
normalized source integral. -/
private theorem norm_sq_outerFeatureL2_sub_eq_integral
    {n r : ℕ} (fixed : FixedParameters n r)
    (center parameters : TrainableParameters n r) (k : Fin n) :
    ‖outerFeatureL2 fixed parameters k - outerFeatureL2 fixed center k‖ ^ 2 =
      ∫ x, (outerFeature fixed parameters k x - outerFeature fixed center k x) ^ 2
        ∂normalizedIntervalMeasure := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (outerFeatureL2 fixed parameters k)
      (outerFeatureL2 fixed center k), outerFeatureL2_coeFn_ae fixed parameters k,
    outerFeatureL2_coeFn_ae fixed center k] with x hsub hp hc
  rw [hsub, Pi.sub_apply, hp, hc, Real.inner_apply]
  ring

/-- Pointwise the sum of squared feature displacements is bounded by the
projected outer-row covariance applied to the hidden displacement vector. -/
private theorem sum_sq_outerFeature_displacement_le_row_projection
    {n r : ℕ} (fixed : FixedParameters n r)
    (center parameters : TrainableParameters n r) (x : ℝ) :
    (∑ k, (outerFeature fixed parameters k x - outerFeature fixed center k x) ^ 2) ≤
      ∑ k, (∑ i, (hiddenCoordinate fixed parameters i x -
        hiddenCoordinate fixed center i x) * fixed.outerWeight k i) ^ 2 := by
  apply Finset.sum_le_sum
  intro k _
  have heq : outerPhase fixed parameters k x - outerPhase fixed center k x =
      ∑ i, (hiddenCoordinate fixed parameters i x -
        hiddenCoordinate fixed center i x) * fixed.outerWeight k i := by
    unfold outerPhase hiddenCurve
    calc
      fixed.outerBias k + ∑ i, fixed.outerWeight k i *
          hiddenCoordinate fixed parameters i x -
          (fixed.outerBias k + ∑ i, fixed.outerWeight k i *
            hiddenCoordinate fixed center i x) =
        ∑ i, (fixed.outerWeight k i * hiddenCoordinate fixed parameters i x -
          fixed.outerWeight k i * hiddenCoordinate fixed center i x) := by
            rw [Finset.sum_sub_distrib]
            ring
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        ring
  have hsin := Real.abs_sin_sub_sin_le
    (outerPhase fixed parameters k x) (outerPhase fixed center k x)
  have hfeature :
      |outerFeature fixed parameters k x - outerFeature fixed center k x| ≤
        |∑ i, (hiddenCoordinate fixed parameters i x -
          hiddenCoordinate fixed center i x) * fixed.outerWeight k i| := by
    simpa only [outerFeature, heq] using hsin
  simpa only [sq_abs] using
    (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr hfeature

/-- The hidden-coordinate displacement has the Euclidean/Frobenius stopped-ball
scale `sqrt(n+1) ρ`, rather than the coordinatewise `sqrt(r) (n+1) ρ`. -/
theorem sum_sq_hiddenCoordinate_displacement_le_succ_mul_trainableDistanceSq
    {n r : ℕ} (fixed : FixedParameters n r)
    (center parameters : TrainableParameters n r) (x : ℝ) :
    (∑ i, (hiddenCoordinate fixed parameters i x -
      hiddenCoordinate fixed center i x) ^ 2) ≤
        ((n : ℝ) + 1) * trainableDistanceSq center parameters := by
  let direction : TrainableParameters n r := {
    outputBias := parameters.outputBias - center.outputBias
    outputAmplitude := fun k ↦ parameters.outputAmplitude k - center.outputAmplitude k
    hiddenBias := fun i ↦ parameters.hiddenBias i - center.hiddenBias i
    hiddenWeight := fun i j ↦ parameters.hiddenWeight i j - center.hiddenWeight i j }
  have hdirection (i : Fin r) :
      hiddenCoordinate fixed parameters i x - hiddenCoordinate fixed center i x =
        hiddenDirectionalVariation fixed direction i x := by
    dsimp [hiddenCoordinate, hiddenDirectionalVariation, direction]
    calc
      parameters.hiddenBias i +
          ∑ j, parameters.hiddenWeight i j * innerFeature fixed j x -
          (center.hiddenBias i +
            ∑ j, center.hiddenWeight i j * innerFeature fixed j x) =
        (parameters.hiddenBias i - center.hiddenBias i) +
          ((∑ j, parameters.hiddenWeight i j * innerFeature fixed j x) -
            ∑ j, center.hiddenWeight i j * innerFeature fixed j x) := by ring
      _ = _ := by
        congr 1
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
  have hnorm : trainableNormSq direction = trainableDistanceSq center parameters := by
    simp only [trainableNormSq_eq_sum_squares, trainableDistanceSq, direction]
  calc
    (∑ i, (hiddenCoordinate fixed parameters i x -
        hiddenCoordinate fixed center i x) ^ 2) =
      ∑ i, (hiddenDirectionalVariation fixed direction i x) ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hdirection]
    _ ≤ ∑ i, hiddenDirectionalEnvelope direction i ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      have h := abs_hiddenDirectionalVariation_le_hiddenDirectionalEnvelope
        fixed direction i x
      have hE : 0 ≤ hiddenDirectionalEnvelope direction i :=
        hiddenDirectionalEnvelope_nonneg direction i
      simpa only [sq_abs] using
        (sq_le_sq₀ (abs_nonneg _) hE).mpr h
    _ ≤ ((n : ℝ) + 1) * trainableNormSq direction :=
      sum_hiddenDirectionalEnvelope_sq_le_succ_mul_trainableNormSq direction
    _ = _ := by rw [hnorm]

/-- A projected-row covariance bound controls the aggregate source `L²`
energy of all literal amplitude columns.  The premise is separated from its
probability event so selected regularity events can reuse the same estimate. -/
theorem sum_sq_outerFeatureL2_displacement_le_of_projectedRowEnergy
    {n r : ℕ} (fixed : FixedParameters n r) (C E : ℝ)
    (hC : 0 ≤ C)
    (hrow : ∀ w : Fin r → ℝ,
      (∑ k, (∑ i, w i * fixed.outerWeight k i) ^ 2) ≤ C * ∑ i, w i ^ 2)
    (center parameters : TrainableParameters n r)
    (hhidden : ∀ x : ℝ,
      (∑ i, (hiddenCoordinate fixed parameters i x -
        hiddenCoordinate fixed center i x) ^ 2) ≤ E ^ 2) :
    (∑ k, ‖outerFeatureL2 fixed parameters k -
      outerFeatureL2 fixed center k‖ ^ 2) ≤ C * E ^ 2 := by
  let _ : IsFiniteMeasure normalizedIntervalMeasure :=
    ⟨by rw [normalizedIntervalMeasure_univ]; norm_num⟩
  let f : Fin n → ℝ → ℝ := fun k x ↦
    (outerFeature fixed parameters k x - outerFeature fixed center k x) ^ 2
  have hfint (k : Fin n) : Integrable (f k) normalizedIntervalMeasure := by
    change Integrable (fun x ↦
      (outerFeature fixed parameters k x - outerFeature fixed center k x) ^ 2)
      normalizedIntervalMeasure
    rw [normalizedIntervalMeasure]
    exact ((continuous_outerFeature fixed parameters k).sub
      (continuous_outerFeature fixed center k)).pow 2 |>.integrableOn_Icc
        |>.smul_measure (by norm_num)
  have hpoint (x : ℝ) : (∑ k, f k x) ≤ C * E ^ 2 := by
    calc
      (∑ k, f k x) ≤ ∑ k, (∑ i,
          (hiddenCoordinate fixed parameters i x - hiddenCoordinate fixed center i x) *
            fixed.outerWeight k i) ^ 2 :=
        sum_sq_outerFeature_displacement_le_row_projection fixed center parameters x
      _ ≤ C * ∑ i,
          (hiddenCoordinate fixed parameters i x - hiddenCoordinate fixed center i x) ^ 2 :=
        hrow (fun i ↦ hiddenCoordinate fixed parameters i x -
          hiddenCoordinate fixed center i x)
      _ ≤ C * E ^ 2 := by
        exact mul_le_mul_of_nonneg_left (hhidden x) hC
  calc
    (∑ k, ‖outerFeatureL2 fixed parameters k - outerFeatureL2 fixed center k‖ ^ 2) =
        ∑ k, ∫ x, f k x ∂normalizedIntervalMeasure := by
          apply Finset.sum_congr rfl
          intro k _
          exact norm_sq_outerFeatureL2_sub_eq_integral fixed center parameters k
    _ = ∫ x, ∑ k, f k x ∂normalizedIntervalMeasure := by
      rw [integral_finsetSum Finset.univ (by
        intro k _
        exact hfint k)]
    _ ≤ ∫ _x, C * E ^ 2 ∂normalizedIntervalMeasure := by
      apply integral_mono
      · exact integrable_finsetSum _ (fun k _ ↦ hfint k)
      · exact integrable_const _
      · exact hpoint
    _ = C * E ^ 2 := by
      rw [integral_const]
      rw [show normalizedIntervalMeasure.real Set.univ = 1 by
        change (normalizedIntervalMeasure Set.univ).toReal = 1
        rw [normalizedIntervalMeasure_univ]
        norm_num]
      ring

/-- The sharp projected-row event supplies the reusable covariance premise
for the aggregate amplitude-column displacement estimate. -/
theorem initialization_sum_sq_outerFeatureL2_displacement_le_projectedEnergy
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) (τ T E : ℝ)
    (hr : 0 < r)
    (hgood : z ∉ initializationOuterWeightUniformProjectedEnergySharpBadEvent n r τ T)
    (center parameters : TrainableParameters n r)
    (hhidden : ∀ x : ℝ,
      (∑ i, (hiddenCoordinate (decodeInitialization z).1 parameters i x -
        hiddenCoordinate (decodeInitialization z).1 center i x) ^ 2) ≤ E ^ 2) :
    (∑ k, ‖outerFeatureL2 (decodeInitialization z).1 parameters k -
      outerFeatureL2 (decodeInitialization z).1 center k‖ ^ 2) ≤
      (2 * T + 2 * (1 / (4 * (r : ℝ))) * ((n : ℝ) * τ)) * E ^ 2 := by
  let fixed := (decodeInitialization z).1
  let C := 2 * T + 2 * (1 / (4 * (r : ℝ))) * ((n : ℝ) * τ)
  have hrow : ∀ w : Fin r → ℝ,
      (∑ k, (∑ i, w i * fixed.outerWeight k i) ^ 2) ≤ C * ∑ i, w i ^ 2 := by
    intro w
    simpa [fixed, C] using
      initialization_outerPhase_displacement_sq_sum_le_projectedEnergy z τ T hgood w
  have hC : 0 ≤ C := by
    let j : Fin r := ⟨0, hr⟩
    let w : Fin r → ℝ := fun i ↦ if i = j then 1 else 0
    have hw : (∑ i, w i ^ 2) = 1 := by simp [w]
    have hbound := hrow w
    rw [hw, mul_one] at hbound
    exact (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans hbound
  exact sum_sq_outerFeatureL2_displacement_le_of_projectedRowEnergy fixed C E hC
    hrow center parameters (by simpa [fixed] using hhidden)

/-- A projected-row covariance bound controls the normalized amplitude
synthesis at the Hilbert--Schmidt scale. -/
theorem norm_sub_normalizedOutputFeatureEuclideanSynthesis_le_of_projectedRowEnergy
    {n r : ℕ} (hn : n ≠ 0) (fixed : FixedParameters n r)
    (center parameters : TrainableParameters n r) (C E d : ℝ)
    (hd : 0 ≤ d) (hC : 0 ≤ C)
    (hrow : ∀ w : Fin r → ℝ,
      (∑ k, (∑ i, w i * fixed.outerWeight k i) ^ 2) ≤ C * ∑ i, w i ^ 2)
    (hhidden : ∀ x : ℝ,
      (∑ i, (hiddenCoordinate fixed parameters i x -
        hiddenCoordinate fixed center i x) ^ 2) ≤ E ^ 2)
    (hbudget : C * E ^ 2 ≤ (n : ℝ) * d ^ 2) :
    ‖normalizedOutputFeatureEuclideanSynthesis fixed parameters -
        normalizedOutputFeatureEuclideanSynthesis fixed center‖ ≤ d := by
  let A := normalizedOutputFeatureEuclideanSynthesis fixed parameters -
    normalizedOutputFeatureEuclideanSynthesis fixed center
  have hnreal : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnreal
  have hscale : (Real.sqrt (n : ℝ))⁻¹ ^ 2 = ((n : ℝ))⁻¹ := by
    calc
      (Real.sqrt (n : ℝ))⁻¹ ^ 2 = ((Real.sqrt (n : ℝ)) ^ 2)⁻¹ := by
        rw [inv_pow]
      _ = ((n : ℝ))⁻¹ := by rw [Real.sq_sqrt hnreal.le]
  have hcolumn (k : Fin n) :
      ‖A (EuclideanSpace.basisFun (Fin n) ℝ k)‖ ^ 2 =
        ((n : ℝ))⁻¹ *
          ‖outerFeatureL2 fixed parameters k - outerFeatureL2 fixed center k‖ ^ 2 := by
    dsimp [A]
    rw [sub_apply,
      normalizedOutputFeatureEuclideanSynthesis_basisFun,
      normalizedOutputFeatureEuclideanSynthesis_basisFun, ← smul_sub,
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsqrt), mul_pow, hscale]
  have hhsSq : euclideanBasisHilbertSchmidtNorm A ^ 2 =
      ((n : ℝ))⁻¹ * ∑ k,
        ‖outerFeatureL2 fixed parameters k - outerFeatureL2 fixed center k‖ ^ 2 := by
    rw [euclideanBasisHilbertSchmidtNorm_sq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    exact hcolumn k
  have henergy := sum_sq_outerFeatureL2_displacement_le_of_projectedRowEnergy
    fixed C E hC hrow center parameters hhidden
  have hnormSq : euclideanBasisHilbertSchmidtNorm A ^ 2 ≤ d ^ 2 := by
    rw [hhsSq]
    apply (mul_le_mul_of_nonneg_left henergy (inv_nonneg.mpr hnreal.le)).trans
    calc
      ((n : ℝ))⁻¹ * (C * E ^ 2) ≤
        ((n : ℝ))⁻¹ * ((n : ℝ) * d ^ 2) :=
          mul_le_mul_of_nonneg_left hbudget (inv_nonneg.mpr hnreal.le)
      _ = d ^ 2 := by field_simp [ne_of_gt hnreal]
  have hhsnonneg : 0 ≤ euclideanBasisHilbertSchmidtNorm A := norm_nonneg _
  have hhs : euclideanBasisHilbertSchmidtNorm A ≤ d :=
    (sq_le_sq₀ hhsnonneg hd).mp hnormSq
  calc
    ‖A‖ ≤ euclideanBasisHilbertSchmidtNorm A := by
      apply ContinuousLinearMap.opNorm_le_bound _ hhsnonneg
      intro xi
      calc
        ‖A xi‖ ≤ ‖xi‖ * euclideanBasisHilbertSchmidtNorm A :=
          norm_apply_le_norm_mul_euclideanBasisHilbertSchmidtNorm A xi
        _ = euclideanBasisHilbertSchmidtNorm A * ‖xi‖ := mul_comm _ _
    _ ≤ d := hhs

/-- The sharp projected-row event packages the generic amplitude synthesis
estimate with its explicit covariance constant. -/
theorem initialization_norm_sub_normalizedOutputFeatureEuclideanSynthesis_le_of_projectedEnergy
    {n r : ℕ} (hn : n ≠ 0) (hr : 0 < r)
    (z : InitializationCoordinate n r → ℝ) (τ T E d : ℝ)
    (hd : 0 ≤ d)
    (hgood : z ∉ initializationOuterWeightUniformProjectedEnergySharpBadEvent n r τ T)
    (center parameters : TrainableParameters n r)
    (hhidden : ∀ x : ℝ,
      (∑ i, (hiddenCoordinate (decodeInitialization z).1 parameters i x -
        hiddenCoordinate (decodeInitialization z).1 center i x) ^ 2) ≤ E ^ 2)
    (hbudget :
      (2 * T + 2 * (1 / (4 * (r : ℝ))) * ((n : ℝ) * τ)) * E ^ 2 ≤
        (n : ℝ) * d ^ 2) :
    ‖normalizedOutputFeatureEuclideanSynthesis (decodeInitialization z).1 parameters -
        normalizedOutputFeatureEuclideanSynthesis (decodeInitialization z).1 center‖ ≤ d := by
  let fixed := (decodeInitialization z).1
  let C := 2 * T + 2 * (1 / (4 * (r : ℝ))) * ((n : ℝ) * τ)
  have hrow : ∀ w : Fin r → ℝ,
      (∑ k, (∑ i, w i * fixed.outerWeight k i) ^ 2) ≤ C * ∑ i, w i ^ 2 := by
    intro w
    simpa [fixed, C] using
      initialization_outerPhase_displacement_sq_sum_le_projectedEnergy z τ T hgood w
  have hC : 0 ≤ C := by
    let j : Fin r := ⟨0, hr⟩
    let w : Fin r → ℝ := fun i ↦ if i = j then 1 else 0
    have hw : (∑ i, w i ^ 2) = 1 := by simp [w]
    have hbound := hrow w
    rw [hw, mul_one] at hbound
    exact (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans hbound
  exact norm_sub_normalizedOutputFeatureEuclideanSynthesis_le_of_projectedRowEnergy
    hn fixed center parameters C E d hd hC hrow
    (by simpa [fixed] using hhidden) (by simpa [C] using hbudget)

/-- At a stopped-ball radius `ρ`, the sharp row-covariance scalar calibration
gives the manuscript scale `2 sqrt(n/r) ρ` for the *actual* amplitude block. -/
theorem initialization_norm_sub_normalizedOutputFeatureEuclideanSynthesis_le_manuscriptScale
    {n r : ℕ} (hn : n ≠ 0) (hr : 0 < r)
    (z : InitializationCoordinate n r → ℝ) (τ T ρ : ℝ)
    (hgood : z ∉ initializationOuterWeightUniformProjectedEnergySharpBadEvent n r τ T)
    (hcalibration :
      (2 * T + 2 * (1 / (4 * (r : ℝ))) * ((n : ℝ) * τ)) * ((n : ℝ) + 1) ≤
        4 * (n : ℝ) ^ 2 / (r : ℝ))
    (center parameters : TrainableParameters n r)
    (hball : trainableEuclideanDistance center parameters ≤ ρ) :
    ‖normalizedOutputFeatureEuclideanSynthesis (decodeInitialization z).1 parameters -
        normalizedOutputFeatureEuclideanSynthesis (decodeInitialization z).1 center‖ ≤
      2 * Real.sqrt ((n : ℝ) / (r : ℝ)) * ρ := by
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hrreal : 0 < (r : ℝ) := by exact_mod_cast hr
  have hρ : 0 ≤ ρ := (dist_nonneg).trans hball
  have hratio : 0 ≤ (n : ℝ) / (r : ℝ) := (div_pos hnreal hrreal).le
  have hE : 0 ≤ Real.sqrt ((n : ℝ) + 1) * ρ :=
    mul_nonneg (Real.sqrt_nonneg _) hρ
  have hEsq : (Real.sqrt ((n : ℝ) + 1) * ρ) ^ 2 =
      ((n : ℝ) + 1) * ρ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hhidden (x : ℝ) :
      (∑ i, (hiddenCoordinate (decodeInitialization z).1 parameters i x -
        hiddenCoordinate (decodeInitialization z).1 center i x) ^ 2) ≤
          (Real.sqrt ((n : ℝ) + 1) * ρ) ^ 2 := by
    calc
      _ ≤ ((n : ℝ) + 1) * trainableDistanceSq center parameters :=
        sum_sq_hiddenCoordinate_displacement_le_succ_mul_trainableDistanceSq _ _ _ x
      _ ≤ ((n : ℝ) + 1) * ρ ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc
          trainableDistanceSq center parameters =
              (Real.sqrt (trainableDistanceSq center parameters)) ^ 2 :=
            (Real.sq_sqrt (trainableDistanceSq_nonneg center parameters)).symm
          _ = trainableEuclideanDistance center parameters ^ 2 := by
            rw [trainableEuclideanDistance_eq_sqrt_trainableDistanceSq]
          _ ≤ ρ ^ 2 := (sq_le_sq₀ dist_nonneg hρ).mpr hball
      _ = _ := hEsq.symm
  have hbudget :
      (2 * T + 2 * (1 / (4 * (r : ℝ))) * ((n : ℝ) * τ)) *
          (Real.sqrt ((n : ℝ) + 1) * ρ) ^ 2 ≤
        (n : ℝ) * (2 * Real.sqrt ((n : ℝ) / (r : ℝ)) * ρ) ^ 2 := by
    rw [hEsq]
    calc
      _ = ((2 * T + 2 * (1 / (4 * (r : ℝ))) * ((n : ℝ) * τ)) *
          ((n : ℝ) + 1)) * ρ ^ 2 := by ring
      _ ≤ (4 * (n : ℝ) ^ 2 / (r : ℝ)) * ρ ^ 2 :=
        mul_le_mul_of_nonneg_right hcalibration (sq_nonneg ρ)
      _ = (n : ℝ) * (2 * Real.sqrt ((n : ℝ) / (r : ℝ)) * ρ) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hratio]
        field_simp [ne_of_gt hrreal]
        ring
  exact initialization_norm_sub_normalizedOutputFeatureEuclideanSynthesis_le_of_projectedEnergy
    hn hr z τ T (Real.sqrt ((n : ℝ) + 1) * ρ)
    (2 * Real.sqrt ((n : ℝ) / (r : ℝ)) * ρ)
    (by positivity) hgood center parameters hhidden hbudget

#print axioms initialization_sum_sq_outerFeatureL2_displacement_le_projectedEnergy
#print axioms initialization_norm_sub_normalizedOutputFeatureEuclideanSynthesis_le_of_projectedEnergy
#print axioms initialization_norm_sub_normalizedOutputFeatureEuclideanSynthesis_le_manuscriptScale
#print axioms sum_sq_outerFeatureL2_displacement_le_of_projectedRowEnergy
#print axioms norm_sub_normalizedOutputFeatureEuclideanSynthesis_le_of_projectedRowEnergy

#print axioms sum_sq_row_projection_le_of_unit_projection_bound
#print axioms initialization_outerPhase_displacement_sq_sum_le_projectedEnergy

end

end MMNNTrain
