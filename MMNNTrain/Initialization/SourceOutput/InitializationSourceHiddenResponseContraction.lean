import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationAmplitudeEuclideanDomain
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryEvent

/-!
The elementary deterministic contraction of one hidden-response coordinate of
the normalized source map.  These are upper bounds conditional on an
environment; they do not supply a Gaussian tail or a covariance lower bound.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- A normalized `L²` hidden-response feature is bounded by its outer-weight
magnitude. -/
theorem norm_initialHiddenResponseFeatureL2_le_abs_initialOuterWeight
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (k : Fin n) (i : Fin r) :
    ‖initialHiddenResponseFeatureL2 e k i‖ ≤ |initialOuterWeightFromEnvironment e k i| := by
  let _ : IsFiniteMeasure normalizedIntervalMeasure :=
    ⟨by rw [normalizedIntervalMeasure_univ]; norm_num⟩
  refine (Lp.norm_le_of_ae_bound (f := initialHiddenResponseFeatureL2 e k i)
    (C := |initialOuterWeightFromEnvironment e k i|) (abs_nonneg _) ?_).trans_eq ?_
  · filter_upwards [initialHiddenResponseFeatureL2_coeFn_ae e k i] with x hx
    rw [hx]
    change |initialHiddenResponseFeature e k i x| ≤ |initialOuterWeightFromEnvironment e k i|
    unfold initialHiddenResponseFeature
    rw [abs_mul]
    calc
      |Real.cos (initialOuterPhaseFromEnvironment e k x)| *
          |initialOuterWeightFromEnvironment e k i| ≤
          1 * |initialOuterWeightFromEnvironment e k i| :=
        mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)
      _ = |initialOuterWeightFromEnvironment e k i| := by ring
  · have hmass : measureUnivNNReal normalizedIntervalMeasure = 1 := by
      change (normalizedIntervalMeasure Set.univ).toNNReal = 1
      rw [normalizedIntervalMeasure_univ]
      norm_num
    simp [hmass]

/-- Full entry gives the concrete outer-weight envelope for every normalized
hidden-response feature. -/
theorem fullEntryEvent_norm_initialHiddenResponseFeatureL2_le
    {n r : ℕ} (B A W H : ℝ) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H) (k : Fin n) (i : Fin r) :
    ‖initialHiddenResponseFeatureL2 (nonAmplitudeEnvironmentTuple n r z) k i‖ ≤ W := by
  calc
    ‖initialHiddenResponseFeatureL2 (nonAmplitudeEnvironmentTuple n r z) k i‖ ≤
        |initialOuterWeightFromEnvironment (nonAmplitudeEnvironmentTuple n r z) k i| :=
      norm_initialHiddenResponseFeatureL2_le_abs_initialOuterWeight _ _ _
    _ = |(decodeInitialization z).1.outerWeight k i| := by
      rw [initialOuterWeightFromEnvironment_nonAmplitudeEnvironmentTuple]
    _ ≤ W := fullEntryEvent_decoded_outerWeight_bounds B A W H z hz k i

/-- Evaluating the Euclidean normalized source map in hidden component `i`
is the normalized sum of its hidden-response features. -/
theorem sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_apply_some
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (ξ : InitialAmplitudeEuclideanSpace n)
    (i : Fin r) :
    (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e ξ) (some i) =
      (Real.sqrt (n : ℝ))⁻¹ • initialHiddenResponseL2LinearMap e i
        (EuclideanSpace.equiv (Fin n) ℝ ξ) := by
  rfl

/-- If every response feature in one hidden row has normalized `L²` norm at
most `R`, then that component of the normalized source map has norm at most
`R‖ξ‖`. -/
theorem norm_sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_apply_some_le
    {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (ξ : InitialAmplitudeEuclideanSpace n) (i : Fin r) {R : ℝ} (hR : 0 ≤ R)
    (hfeature : ∀ k, ‖initialHiddenResponseFeatureL2 e k i‖ ≤ R) :
    ‖(sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e ξ) (some i)‖ ≤ R * ‖ξ‖ := by
  let a : Fin n → ℝ := EuclideanSpace.equiv (Fin n) ℝ ξ
  let φ : Fin n → Lp ℝ 2 normalizedIntervalMeasure := fun k ↦
    initialHiddenResponseFeatureL2 e k i
  have hn_real : (0 : ℝ) < n := by
    exact_mod_cast Nat.pos_of_ne_zero hn
  have htri : ‖∑ k, a k • φ k‖ ≤ R * ∑ k, |a k| := by
    calc
      ‖∑ k, a k • φ k‖ ≤ ∑ k, ‖a k • φ k‖ := norm_sum_le _ _
      _ = ∑ k, |a k| * ‖φ k‖ := by
        apply Finset.sum_congr rfl
        intro k _
        rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ k, |a k| * R := by
        apply Finset.sum_le_sum
        intro k _
        exact mul_le_mul_of_nonneg_left (hfeature k) (abs_nonneg _)
      _ = R * ∑ k, |a k| := by
        calc
          ∑ k, |a k| * R = ∑ k, R * |a k| := by
            apply Finset.sum_congr rfl
            intro k _
            ring
          _ = R * ∑ k, |a k| := by rw [Finset.mul_sum]
  have hsq : (∑ k, |a k|) ^ 2 ≤ (n : ℝ) * ∑ k, a k ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k : Fin n ↦ |a k|)
      (fun _ ↦ (1 : ℝ))
    simpa [pow_two, nsmul_eq_mul, mul_comm] using h
  have hnorm : (∑ k, a k ^ 2) = ‖ξ‖ ^ 2 := by
    dsimp [a]
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  have hscale_sq : ((Real.sqrt (n : ℝ))⁻¹ * ∑ k, |a k|) ^ 2 ≤ ‖ξ‖ ^ 2 := by
    calc
      ((Real.sqrt (n : ℝ))⁻¹ * ∑ k, |a k|) ^ 2 =
          (n : ℝ)⁻¹ * (∑ k, |a k|) ^ 2 := by
        rw [mul_pow, inv_pow, Real.sq_sqrt hn_real.le]
      _ ≤ (n : ℝ)⁻¹ * ((n : ℝ) * ∑ k, a k ^ 2) := by
        exact mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = ∑ k, a k ^ 2 := by field_simp
      _ = ‖ξ‖ ^ 2 := hnorm
  have hscale : (Real.sqrt (n : ℝ))⁻¹ * ∑ k, |a k| ≤ ‖ξ‖ := by
    exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hscale_sq
  rw [sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_apply_some,
    initialHiddenResponseL2LinearMap, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (Real.sqrt_pos.2 hn_real))]
  change (Real.sqrt (n : ℝ))⁻¹ * ‖∑ k, a k • φ k‖ ≤ R * ‖ξ‖
  calc
    (Real.sqrt (n : ℝ))⁻¹ * ‖∑ k, a k • φ k‖ ≤
        (Real.sqrt (n : ℝ))⁻¹ * (R * ∑ k, |a k|) :=
      mul_le_mul_of_nonneg_left htri (by positivity)
    _ = R * ((Real.sqrt (n : ℝ))⁻¹ * ∑ k, |a k|) := by ring
    _ ≤ R * ‖ξ‖ := mul_le_mul_of_nonneg_left hscale hR

/-- On full entry, the normalized hidden-response source component is
contractive with the actual row-weight envelope `W`. -/
theorem
    fullEntryEvent_norm_sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_apply_some_le
    {n r : ℕ} (hn : n ≠ 0) (B A W H : ℝ) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H) (ξ : InitialAmplitudeEuclideanSpace n) (i : Fin r)
    (hW : 0 ≤ W) :
    ‖(sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
        (nonAmplitudeEnvironmentTuple n r z) ξ) (some i)‖ ≤ W * ‖ξ‖ := by
  exact norm_sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_apply_some_le hn
    (nonAmplitudeEnvironmentTuple n r z) ξ i hW
    (fullEntryEvent_norm_initialHiddenResponseFeatureL2_le B A W H z hz · i)

end

end MMNNTrain
