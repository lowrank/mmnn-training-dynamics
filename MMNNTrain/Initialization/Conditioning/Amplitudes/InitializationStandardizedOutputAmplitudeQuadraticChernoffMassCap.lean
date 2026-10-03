import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationStandardizedOutputAmplitudeQuadraticChernoffSupport

/-!
An energy-and-cap reduction for standardized output-amplitude Chernoff tails.

A lower bound on the total deterministic weight and an upper coordinate cap
produce a large thresholded support.  This is the economical deterministic
input for the existing support-floor tail; it does not prove either energy
bound for an MMNN covariance direction.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- A nonnegative finite weight family with sufficiently large total mass has
at least `m` coordinates above any specified threshold. -/
theorem card_filter_le_weight_of_sum_lower_of_upper
    (n m : ℕ) (weight : Fin n → ℝ) (lower upper mass : ℝ)
    (hlower : 0 ≤ lower) (hupper : 0 ≤ upper)
    (hweight_upper : ∀ k, weight k ≤ upper)
    (hmass : mass ≤ ∑ k, weight k)
    (hseparation : (m : ℝ) * upper + (n : ℝ) * lower < mass) :
    m ≤ (Finset.univ.filter fun k => lower ≤ weight k).card := by
  classical
  let support : Finset (Fin n) := Finset.univ.filter fun k => lower ≤ weight k
  by_contra hcard
  have hcard_lt : support.card < m := Nat.lt_of_not_ge hcard
  have hcard_real : (support.card : ℝ) ≤ m := by
    exact_mod_cast Nat.le_of_lt hcard_lt
  have hsupported : (∑ k ∈ support, weight k) ≤ (support.card : ℝ) * upper := by
    calc
      ∑ k ∈ support, weight k ≤ ∑ _k ∈ support, upper :=
        Finset.sum_le_sum fun k _ ↦ hweight_upper k
      _ = (support.card : ℝ) * upper := by simp [nsmul_eq_mul]
  have hunsupported :
      (∑ k ∈ Finset.univ.filter (fun k => ¬ lower ≤ weight k), weight k) ≤
        (n : ℝ) * lower := by
    calc
      ∑ k ∈ Finset.univ.filter (fun k => ¬ lower ≤ weight k), weight k ≤
          ∑ _k ∈ Finset.univ.filter (fun k => ¬ lower ≤ weight k), lower := by
            apply Finset.sum_le_sum
            intro k hk
            exact (lt_of_not_ge (Finset.mem_filter.mp hk).2).le
      _ ≤ ∑ _k : Fin n, lower := by
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ ↦ hlower)
      _ = (n : ℝ) * lower := by simp [nsmul_eq_mul]
  have hsum : (∑ k, weight k) ≤ (support.card : ℝ) * upper + (n : ℝ) * lower := by
    calc
      ∑ k, weight k =
          (∑ k ∈ support, weight k) +
            ∑ k ∈ Finset.univ.filter (fun k => ¬ lower ≤ weight k), weight k := by
              simpa only [support] using
                (Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
                  (p := fun k => lower ≤ weight k) weight).symm
      _ ≤ (support.card : ℝ) * upper + (n : ℝ) * lower :=
        add_le_add hsupported hunsupported
  have htotal : (∑ k, weight k) ≤ (m : ℝ) * upper + (n : ℝ) * lower :=
    hsum.trans (add_le_add (mul_le_mul_of_nonneg_right hcard_real hupper) le_rfl)
  exact (not_le_of_gt hseparation) (hmass.trans htotal)

/-- A total lower weight and coordinate cap give a scalar Chernoff lower tail
with an explicit number of thresholded coordinates. -/
theorem
    initialization_standardizedOutputAmplitude_weighted_sq_measureReal_le_chernoff_of_sum_lower_of_upper
    (n r m : ℕ) (hn : n ≠ 0) (weight : Fin n → ℝ)
    (threshold c lower upper mass : ℝ)
    (hc : 0 ≤ c) (hlower : 0 ≤ lower) (hupper : 0 ≤ upper)
    (hweight : ∀ k, 0 ≤ weight k) (hweight_upper : ∀ k, weight k ≤ upper)
    (hmass : mass ≤ ∑ k, weight k)
    (hseparation : (m : ℝ) * upper + (n : ℝ) * lower < mass) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      {z | ∑ k, weight k *
        initializationStandardizedOutputAmplitudeVector n r z k ^ 2 ≤ threshold} ≤
      Real.exp (c * threshold / 2) *
        (Real.sqrt (1 + c * lower * (1 / 3 : ℝ)))⁻¹ ^ m := by
  classical
  let support : Finset (Fin n) := Finset.univ.filter fun k => lower ≤ weight k
  have hcard : m ≤ support.card := by
    simpa only [support] using
      card_filter_le_weight_of_sum_lower_of_upper n m weight lower upper mass hlower hupper
        hweight_upper hmass hseparation
  have hsupport_lower : ∀ k ∈ support, lower ≤ weight k := by
    intro k hk
    exact (Finset.mem_filter.mp hk).2
  have htail :=
    initialization_standardizedOutputAmplitude_weighted_sq_measureReal_le_chernoff_of_support_lower n r hn
      weight threshold c lower support hc hlower hweight hsupport_lower
  let base : ℝ := (Real.sqrt (1 + c * lower * (1 / 3 : ℝ)))⁻¹
  have hbase_nonneg : 0 ≤ base := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hbase_le_one : base ≤ 1 := by
    have hterm : 0 ≤ c * lower * (1 / 3 : ℝ) :=
      mul_nonneg (mul_nonneg hc hlower) (by norm_num)
    apply (inv_le_one₀ (Real.sqrt_pos.2 (by linarith))).2
    rw [Real.one_le_sqrt]
    linarith
  have hpower : base ^ support.card ≤ base ^ m := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hcard
    rw [hd, pow_add]
    exact
      mul_le_of_le_one_right (pow_nonneg hbase_nonneg _)
        (pow_le_one₀ hbase_nonneg hbase_le_one)
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        {z | ∑ k, weight k *
          initializationStandardizedOutputAmplitudeVector n r z k ^ 2 ≤ threshold} ≤
      Real.exp (c * threshold / 2) * base ^ support.card := by
        simpa only [base] using htail
    _ ≤ Real.exp (c * threshold / 2) * base ^ m :=
      mul_le_mul_of_nonneg_left hpower (Real.exp_pos _).le

end

end MMNNTrain
