import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickMatrixFieldOffNetModulus

/-!
# Deterministic off-net modulus of the anchored first vector field

The cosine response has a unit Lipschitz constant in both its hidden site
and its unit direction, after factoring out the amplitude `ℓ¹` mass.
-/

namespace MMNNTrain

noncomputable section

private theorem firstField_rowDot_abs_le_one {n r : ℕ}
    (W : Fin n → Fin r → ℝ)
    (hrow : ∀ k, ∑ i, W k i ^ 2 ≤ 1)
    (u : Fin r → ℝ) (hu : ∑ i, u i ^ 2 ≤ 1) (k : Fin n) :
    |∑ i, u i * W k i| ≤ 1 := by
  have h := postKick_abs_fin_dot_le_sqrt_energy_mul_sqrt_energy u (W k)
  have hu' : Real.sqrt (∑ i, u i ^ 2) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt hu
  have hw' : Real.sqrt (∑ i, W k i ^ 2) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt (hrow k)
  nlinarith [Real.sqrt_nonneg (∑ i, u i ^ 2),
    Real.sqrt_nonneg (∑ i, W k i ^ 2)]

private theorem firstField_rowDot_difference_abs_le_distance {n r : ℕ}
    (W : Fin n → Fin r → ℝ)
    (hrow : ∀ k, ∑ i, W k i ^ 2 ≤ 1)
    (u v : Fin r → ℝ) (k : Fin n) :
    |∑ i, u i * W k i - ∑ i, v i * W k i| ≤
      Real.sqrt (∑ i, (u i - v i) ^ 2) := by
  have hrep : (∑ i, u i * W k i) - ∑ i, v i * W k i =
      ∑ i, (u i - v i) * W k i := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hrep]
  have h := postKick_abs_fin_dot_le_sqrt_energy_mul_sqrt_energy
    (fun i ↦ u i - v i) (W k)
  have hw' : Real.sqrt (∑ i, W k i ^ 2) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt (hrow k)
  nlinarith [Real.sqrt_nonneg (∑ i, (u i - v i) ^ 2)]

/-- The anchored first response is one-Lipschitz in its hidden site,
factoring out the amplitude `ℓ¹` mass. -/
theorem postKickAnchoredResponseProjection_site_modulus_l1
    {n r : ℕ} (W : Fin n → Fin r → ℝ) (B : Fin n → ℝ)
    (A : Fin n → ℝ) (z z' u : Fin r → ℝ)
    (hrow : ∀ k, ∑ i, W k i ^ 2 ≤ 1)
    (hu : ∑ i, u i ^ 2 ≤ 1) :
    |postKickAnchoredResponseProjection W B z u A -
      postKickAnchoredResponseProjection W B z' u A| ≤
      (∑ k, |A k|) * Real.sqrt (∑ i, (z i - z' i) ^ 2) := by
  let D := Real.sqrt (∑ i, (z i - z' i) ^ 2)
  have hdiff : postKickAnchoredResponseProjection W B z u A -
      postKickAnchoredResponseProjection W B z' u A =
      ∑ k, ((∑ i, u i * W k i) * A k) *
        (Real.cos (B k + ∑ i, W k i * z i) -
          Real.cos (B k + ∑ i, W k i * z' i)) := by
    unfold postKickAnchoredResponseProjection
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hdiff]
  calc
    |∑ k, ((∑ i, u i * W k i) * A k) *
        (Real.cos (B k + ∑ i, W k i * z i) -
          Real.cos (B k + ∑ i, W k i * z' i))| ≤
        ∑ k, |((∑ i, u i * W k i) * A k) *
          (Real.cos (B k + ∑ i, W k i * z i) -
            Real.cos (B k + ∑ i, W k i * z' i))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, |A k| * D := by
      apply Finset.sum_le_sum
      intro k _
      have hq := firstField_rowDot_abs_le_one W hrow u hu k
      have hphase : |(B k + ∑ i, W k i * z i) -
          (B k + ∑ i, W k i * z' i)| ≤ D := by
        simpa only [add_sub_add_left_eq_sub, mul_comm] using
          firstField_rowDot_difference_abs_le_distance W hrow z z' k
      have hcos := (Real.abs_cos_sub_cos_le
        (B k + ∑ i, W k i * z i)
        (B k + ∑ i, W k i * z' i)).trans hphase
      rw [abs_mul, abs_mul]
      have hcoef : |∑ i, u i * W k i| * |A k| ≤ |A k| := by
        nlinarith [abs_nonneg (A k)]
      exact (mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hcos (abs_nonneg _))
    _ = (∑ k, |A k|) * D := by rw [Finset.sum_mul]

/-- The anchored first response is one-Lipschitz in its direction. -/
theorem postKickAnchoredResponseProjection_direction_modulus_l1
    {n r : ℕ} (W : Fin n → Fin r → ℝ) (B : Fin n → ℝ)
    (A : Fin n → ℝ) (z u v : Fin r → ℝ)
    (hrow : ∀ k, ∑ i, W k i ^ 2 ≤ 1) :
    |postKickAnchoredResponseProjection W B z u A -
      postKickAnchoredResponseProjection W B z v A| ≤
      (∑ k, |A k|) * Real.sqrt (∑ i, (u i - v i) ^ 2) := by
  let D := Real.sqrt (∑ i, (u i - v i) ^ 2)
  have hdiff : postKickAnchoredResponseProjection W B z u A -
      postKickAnchoredResponseProjection W B z v A =
      ∑ k, ((∑ i, u i * W k i) - (∑ i, v i * W k i)) * A k *
        Real.cos (B k + ∑ i, W k i * z i) := by
    unfold postKickAnchoredResponseProjection
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hdiff]
  calc
    |∑ k, ((∑ i, u i * W k i) - (∑ i, v i * W k i)) * A k *
        Real.cos (B k + ∑ i, W k i * z i)| ≤
        ∑ k, |((∑ i, u i * W k i) - (∑ i, v i * W k i)) * A k *
          Real.cos (B k + ∑ i, W k i * z i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, |A k| * D := by
      apply Finset.sum_le_sum
      intro k _
      have hq := firstField_rowDot_difference_abs_le_distance W hrow u v k
      have hcos := Real.abs_cos_le_one (B k + ∑ i, W k i * z i)
      rw [abs_mul, abs_mul]
      calc
        |(∑ i, u i * W k i) - (∑ i, v i * W k i)| * |A k| *
            |Real.cos (B k + ∑ i, W k i * z i)| ≤
          (D * |A k|) * |Real.cos (B k + ∑ i, W k i * z i)| :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hq (abs_nonneg _)) (abs_nonneg _)
        _ ≤ (D * |A k|) * 1 :=
          mul_le_mul_of_nonneg_left hcos (by positivity)
        _ = |A k| * D := by ring
    _ = (∑ k, |A k|) * D := by rw [Finset.sum_mul]

/-- Joint hidden-site/direction modulus for the actual cosine response. -/
theorem postKickAnchoredResponseProjection_joint_offNet_modulus
    {n r : ℕ} (W : Fin n → Fin r → ℝ) (B : Fin n → ℝ)
    (A : Fin n → ℝ) (z z' u v : Fin r → ℝ)
    (hrow : ∀ k, ∑ i, W k i ^ 2 ≤ 1)
    (hu : ∑ i, u i ^ 2 ≤ 1)
    {E : ℝ} (hE : ∑ k, A k ^ 2 ≤ E) :
    |postKickAnchoredResponseProjection W B z u A -
      postKickAnchoredResponseProjection W B z' v A| ≤
      Real.sqrt (n : ℝ) * Real.sqrt E *
        (Real.sqrt (∑ i, (z i - z' i) ^ 2) +
          Real.sqrt (∑ i, (u i - v i) ^ 2)) := by
  have hA : (∑ k, |A k|) ≤ Real.sqrt (n : ℝ) * Real.sqrt E :=
    (sum_abs_amplitude_le_sqrt_width_mul_energy A).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hE) (Real.sqrt_nonneg _))
  have hz := postKickAnchoredResponseProjection_site_modulus_l1
    W B A z z' u hrow hu
  have hu' := postKickAnchoredResponseProjection_direction_modulus_l1
    W B A z' u v hrow
  have htri :
      |postKickAnchoredResponseProjection W B z u A -
          postKickAnchoredResponseProjection W B z' v A| ≤
        |postKickAnchoredResponseProjection W B z u A -
          postKickAnchoredResponseProjection W B z' u A| +
        |postKickAnchoredResponseProjection W B z' u A -
          postKickAnchoredResponseProjection W B z' v A| := by
    calc
      |postKickAnchoredResponseProjection W B z u A -
          postKickAnchoredResponseProjection W B z' v A| =
        |(postKickAnchoredResponseProjection W B z u A -
            postKickAnchoredResponseProjection W B z' u A) +
          (postKickAnchoredResponseProjection W B z' u A -
            postKickAnchoredResponseProjection W B z' v A)| := by
          congr 1
          ring
      _ ≤ _ := abs_add_le _ _
  have hDs : 0 ≤ Real.sqrt (∑ i, (z i - z' i) ^ 2) := Real.sqrt_nonneg _
  have hDu : 0 ≤ Real.sqrt (∑ i, (u i - v i) ^ 2) := Real.sqrt_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right hA hDs,
    mul_le_mul_of_nonneg_right hA hDu]

#print axioms postKickAnchoredResponseProjection_joint_offNet_modulus

end

end MMNNTrain
