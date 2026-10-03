import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickResponseMatrixPrimitive
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Deterministic off-net modulus of the anchored matrix field

The modulus uses only outer-row norm and initialized-amplitude energy caps.
It is uniform over both hidden sites and unit directions, including sites
selected after the random initialization. No probability assertion is made.
-/

namespace MMNNTrain

noncomputable section

private theorem row_dot_abs_le_one {n r : ℕ} (W : Fin n → Fin r → ℝ)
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

private theorem row_dot_site_abs_le_distance {n r : ℕ} (W : Fin n → Fin r → ℝ)
    (hrow : ∀ k, ∑ i, W k i ^ 2 ≤ 1)
    (z z' : Fin r → ℝ) (k : Fin n) :
    |∑ i, W k i * z i - ∑ i, W k i * z' i| ≤
      Real.sqrt (∑ i, (z i - z' i) ^ 2) := by
  have hrep : (∑ i, W k i * z i) - ∑ i, W k i * z' i =
      ∑ i, (z i - z' i) * W k i := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hrep]
  have h := postKick_abs_fin_dot_le_sqrt_energy_mul_sqrt_energy
    (fun i ↦ z i - z' i) (W k)
  have hw' : Real.sqrt (∑ i, W k i ^ 2) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt (hrow k)
  nlinarith [Real.sqrt_nonneg (∑ i, (z i - z' i) ^ 2)]

/-- The matrix quadratic is one-Lipschitz in its hidden site after
factoring out the amplitude ℓ¹ norm. -/
theorem postKickAnchoredMatrixField_site_modulus_l1
    {n r : ℕ} (W : Fin n → Fin r → ℝ) (B : Fin n → ℝ)
    (A : Fin n → ℝ) (z z' u : Fin r → ℝ)
    (hrow : ∀ k, ∑ i, W k i ^ 2 ≤ 1)
    (hu : ∑ i, u i ^ 2 ≤ 1) :
    |postKickAnchoredMatrixFieldQuadratic W B z u A -
      postKickAnchoredMatrixFieldQuadratic W B z' u A| ≤
      (∑ k, |A k|) * Real.sqrt (∑ i, (z i - z' i) ^ 2) := by
  let D := Real.sqrt (∑ i, (z i - z' i) ^ 2)
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hdiff : postKickAnchoredMatrixFieldQuadratic W B z u A -
      postKickAnchoredMatrixFieldQuadratic W B z' u A =
      ∑ k, ((∑ i, u i * W k i) ^ 2 * A k) *
        (Real.sin (B k + ∑ i, W k i * z i) -
          Real.sin (B k + ∑ i, W k i * z' i)) := by
    unfold postKickAnchoredMatrixFieldQuadratic
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hdiff]
  calc
    |∑ k, ((∑ i, u i * W k i) ^ 2 * A k) *
      (Real.sin (B k + ∑ i, W k i * z i) -
        Real.sin (B k + ∑ i, W k i * z' i))| ≤
        ∑ k, |((∑ i, u i * W k i) ^ 2 * A k) *
          (Real.sin (B k + ∑ i, W k i * z i) -
            Real.sin (B k + ∑ i, W k i * z' i))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, |A k| * D := by
      apply Finset.sum_le_sum
      intro k _
      have hq := row_dot_abs_le_one W hrow u hu k
      have hphase : |(B k + ∑ i, W k i * z i) -
          (B k + ∑ i, W k i * z' i)| ≤ D := by
        simpa only [add_sub_add_left_eq_sub] using
          row_dot_site_abs_le_distance W hrow z z' k
      have hsin := (Real.abs_sin_sub_sin_le
        (B k + ∑ i, W k i * z i)
        (B k + ∑ i, W k i * z' i)).trans hphase
      rw [abs_mul, abs_mul, abs_pow]
      have hq2 : |∑ i, u i * W k i| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg _) hq
      have hcoef : |∑ i, u i * W k i| ^ 2 * |A k| ≤ |A k| := by
        nlinarith [abs_nonneg (A k)]
      exact (mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hsin (abs_nonneg _))
    _ = (∑ k, |A k|) * D := by rw [Finset.sum_mul]

/-- A rowwise difference of squared projections is two-Lipschitz in the
unit direction, with Euclidean distance on directions. -/
private theorem row_projection_sq_direction_modulus
    {n r : ℕ} (W : Fin n → Fin r → ℝ)
    (hrow : ∀ k, ∑ i, W k i ^ 2 ≤ 1)
    (u v : Fin r → ℝ)
    (hu : ∑ i, u i ^ 2 ≤ 1) (hv : ∑ i, v i ^ 2 ≤ 1) (k : Fin n) :
    |(∑ i, u i * W k i) ^ 2 - (∑ i, v i * W k i) ^ 2| ≤
      2 * Real.sqrt (∑ i, (u i - v i) ^ 2) := by
  let qu := ∑ i, u i * W k i
  let qv := ∑ i, v i * W k i
  have hqdiff : |qu - qv| ≤ Real.sqrt (∑ i, (u i - v i) ^ 2) := by
    simpa only [qu, qv, mul_comm] using row_dot_site_abs_le_distance W hrow u v k
  have hqu := row_dot_abs_le_one W hrow u hu k
  have hqv := row_dot_abs_le_one W hrow v hv k
  have hqsum : |qu + qv| ≤ 2 := by
    calc
      |qu + qv| ≤ |qu| + |qv| := abs_add_le _ _
      _ ≤ 2 := by change |qu| ≤ 1 at hqu; change |qv| ≤ 1 at hqv; linarith
  have hfactor : qu ^ 2 - qv ^ 2 = (qu - qv) * (qu + qv) := by ring
  rw [hfactor, abs_mul]
  nlinarith [mul_nonneg (sub_nonneg.mpr hqdiff) (abs_nonneg (qu + qv)),
    mul_nonneg (sub_nonneg.mpr hqsum)
      (Real.sqrt_nonneg (∑ i, (u i - v i) ^ 2))]

/-- The matrix quadratic is two-Lipschitz in its unit direction after
factoring out the amplitude ℓ¹ norm. -/
theorem postKickAnchoredMatrixField_direction_modulus_l1
    {n r : ℕ} (W : Fin n → Fin r → ℝ) (B : Fin n → ℝ)
    (A : Fin n → ℝ) (z u v : Fin r → ℝ)
    (hrow : ∀ k, ∑ i, W k i ^ 2 ≤ 1)
    (hu : ∑ i, u i ^ 2 ≤ 1) (hv : ∑ i, v i ^ 2 ≤ 1) :
    |postKickAnchoredMatrixFieldQuadratic W B z u A -
      postKickAnchoredMatrixFieldQuadratic W B z v A| ≤
      2 * (∑ k, |A k|) * Real.sqrt (∑ i, (u i - v i) ^ 2) := by
  let D := Real.sqrt (∑ i, (u i - v i) ^ 2)
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hdiff : postKickAnchoredMatrixFieldQuadratic W B z u A -
      postKickAnchoredMatrixFieldQuadratic W B z v A =
      ∑ k, ((∑ i, u i * W k i) ^ 2 - (∑ i, v i * W k i) ^ 2) *
        A k * Real.sin (B k + ∑ i, W k i * z i) := by
    unfold postKickAnchoredMatrixFieldQuadratic
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hdiff]
  calc
    |∑ k, ((∑ i, u i * W k i) ^ 2 - (∑ i, v i * W k i) ^ 2) *
      A k * Real.sin (B k + ∑ i, W k i * z i)| ≤
        ∑ k, |((∑ i, u i * W k i) ^ 2 - (∑ i, v i * W k i) ^ 2) *
          A k * Real.sin (B k + ∑ i, W k i * z i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, 2 * |A k| * D := by
      apply Finset.sum_le_sum
      intro k _
      have hq := row_projection_sq_direction_modulus W hrow u v hu hv k
      have hsin := Real.abs_sin_le_one (B k + ∑ i, W k i * z i)
      rw [abs_mul, abs_mul]
      have hcoef :
          |(∑ i, u i * W k i) ^ 2 - (∑ i, v i * W k i) ^ 2| * |A k| ≤
            (2 * D) * |A k| :=
        mul_le_mul_of_nonneg_right hq (abs_nonneg _)
      calc
        |(∑ i, u i * W k i) ^ 2 - (∑ i, v i * W k i) ^ 2| *
            |A k| * |Real.sin (B k + ∑ i, W k i * z i)| ≤
          ((2 * D) * |A k|) * |Real.sin (B k + ∑ i, W k i * z i)| :=
          mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
        _ ≤ ((2 * D) * |A k|) * 1 :=
          mul_le_mul_of_nonneg_left hsin (by positivity)
        _ = 2 * |A k| * D := by ring
    _ = (∑ k, 2 * |A k|) * D := by rw [Finset.sum_mul]
    _ = 2 * (∑ k, |A k|) * D := by rw [Finset.mul_sum]

/-- Amplitude energy controls the ℓ¹ mass used in both off-net moduli. -/
theorem sum_abs_amplitude_le_sqrt_width_mul_energy
    {n : ℕ} (A : Fin n → ℝ) :
    (∑ k, |A k|) ≤
      Real.sqrt (n : ℝ) * Real.sqrt (∑ k, A k ^ 2) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin n))
    (fun _ ↦ (1 : ℝ)) (fun k ↦ |A k|)
  simpa only [one_mul, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    mul_one, one_pow, sq_abs] using h

/-- Joint site-direction off-net modulus on unit directions, with the
explicit amplitude-energy and outer-row caps. -/
theorem postKickAnchoredMatrixField_joint_offNet_modulus
    {n r : ℕ} (W : Fin n → Fin r → ℝ) (B : Fin n → ℝ)
    (A : Fin n → ℝ) (z z' u v : Fin r → ℝ)
    (hrow : ∀ k, ∑ i, W k i ^ 2 ≤ 1)
    (hu : ∑ i, u i ^ 2 ≤ 1) (hv : ∑ i, v i ^ 2 ≤ 1)
    {E : ℝ} (hE : ∑ k, A k ^ 2 ≤ E) :
    |postKickAnchoredMatrixFieldQuadratic W B z u A -
      postKickAnchoredMatrixFieldQuadratic W B z' v A| ≤
      Real.sqrt (n : ℝ) * Real.sqrt E *
        (Real.sqrt (∑ i, (z i - z' i) ^ 2) +
          2 * Real.sqrt (∑ i, (u i - v i) ^ 2)) := by
  have hA : (∑ k, |A k|) ≤ Real.sqrt (n : ℝ) * Real.sqrt E := by
    exact (sum_abs_amplitude_le_sqrt_width_mul_energy A).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hE) (Real.sqrt_nonneg _))
  have hz := postKickAnchoredMatrixField_site_modulus_l1 W B A z z' u hrow hu
  have hu' := postKickAnchoredMatrixField_direction_modulus_l1 W B A z' u v hrow hu hv
  have htri :
      |postKickAnchoredMatrixFieldQuadratic W B z u A -
          postKickAnchoredMatrixFieldQuadratic W B z' v A| ≤
        |postKickAnchoredMatrixFieldQuadratic W B z u A -
          postKickAnchoredMatrixFieldQuadratic W B z' u A| +
        |postKickAnchoredMatrixFieldQuadratic W B z' u A -
          postKickAnchoredMatrixFieldQuadratic W B z' v A| := by
    calc
      |postKickAnchoredMatrixFieldQuadratic W B z u A -
          postKickAnchoredMatrixFieldQuadratic W B z' v A| =
        |(postKickAnchoredMatrixFieldQuadratic W B z u A -
            postKickAnchoredMatrixFieldQuadratic W B z' u A) +
          (postKickAnchoredMatrixFieldQuadratic W B z' u A -
            postKickAnchoredMatrixFieldQuadratic W B z' v A)| := by
          congr 1
          ring
      _ ≤ _ := abs_add_le _ _
  have hDsite : 0 ≤ Real.sqrt (∑ i, (z i - z' i) ^ 2) := Real.sqrt_nonneg _
  have hDdir : 0 ≤ Real.sqrt (∑ i, (u i - v i) ^ 2) := Real.sqrt_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right hA hDsite,
    mul_le_mul_of_nonneg_right hA hDdir]

#print axioms postKickAnchoredMatrixField_joint_offNet_modulus

end

end MMNNTrain
