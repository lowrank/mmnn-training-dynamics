import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickResponseMatrixPrimitive

/-!
# Quadratic-to-bilinear matrix-field bound

The Gaussian matrix field is symmetric. A uniform bound on all its quadratic
projections therefore controls the bilinear projection needed when a response
is transported along a hidden-curve segment.
-/

namespace MMNNTrain

noncomputable section

/-- A weighted sum of squared projections of the outer rows. -/
def rowQuadratic {n r : ℕ} (W : Fin n → Fin r → ℝ)
    (c : Fin n → ℝ) (u : Fin r → ℝ) : ℝ :=
  ∑ k, c k * (∑ i, u i * W k i) ^ 2

/-- Its symmetric bilinear companion. -/
def rowBilinear {n r : ℕ} (W : Fin n → Fin r → ℝ)
    (c : Fin n → ℝ) (u v : Fin r → ℝ) : ℝ :=
  ∑ k, c k * (∑ i, u i * W k i) * (∑ i, v i * W k i)

private theorem rowQuadratic_polarization {n r : ℕ}
    (W : Fin n → Fin r → ℝ) (c : Fin n → ℝ)
    (u v : Fin r → ℝ) :
    rowQuadratic W c (fun i ↦ u i + v i) -
      rowQuadratic W c (fun i ↦ u i - v i) =
        4 * rowBilinear W c u v := by
  unfold rowQuadratic rowBilinear
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have hp : (∑ i, (u i + v i) * W k i) =
      (∑ i, u i * W k i) + ∑ i, v i * W k i := by
    simp only [add_mul, Finset.sum_add_distrib]
  have hm : (∑ i, (u i - v i) * W k i) =
      (∑ i, u i * W k i) - ∑ i, v i * W k i := by
    simp only [sub_mul, Finset.sum_sub_distrib]
  rw [hp, hm]
  ring

private theorem rowEnergy_parallelogram {r : ℕ} (u v : Fin r → ℝ) :
    (∑ i, (u i + v i) ^ 2) + (∑ i, (u i - v i) ^ 2) =
      2 * ((∑ i, u i ^ 2) + ∑ i, v i ^ 2) := by
  calc
    (∑ i, (u i + v i) ^ 2) + (∑ i, (u i - v i) ^ 2) =
        ∑ i, ((u i + v i) ^ 2 + (u i - v i) ^ 2) := by
      rw [Finset.sum_add_distrib]
    _ = ∑ i, 2 * (u i ^ 2 + v i ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = 2 * ((∑ i, u i ^ 2) + ∑ i, v i ^ 2) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]

private theorem abs_rowBilinear_le_half_energy {n r : ℕ}
    (W : Fin n → Fin r → ℝ) (c : Fin n → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hquad : ∀ w : Fin r → ℝ,
      |rowQuadratic W c w| ≤ M * ∑ i, w i ^ 2)
    (u v : Fin r → ℝ) :
    |rowBilinear W c u v| ≤
      (M / 2) * ((∑ i, u i ^ 2) + ∑ i, v i ^ 2) := by
  let p : Fin r → ℝ := fun i ↦ u i + v i
  let m : Fin r → ℝ := fun i ↦ u i - v i
  have hpol : rowQuadratic W c p - rowQuadratic W c m =
      4 * rowBilinear W c u v := rowQuadratic_polarization W c u v
  have htriangle := abs_sub (rowQuadratic W c p) (rowQuadratic W c m)
  have hp := hquad p
  have hm := hquad m
  have hpar := rowEnergy_parallelogram u v
  rw [hpol] at htriangle
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)] at htriangle
  nlinarith [mul_nonneg hM (show 0 ≤ (∑ i, u i ^ 2) + ∑ i, v i ^ 2 by positivity)]

/-- A symmetric row field with bounded quadratic projections has the same
operator bound on every bilinear projection. -/
theorem abs_rowBilinear_le_of_quadratic_bound {n r : ℕ}
    (W : Fin n → Fin r → ℝ) (c : Fin n → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hquad : ∀ w : Fin r → ℝ,
      |rowQuadratic W c w| ≤ M * ∑ i, w i ^ 2)
    (u v : Fin r → ℝ) :
    |rowBilinear W c u v| ≤
      M * Real.sqrt (∑ i, u i ^ 2) * Real.sqrt (∑ i, v i ^ 2) := by
  let U : ℝ := ∑ i, u i ^ 2
  let V : ℝ := ∑ i, v i ^ 2
  have hU : 0 ≤ U := Finset.sum_nonneg fun i _ ↦ sq_nonneg (u i)
  have hV : 0 ≤ V := Finset.sum_nonneg fun i _ ↦ sq_nonneg (v i)
  by_cases hU0 : U = 0
  · have hu0 (i : Fin r) : u i = 0 := by
      have hi : u i ^ 2 ≤ U :=
        Finset.single_le_sum (fun j _ ↦ sq_nonneg (u j)) (Finset.mem_univ i)
      nlinarith [sq_nonneg (u i)]
    simp [rowBilinear, hu0]
  by_cases hV0 : V = 0
  · have hv0 (i : Fin r) : v i = 0 := by
      have hi : v i ^ 2 ≤ V :=
        Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ i)
      nlinarith [sq_nonneg (v i)]
    simp [rowBilinear, hv0]
  have hUpos : 0 < U := lt_of_le_of_ne hU (Ne.symm hU0)
  have hVpos : 0 < V := lt_of_le_of_ne hV (Ne.symm hV0)
  let su := Real.sqrt U
  let sv := Real.sqrt V
  have hsu : 0 < su := Real.sqrt_pos.2 hUpos
  have hsv : 0 < sv := Real.sqrt_pos.2 hVpos
  let un : Fin r → ℝ := fun i ↦ u i / su
  let vn : Fin r → ℝ := fun i ↦ v i / sv
  have hun : (∑ i, un i ^ 2) = 1 := by
    dsimp [un]
    calc
      (∑ i, (u i / su) ^ 2) = U / su ^ 2 := by
        simp only [div_pow, ← Finset.sum_div]
        rfl
      _ = 1 := by rw [Real.sq_sqrt hUpos.le]; exact div_self (ne_of_gt hUpos)
  have hvn : (∑ i, vn i ^ 2) = 1 := by
    dsimp [vn]
    calc
      (∑ i, (v i / sv) ^ 2) = V / sv ^ 2 := by
        simp only [div_pow, ← Finset.sum_div]
        rfl
      _ = 1 := by rw [Real.sq_sqrt hVpos.le]; exact div_self (ne_of_gt hVpos)
  have hunit := abs_rowBilinear_le_half_energy W c M hM hquad un vn
  rw [hun, hvn] at hunit
  have hunit' : |rowBilinear W c un vn| ≤ M := by nlinarith
  have hscale : rowBilinear W c u v = su * sv * rowBilinear W c un vn := by
    unfold rowBilinear
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    have hu : (∑ i, u i * W k i) = su * (∑ i, un i * W k i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [un]
      field_simp [ne_of_gt hsu]
    have hv : (∑ i, v i * W k i) = sv * (∑ i, vn i * W k i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [vn]
      field_simp [ne_of_gt hsv]
    rw [hu, hv]
    ring
  rw [hscale, abs_mul, abs_mul, abs_of_pos hsu, abs_of_pos hsv]
  dsimp [su, sv]
  nlinarith [mul_nonneg (Real.sqrt_nonneg U) (Real.sqrt_nonneg V)]

#print axioms abs_rowBilinear_le_of_quadratic_bound

end

end MMNNTrain
