import MMNNTrain.Initialization.Trajectory.InitializationRenewalScalePositiveStrictCutoffTail
import MMNNTrain.Initialization.Compression.Spectral.InitializationLowerCutoffFiniteRankAmplitudeTail

/-!
# Spectral-dimension cancellation in the cutoff times lower radius

The renewal cutoff divides by the square root of the finite spectral
dimension. Multiplying by the rank-sized Gaussian lower-amplitude radius
cancels that dimension exactly, apart from the harmless unit slack.
-/

namespace MMNNTrain

noncomputable section

/-- The finite-rank Gaussian radius and dimension-normalized renewal cutoff
have a product controlled only by the width power and Gaussian log quantile. -/
theorem renewalScalePositiveStrictCutoff_mul_lowerCutoffFiniteRankRadius_le
    (n r M : ℕ) (hn : n ≠ 0) {delta : ℝ}
    (hdelta : 0 < delta) (hdeltaOne : delta ≤ 1) :
    renewalScalePositiveStrictCutoff n r M *
      initializationLowerCutoffFiniteRankGaussianRadius r M delta ≤
      (n : ℝ) ^ (-(1 : ℝ) / 8) *
        (Real.sqrt ((4 / 3 : ℝ) * (Real.log delta⁻¹ + 1 / 2)) + 1) := by
  let d : ℝ := (((r + 1) * (M + 1) : ℕ) : ℝ)
  let k : ℝ := (4 / 3 : ℝ) * (Real.log delta⁻¹ + 1 / 2)
  let x : ℝ := (n : ℝ) ^ (-(1 : ℝ) / 8)
  have hd : 1 ≤ d := by
    dsimp only [d]
    have hpos : 0 < (r + 1) * (M + 1) :=
      Nat.mul_pos (Nat.succ_pos r) (Nat.succ_pos M)
    exact_mod_cast (by omega : 1 ≤ (r + 1) * (M + 1))
  have hdsqrt : 1 ≤ Real.sqrt d := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hd
  have hdsqrtPos : 0 < Real.sqrt d := by linarith
  have hk : 0 ≤ k := by
    dsimp only [k]
    have hinv : (1 : ℝ) ≤ delta⁻¹ := (one_le_inv₀ hdelta).2 hdeltaOne
    have hlog : 0 ≤ Real.log delta⁻¹ := Real.log_nonneg hinv
    positivity
  have hx : 0 ≤ x := by
    dsimp only [x]
    exact (Real.rpow_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hn) _).le
  have hradius :
      initializationLowerCutoffFiniteRankGaussianRadius r M delta ≤
        Real.sqrt d * (Real.sqrt k + 1) := by
    change Real.sqrt ((4 * d / 3) * (Real.log delta⁻¹ + 1 / 2)) + 1 ≤
      Real.sqrt d * (Real.sqrt k + 1)
    have hfactor : (4 * d / 3) * (Real.log delta⁻¹ + 1 / 2) = d * k := by
      dsimp only [k]
      ring
    rw [hfactor]
    rw [Real.sqrt_mul (by linarith : 0 ≤ d)]
    nlinarith
  have hcutoff : renewalScalePositiveStrictCutoff n r M = x / Real.sqrt d := by
    rfl
  calc
    renewalScalePositiveStrictCutoff n r M *
        initializationLowerCutoffFiniteRankGaussianRadius r M delta ≤
      renewalScalePositiveStrictCutoff n r M *
        (Real.sqrt d * (Real.sqrt k + 1)) := by
          apply mul_le_mul_of_nonneg_left hradius
          rw [hcutoff]
          positivity
    _ = x * (Real.sqrt k + 1) := by
      rw [hcutoff]
      field_simp
    _ = _ := rfl

/-- A Cauchy remainder bounded by `tolerance` contributes additively to the
cutoff-band exposure; only the cutoff term needs spectral-dimension
cancellation. -/
theorem cauchy_add_renewalCutoff_mul_lowerCutoffFiniteRankRadius_le
    (n r M : ℕ) (hn : n ≠ 0) {delta : ℝ}
    (hdelta : 0 < delta) (hdeltaOne : delta ≤ 1)
    (C tolerance : ℝ) (hC : C ≤ tolerance) :
    (C + renewalScalePositiveStrictCutoff n r M) *
      initializationLowerCutoffFiniteRankGaussianRadius r M delta ≤
      tolerance * initializationLowerCutoffFiniteRankGaussianRadius r M delta +
        (n : ℝ) ^ (-(1 : ℝ) / 8) *
          (Real.sqrt ((4 / 3 : ℝ) * (Real.log delta⁻¹ + 1 / 2)) + 1) := by
  have hlower : 0 ≤ initializationLowerCutoffFiniteRankGaussianRadius r M delta := by
    unfold initializationLowerCutoffFiniteRankGaussianRadius
    positivity
  calc
    (C + renewalScalePositiveStrictCutoff n r M) *
        initializationLowerCutoffFiniteRankGaussianRadius r M delta =
      C * initializationLowerCutoffFiniteRankGaussianRadius r M delta +
        renewalScalePositiveStrictCutoff n r M *
          initializationLowerCutoffFiniteRankGaussianRadius r M delta := by ring
    _ ≤ tolerance * initializationLowerCutoffFiniteRankGaussianRadius r M delta +
        (n : ℝ) ^ (-(1 : ℝ) / 8) *
          (Real.sqrt ((4 / 3 : ℝ) * (Real.log delta⁻¹ + 1 / 2)) + 1) :=
      add_le_add (mul_le_mul_of_nonneg_right hC hlower)
        (renewalScalePositiveStrictCutoff_mul_lowerCutoffFiniteRankRadius_le
          n r M hn hdelta hdeltaOne)

/-- Once the finite-rank radius obeys the fortieth-power cap, the canonical
twentieth-power Cauchy tolerance and renewal cutoff have a tenth-power
exposure scale. -/
theorem cauchy_add_renewalCutoff_mul_lowerCutoffFiniteRankRadius_le_two_tenthPower
    (n r M : ℕ) (hn : n ≠ 0) {delta C : ℝ}
    (hdelta : 0 < delta) (hdeltaOne : delta ≤ 1)
    (hC : C ≤ 1 / (n : ℝ) ^ 20)
    (hlower : initializationLowerCutoffFiniteRankGaussianRadius r M delta ≤
      (n : ℝ) ^ ((1 : ℝ) / 40)) :
    (C + renewalScalePositiveStrictCutoff n r M) *
      initializationLowerCutoffFiniteRankGaussianRadius r M delta ≤
        2 * (n : ℝ) ^ (-(1 : ℝ) / 10) := by
  let d : ℝ := (((r + 1) * (M + 1) : ℕ) : ℝ)
  let k : ℝ := (4 / 3 : ℝ) * (Real.log delta⁻¹ + 1 / 2)
  let t : ℝ := 1 / (n : ℝ) ^ 20
  let x : ℝ := (n : ℝ) ^ (-(1 : ℝ) / 8)
  let a : ℝ := (n : ℝ) ^ ((1 : ℝ) / 40)
  have hnreal : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hone : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have ht : t ≤ x := by
    dsimp only [t, x]
    rw [← Real.rpow_natCast, one_div, ← Real.rpow_neg hnreal.le]
    apply Real.rpow_le_rpow_of_exponent_le hone
    norm_num
  have hx : 0 ≤ x := (Real.rpow_pos_of_pos hnreal _).le
  have ha : 0 ≤ a := (Real.rpow_pos_of_pos hnreal _).le
  have hd : 1 ≤ d := by
    dsimp only [d]
    have hpos : 0 < (r + 1) * (M + 1) :=
      Nat.mul_pos (Nat.succ_pos r) (Nat.succ_pos M)
    exact_mod_cast (by omega : 1 ≤ (r + 1) * (M + 1))
  have hk : 0 ≤ k := by
    dsimp only [k]
    have hinv : (1 : ℝ) ≤ delta⁻¹ := (one_le_inv₀ hdelta).2 hdeltaOne
    have hlog : 0 ≤ Real.log delta⁻¹ := Real.log_nonneg hinv
    positivity
  have hquantile : Real.sqrt k + 1 ≤
      initializationLowerCutoffFiniteRankGaussianRadius r M delta := by
    have hmul : k ≤ d * k := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hd) hk]
    have hsqrt := Real.sqrt_le_sqrt hmul
    unfold initializationLowerCutoffFiniteRankGaussianRadius
    change Real.sqrt k + 1 ≤
      Real.sqrt ((4 * d / 3) * (Real.log delta⁻¹ + 1 / 2)) + 1
    have hfactor : (4 * d / 3) * (Real.log delta⁻¹ + 1 / 2) = d * k := by
      dsimp only [k]
      ring
    rw [hfactor]
    linarith
  have hscale := cauchy_add_renewalCutoff_mul_lowerCutoffFiniteRankRadius_le
    n r M hn hdelta hdeltaOne C t hC
  have hbound :
      (C + renewalScalePositiveStrictCutoff n r M) *
        initializationLowerCutoffFiniteRankGaussianRadius r M delta ≤ 2 * x * a := by
    calc
      _ ≤ t * initializationLowerCutoffFiniteRankGaussianRadius r M delta +
          x * (Real.sqrt k + 1) := by simpa only [t, x, k] using hscale
      _ ≤ x * initializationLowerCutoffFiniteRankGaussianRadius r M delta +
          x * initializationLowerCutoffFiniteRankGaussianRadius r M delta := by
        have hlowerNonneg :
            0 ≤ initializationLowerCutoffFiniteRankGaussianRadius r M delta := by
          unfold initializationLowerCutoffFiniteRankGaussianRadius
          positivity
        exact add_le_add (mul_le_mul_of_nonneg_right ht hlowerNonneg)
          (mul_le_mul_of_nonneg_left hquantile hx)
      _ ≤ 2 * x * a := by
        have h := mul_le_mul_of_nonneg_left hlower hx
        nlinarith
  convert hbound using 1
  calc
    2 * (n : ℝ) ^ (-(1 : ℝ) / 10) =
        2 * (n : ℝ) ^ (-(1 : ℝ) / 8 + 1 / 40) := by congr 1; norm_num
    _ = 2 * x * a := by
      rw [Real.rpow_add hnreal]
      dsimp only [x, a]
      ring

#print axioms renewalScalePositiveStrictCutoff_mul_lowerCutoffFiniteRankRadius_le
#print axioms cauchy_add_renewalCutoff_mul_lowerCutoffFiniteRankRadius_le
#print axioms cauchy_add_renewalCutoff_mul_lowerCutoffFiniteRankRadius_le_two_tenthPower

end

end MMNNTrain
