import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
The two-stage learning-rate schedule from `eq: learning rate introduction`.
The schedule is kept separate from the trajectory proof so its post-entry
step-size sandwich can be reused without redoing any nonlinear algebra.
-/

namespace MMNNTrain

/-- The schedule with a first ``kick'' of size `etaKick`, followed by rates
asymptotic to `etaInfinity`. -/
noncomputable def learningRate (etaKick etaInfinity : ℝ) (m : ℕ) : ℝ :=
  etaInfinity + (etaKick - etaInfinity) * (etaInfinity / etaKick) ^ m

/-- The initial rate is exactly the designated kick. -/
theorem learningRate_zero (etaKick etaInfinity : ℝ) :
    learningRate etaKick etaInfinity 0 = etaKick := by
  simp only [learningRate, pow_zero, mul_one]
  ring

/-- Every scheduled rate is strictly above the limiting rate when the kick
is larger than the limit. -/
theorem etaInfinity_lt_learningRate
    {etaKick etaInfinity : ℝ} {m : ℕ}
    (hInfinity : 0 < etaInfinity) (hKick : etaInfinity < etaKick) :
    etaInfinity < learningRate etaKick etaInfinity m := by
  have hratio : 0 < etaInfinity / etaKick :=
    div_pos hInfinity (hInfinity.trans hKick)
  simp only [learningRate]
  have hterm : 0 < (etaKick - etaInfinity) * (etaInfinity / etaKick) ^ m :=
    mul_pos (sub_pos.mpr hKick) (pow_pos hratio _)
  linarith

/-- After the kick, the rate is strictly below twice the limiting rate.
This proves the sandwich asserted below `eq: learning rate introduction`. -/
theorem learningRate_lt_twiceInfinity
    {etaKick etaInfinity : ℝ} {m : ℕ}
    (hm : 1 ≤ m) (hInfinity : 0 < etaInfinity) (hKick : etaInfinity < etaKick) :
    learningRate etaKick etaInfinity m < 2 * etaInfinity := by
  have hKick_pos : 0 < etaKick := hInfinity.trans hKick
  have hratio_nonneg : 0 ≤ etaInfinity / etaKick :=
    div_nonneg hInfinity.le hKick_pos.le
  have hratio_le_one : etaInfinity / etaKick ≤ 1 :=
    (div_le_one₀ hKick_pos).2 hKick.le
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hpow : (etaInfinity / etaKick) ^ (k + 1) ≤ etaInfinity / etaKick := by
    rw [pow_succ]
    calc
      (etaInfinity / etaKick) ^ k * (etaInfinity / etaKick) ≤
          1 * (etaInfinity / etaKick) :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ hratio_nonneg hratio_le_one)
          hratio_nonneg
      _ = etaInfinity / etaKick := one_mul _
  have hscale : (etaKick - etaInfinity) *
      (etaInfinity / etaKick) ^ (k + 1) ≤
      (etaKick - etaInfinity) * (etaInfinity / etaKick) :=
    mul_le_mul_of_nonneg_left hpow (sub_nonneg.mpr hKick.le)
  have hproduct_lt :
      (etaKick - etaInfinity) * (etaInfinity / etaKick) < etaInfinity := by
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hKick_pos).2
    nlinarith [mul_pos hInfinity hInfinity]
  simp only [learningRate]
  rw [Nat.add_comm]
  linarith

/-- The complete post-entry learning-rate sandwich. -/
theorem learningRate_postEntry_bounds
    {etaKick etaInfinity : ℝ} {m : ℕ}
    (hm : 1 ≤ m) (hInfinity : 0 < etaInfinity) (hKick : etaInfinity < etaKick) :
    etaInfinity < learningRate etaKick etaInfinity m ∧
      learningRate etaKick etaInfinity m < 2 * etaInfinity :=
  ⟨etaInfinity_lt_learningRate hInfinity hKick,
    learningRate_lt_twiceInfinity hm hInfinity hKick⟩

/-- One scalar twice-limit stability bound controls every post-entry rate. -/
theorem learningRate_mul_le_one_of_twiceInfinity_mul_le_one
    {etaKick etaInfinity curvature : ℝ} {m : ℕ}
    (hm : 1 ≤ m) (hInfinity : 0 < etaInfinity) (hKick : etaInfinity < etaKick)
    (hcurvature : 0 ≤ curvature) (hstable : 2 * etaInfinity * curvature ≤ 1) :
    learningRate etaKick etaInfinity m * curvature ≤ 1 := by
  calc
    learningRate etaKick etaInfinity m * curvature ≤ (2 * etaInfinity) * curvature :=
      mul_le_mul_of_nonneg_right
        (learningRate_lt_twiceInfinity hm hInfinity hKick).le hcurvature
    _ = 2 * etaInfinity * curvature := by ring
    _ ≤ 1 := hstable

end MMNNTrain
