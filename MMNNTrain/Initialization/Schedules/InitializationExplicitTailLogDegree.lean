import MMNNTrain.Initialization.Schedules.InitializationExplicitTailDegreeExistence
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
An explicit logarithmic degree selection for the scalar radius-two Cauchy
tail.  This is deliberately parameter-only: it does not select a mesh, bound
the amplitude in width, or make a probability assertion.
-/

namespace MMNNTrain

noncomputable section

/-- A concrete degree for a scalar tail of the form
`2^{-(M+1)} C (M+1)^11`.  The fixed additive ten is solely the minimum
degree required by the existing `H^10` Cauchy estimate. -/
noncomputable def invTwoPowElevenLogDegree (C ε : ℝ) : ℕ :=
  10 + ⌈4 * Real.log (((4 : ℝ) ^ 11 * ((11 : ℕ).factorial : ℝ) * C) / ε)⌉₊

theorem ten_le_invTwoPowElevenLogDegree (C ε : ℝ) :
    10 ≤ invTwoPowElevenLogDegree C ε := by
  unfold invTwoPowElevenLogDegree
  omega

private theorem invTwo_pow_mul_pow_eleven_le_exp_neg_quarter (m : ℕ) :
    ((2 : ℝ)⁻¹) ^ m * (m : ℝ) ^ 11 ≤
      ((4 : ℝ) ^ 11 * ((11 : ℕ).factorial : ℝ)) * Real.exp (-(m : ℝ) / 4) := by
  have hpolyTerm := Real.pow_div_factorial_le_exp (x := (m : ℝ) / 4)
    (by positivity) 11
  have hpoly : ((m : ℝ) / 4) ^ 11 ≤
      ((11 : ℕ).factorial : ℝ) * Real.exp ((m : ℝ) / 4) := by
    calc
      ((m : ℝ) / 4) ^ 11 =
          (((m : ℝ) / 4) ^ 11 / ((11 : ℕ).factorial : ℝ)) *
            ((11 : ℕ).factorial : ℝ) := by
        field_simp
      _ ≤ Real.exp ((m : ℝ) / 4) * ((11 : ℕ).factorial : ℝ) :=
        mul_le_mul_of_nonneg_right hpolyTerm (by positivity)
      _ = ((11 : ℕ).factorial : ℝ) * Real.exp ((m : ℝ) / 4) := by ring
  have hpoly' : (m : ℝ) ^ 11 ≤
      ((4 : ℝ) ^ 11 * ((11 : ℕ).factorial : ℝ)) * Real.exp ((m : ℝ) / 4) := by
    calc
      (m : ℝ) ^ 11 = (4 : ℝ) ^ 11 * ((m : ℝ) / 4) ^ 11 := by ring
      _ ≤ (4 : ℝ) ^ 11 * (((11 : ℕ).factorial : ℝ) * Real.exp ((m : ℝ) / 4)) :=
        mul_le_mul_of_nonneg_left hpoly (by positivity)
      _ = ((4 : ℝ) ^ 11 * ((11 : ℕ).factorial : ℝ)) * Real.exp ((m : ℝ) / 4) := by
        ring
  have hgeom : ((2 : ℝ)⁻¹) ^ m ≤ Real.exp (-(m : ℝ) / 2) := by
    have hinv : (2 : ℝ)⁻¹ = Real.exp (-Real.log 2) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]
    calc
      ((2 : ℝ)⁻¹) ^ m = Real.exp (-Real.log 2) ^ m := by rw [hinv]
      _ = Real.exp ((m : ℝ) * (-Real.log 2)) :=
        (Real.exp_nat_mul (-Real.log 2) m).symm
      _ ≤ Real.exp (-(m : ℝ) / 2) := by
        apply Real.exp_le_exp.mpr
        nlinarith [Real.log_two_gt_d9]
  calc
    ((2 : ℝ)⁻¹) ^ m * (m : ℝ) ^ 11 ≤
        ((2 : ℝ)⁻¹) ^ m *
          (((4 : ℝ) ^ 11 * ((11 : ℕ).factorial : ℝ)) * Real.exp ((m : ℝ) / 4)) :=
      mul_le_mul_of_nonneg_left hpoly' (by positivity)
    _ ≤ Real.exp (-(m : ℝ) / 2) *
          (((4 : ℝ) ^ 11 * ((11 : ℕ).factorial : ℝ)) * Real.exp ((m : ℝ) / 4)) :=
      mul_le_mul_of_nonneg_right hgeom (by positivity)
    _ = ((4 : ℝ) ^ 11 * ((11 : ℕ).factorial : ℝ)) * Real.exp (-(m : ℝ) / 4) := by
      rw [show Real.exp (-(m : ℝ) / 2) *
          (((4 : ℝ) ^ 11 * ((11 : ℕ).factorial : ℝ)) * Real.exp ((m : ℝ) / 4)) =
          ((4 : ℝ) ^ 11 * ((11 : ℕ).factorial : ℝ)) *
            (Real.exp (-(m : ℝ) / 2) * Real.exp ((m : ℝ) / 4)) by ring,
        ← Real.exp_add]
      ring

/-- The scalar Cauchy tail is at most its target tolerance at the explicit
logarithmic degree.  The only assumptions are positivity of the scalar
amplitude and tolerance. -/
theorem invTwo_pow_succ_mul_pow_eleven_mul_le_of_logDegree
    (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε) :
    ((2 : ℝ)⁻¹) ^ (invTwoPowElevenLogDegree C ε + 1) *
      (C * (invTwoPowElevenLogDegree C ε + 1 : ℝ) ^ 11) ≤ ε := by
  let K : ℝ := (4 : ℝ) ^ 11 * ((11 : ℕ).factorial : ℝ)
  let M := invTwoPowElevenLogDegree C ε
  let m := M + 1
  have hK : 0 < K := by
    dsimp only [K]
    positivity
  have hratio : 0 < K * C / ε := by positivity
  have hlog : 4 * Real.log (K * C / ε) ≤ (m : ℝ) := by
    calc
      4 * Real.log (K * C / ε) ≤
          (⌈4 * Real.log (K * C / ε)⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ (10 + ⌈4 * Real.log (K * C / ε)⌉₊ : ℕ) := by norm_num
      _ = M := by
        dsimp only [M, invTwoPowElevenLogDegree, K]
      _ ≤ (M + 1 : ℕ) := by exact_mod_cast Nat.le_succ M
      _ = m := rfl
  have hterminal : K * C * Real.exp (-(m : ℝ) / 4) ≤ ε := by
    have hexp : Real.exp (-(m : ℝ) / 4) ≤ Real.exp (-Real.log (K * C / ε)) := by
      apply Real.exp_le_exp.mpr
      linarith
    calc
      K * C * Real.exp (-(m : ℝ) / 4) ≤
          K * C * Real.exp (-Real.log (K * C / ε)) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = ε := by
        rw [Real.exp_neg, Real.exp_log hratio]
        field_simp [hK.ne', hC.ne', hε.ne']
  have htail : ((2 : ℝ)⁻¹) ^ m * (m : ℝ) ^ 11 ≤
      K * Real.exp (-(m : ℝ) / 4) := by
    simpa only [K] using invTwo_pow_mul_pow_eleven_le_exp_neg_quarter m
  have hfinal : ((2 : ℝ)⁻¹) ^ m * (C * (m : ℝ) ^ 11) ≤ ε := by
    calc
      ((2 : ℝ)⁻¹) ^ m * (C * (m : ℝ) ^ 11) =
          C * (((2 : ℝ)⁻¹) ^ m * (m : ℝ) ^ 11) := by ring
      _ ≤ C * (K * Real.exp (-(m : ℝ) / 4)) :=
        mul_le_mul_of_nonneg_left htail hC.le
      _ = K * C * Real.exp (-(m : ℝ) / 4) := by ring
      _ ≤ ε := hterminal
  simpa only [M, m, Nat.cast_add, Nat.cast_one] using hfinal

end

end MMNNTrain
