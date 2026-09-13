import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic

/-!
Exact phase averages used by the random outer-phase initialization.  The
identities are deterministic interval-integral statements; probability enters
only later when the phase is sampled uniformly on this full period.
-/

namespace MMNNTrain

open MeasureTheory
open Real
open scoped Interval

/-- A cosine of nonzero double frequency has zero integral on a full phase
period, independently of its offset. -/
theorem integral_cos_add_two_mul_neg_pi_pi (c : ℝ) :
    ∫ φ in -Real.pi..Real.pi, Real.cos (c + 2 * φ) = 0 := by
  have hsubstitution :
      2 * (∫ φ in -Real.pi..Real.pi, Real.cos (c + 2 * φ)) =
        ∫ u in c + 2 * (-Real.pi)..c + 2 * Real.pi, Real.cos u := by
    simp
  have hintegral :
      (∫ u in c + 2 * (-Real.pi)..c + 2 * Real.pi, Real.cos u) = 0 := by
    rw [integral_cos]
    have hplus : Real.sin (c + 2 * Real.pi) = Real.sin c :=
      Real.sin_add_two_pi c
    have hminus : Real.sin (c + 2 * (-Real.pi)) = Real.sin c := by
      rw [show c + 2 * (-Real.pi) = c - 2 * Real.pi by ring]
      exact Real.sin_sub_two_pi c
    rw [hplus, hminus]
    ring
  linarith

/-- The unnormalized full-period correlation of two sine features with a
common random phase. -/
theorem integral_sin_add_mul_sin_add_neg_pi_pi (a b : ℝ) :
    ∫ φ in -Real.pi..Real.pi,
      Real.sin (a + φ) * Real.sin (b + φ) =
        Real.pi * Real.cos (a - b) := by
  have htrig (φ : ℝ) :
      2 * (Real.sin (a + φ) * Real.sin (b + φ)) =
        Real.cos (a - b) - Real.cos (a + b + 2 * φ) := by
    calc
      2 * (Real.sin (a + φ) * Real.sin (b + φ)) =
          2 * Real.sin (a + φ) * Real.sin (b + φ) := by ring
      _ =
          Real.cos ((a + φ) - (b + φ)) - Real.cos ((a + φ) + (b + φ)) := by
            exact Real.two_mul_sin_mul_sin (a + φ) (b + φ)
      _ = Real.cos (a - b) - Real.cos (a + b + 2 * φ) := by
            have hsub : (a + φ) - (b + φ) = a - b := by ring
            have hadd : (a + φ) + (b + φ) = a + b + 2 * φ := by ring
            rw [hsub, hadd]
  have hconstant : IntervalIntegrable (fun _ : ℝ => Real.cos (a - b))
      volume (-Real.pi) Real.pi :=
    continuous_const.intervalIntegrable _ _
  have hoscillatory : IntervalIntegrable
      (fun φ : ℝ => Real.cos (a + b + 2 * φ)) volume (-Real.pi) Real.pi :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hdouble :
      2 * (∫ φ in -Real.pi..Real.pi,
        Real.sin (a + φ) * Real.sin (b + φ)) =
        2 * Real.pi * Real.cos (a - b) := by
    calc
      2 * (∫ φ in -Real.pi..Real.pi,
          Real.sin (a + φ) * Real.sin (b + φ)) =
          ∫ φ in -Real.pi..Real.pi,
            2 * (Real.sin (a + φ) * Real.sin (b + φ)) := by
              rw [intervalIntegral.integral_const_mul]
      _ = ∫ φ in -Real.pi..Real.pi,
          Real.cos (a - b) - Real.cos (a + b + 2 * φ) := by
            apply intervalIntegral.integral_congr_ae
            filter_upwards [] with φ hφ
            exact htrig φ
      _ = (∫ _φ in -Real.pi..Real.pi, Real.cos (a - b)) -
          (∫ φ in -Real.pi..Real.pi, Real.cos (a + b + 2 * φ)) :=
            intervalIntegral.integral_sub hconstant hoscillatory
      _ = 2 * Real.pi * Real.cos (a - b) := by
            rw [integral_cos_add_two_mul_neg_pi_pi]
            rw [intervalIntegral.integral_const]
            ring
  linarith

/-- Uniform phase averaging turns a common-phase sine correlation into half
the cosine of the phase difference. -/
theorem normalized_integral_sin_add_mul_sin_add_neg_pi_pi (a b : ℝ) :
    (2 * Real.pi)⁻¹ *
      (∫ φ in -Real.pi..Real.pi,
        Real.sin (a + φ) * Real.sin (b + φ)) =
      Real.cos (a - b) / 2 := by
  rw [integral_sin_add_mul_sin_add_neg_pi_pi]
  field_simp [Real.pi_ne_zero]

end MMNNTrain
