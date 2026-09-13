import Mathlib.Analysis.Normed.Group.Basic

/-!
Deterministic transport of a quadratic energy lower bound across a relative
residual displacement.  The statement is deliberately denominator-free, which
makes it usable before choosing a positive numerical PL margin.
-/

namespace MMNNTrain

/-- If the residual moves by at most `rho` times its old norm, then a lower
energy bound with cross-term loss `2 * ‖old‖ * D` transfers to the new residual
with exactly an additional `2 * rho` loss in the quadratic margin. -/
theorem relative_residual_energy_lower
    {E : Type*} [NormedAddCommGroup E] (old new : E)
    (m q rho D G : ℝ) (hm : 0 ≤ m) (hrho : 0 ≤ rho)
    (hmargin : 0 ≤ q - 2 * rho)
    (henergy : m * (q * ‖old‖ ^ 2 - 2 * ‖old‖ * D) ≤ G)
    (hmovement : ‖new - old‖ ≤ D) (hrelative : D ≤ rho * ‖old‖) :
    m * (q - 2 * rho) * ‖new‖ ^ 2 ≤ (1 + rho) ^ 2 * G := by
  have hold_nonneg : 0 ≤ ‖old‖ := norm_nonneg _
  have hone_add_rho_nonneg : 0 ≤ 1 + rho := by linarith
  have hnew_le : ‖new‖ ≤ (1 + rho) * ‖old‖ := by
    calc
      ‖new‖ = ‖(new - old) + old‖ := by
        congr 1
        abel
      _ ≤ ‖new - old‖ + ‖old‖ := norm_add_le _ _
      _ = ‖old‖ + ‖new - old‖ := by ring
      _ ≤ ‖old‖ + D := add_le_add_right hmovement _
      _ = D + ‖old‖ := by ring
      _ ≤ (1 + rho) * ‖old‖ := by nlinarith
  have hnew_sq : ‖new‖ ^ 2 ≤ ((1 + rho) * ‖old‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hone_add_rho_nonneg hold_nonneg)).mpr hnew_le
  have hcross : 2 * ‖old‖ * D ≤ 2 * rho * ‖old‖ ^ 2 := by
    calc
      2 * ‖old‖ * D ≤ 2 * ‖old‖ * (rho * ‖old‖) := by gcongr
      _ = 2 * rho * ‖old‖ ^ 2 := by ring
  have hold_energy : m * (q - 2 * rho) * ‖old‖ ^ 2 ≤ G := by
    calc
      m * (q - 2 * rho) * ‖old‖ ^ 2 = m * ((q - 2 * rho) * ‖old‖ ^ 2) := by ring
      _ ≤ m * (q * ‖old‖ ^ 2 - 2 * ‖old‖ * D) := by
        apply mul_le_mul_of_nonneg_left ?_ hm
        calc
          (q - 2 * rho) * ‖old‖ ^ 2 = q * ‖old‖ ^ 2 - 2 * rho * ‖old‖ ^ 2 := by
            ring
          _ ≤ q * ‖old‖ ^ 2 - 2 * ‖old‖ * D := by linarith
      _ ≤ G := henergy
  have hscaled := mul_le_mul_of_nonneg_left hold_energy (sq_nonneg (1 + rho))
  calc
    m * (q - 2 * rho) * ‖new‖ ^ 2 =
        (m * (q - 2 * rho)) * ‖new‖ ^ 2 := by ring
    _ ≤ (m * (q - 2 * rho)) * ((1 + rho) * ‖old‖) ^ 2 :=
      mul_le_mul_of_nonneg_left hnew_sq (mul_nonneg hm hmargin)
    _ = (1 + rho) ^ 2 * (m * (q - 2 * rho) * ‖old‖ ^ 2) := by ring
    _ ≤ (1 + rho) ^ 2 * G := hscaled

end MMNNTrain
