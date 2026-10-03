import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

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

/-- Either the new residual is already below the target squared norm, or a
small absolute displacement supplies the relative movement premise needed for
the transported energy lower bound. -/
theorem relative_residual_energy_or_norm_sq_le
    {E : Type*} [NormedAddCommGroup E] (old new : E)
    (m q rho D G epsilon : ℝ) (hm : 0 ≤ m) (hepsilon : 0 ≤ epsilon)
    (hrho : 0 < rho) (hmargin : 0 ≤ q - 2 * rho)
    (henergy : m * (q * ‖old‖ ^ 2 - 2 * ‖old‖ * D) ≤ G)
    (hmovement : ‖new - old‖ ≤ D)
    (hsmall : (1 + rho) * D ≤ rho * Real.sqrt (2 * epsilon)) :
    ‖new‖ ^ 2 ≤ 2 * epsilon ∨
      m * (q - 2 * rho) * ‖new‖ ^ 2 ≤ (1 + rho) ^ 2 * G := by
  by_cases hcaptured : ‖new‖ ^ 2 ≤ 2 * epsilon
  · exact Or.inl hcaptured
  right
  have hnew_gt : Real.sqrt (2 * epsilon) < ‖new‖ := by
    apply lt_of_not_ge
    intro hle
    have hsq : ‖new‖ ^ 2 ≤ Real.sqrt (2 * epsilon) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr hle
    rw [Real.sq_sqrt (by linarith)] at hsq
    exact hcaptured hsq
  have hnew_le : ‖new‖ ≤ D + ‖old‖ := by
    calc
      ‖new‖ = ‖(new - old) + old‖ := by
        congr 1
        abel
      _ ≤ ‖new - old‖ + ‖old‖ := norm_add_le _ _
      _ ≤ D + ‖old‖ := by linarith
  have hold_lower : ‖new‖ - D ≤ ‖old‖ := by linarith
  have hsmall_lt : (1 + rho) * D < rho * ‖new‖ :=
    hsmall.trans_lt (mul_lt_mul_of_pos_left hnew_gt hrho)
  have hrelative : D ≤ rho * ‖old‖ := by
    have hlocal : D < rho * (‖new‖ - D) := by nlinarith
    exact hlocal.le.trans (mul_le_mul_of_nonneg_left hold_lower hrho.le)
  exact relative_residual_energy_lower old new m q rho D G hm hrho.le hmargin
    henergy hmovement hrelative

/-- Normalize a denominator-free scaled PL inequality into the standard form
used by the trajectory theorem, provided the displayed scalar identity fixes
the intended PL coefficient. -/
theorem pl_of_scaled_energy_lower
    (loss gradientSq m q rho nmu : ℝ) (hrho : 0 < rho)
    (hscale : nmu * (1 + rho) ^ 2 = 2 * m * (q - 2 * rho))
    (hpl : m * (q - 2 * rho) * (2 * loss) ≤ (1 + rho) ^ 2 * gradientSq) :
    nmu * loss ≤ gradientSq := by
  have hden : 0 < (1 + rho) ^ 2 := sq_pos_of_pos (by linarith)
  apply le_of_mul_le_mul_left ?_ hden
  calc
    (1 + rho) ^ 2 * (nmu * loss) = (nmu * (1 + rho) ^ 2) * loss := by ring
    _ = (2 * m * (q - 2 * rho)) * loss := by rw [hscale]
    _ = m * (q - 2 * rho) * (2 * loss) := by ring
    _ ≤ (1 + rho) ^ 2 * gradientSq := hpl

/-- The standard PL normalization preserves a capture-or-PL alternative. -/
theorem capture_or_pl_of_scaled_energy_lower
    (loss gradientSq m q rho nmu epsilon : ℝ) (hrho : 0 < rho)
    (hscale : nmu * (1 + rho) ^ 2 = 2 * m * (q - 2 * rho))
    (hentry : loss ≤ epsilon ∨
      m * (q - 2 * rho) * (2 * loss) ≤ (1 + rho) ^ 2 * gradientSq) :
    loss ≤ epsilon ∨ nmu * loss ≤ gradientSq := by
  rcases hentry with hcaptured | hpl
  · exact Or.inl hcaptured
  · exact Or.inr (pl_of_scaled_energy_lower loss gradientSq m q rho nmu hrho hscale hpl)

end MMNNTrain
