import MMNNTrain.Initialization.EntryKick.Covariance.InitializationFirstKickLocalCovarianceEnergy
import MMNNTrain.Dynamics.Descent.RelativeResidualEnergy

/-!
The loss-level first-kick PL transport.  It converts a raw-residual energy
certificate into a post-kick population-loss inequality under the explicit
relative residual-movement condition needed to make the conversion honest.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- On full entry, an energy lower bound expressed at the raw residual yields a
post-kick population-loss PL inequality whenever the explicit first-kick
residual envelope is at most `rho` times the raw residual norm. -/
theorem fullEntryEvent_populationGradientStep_pl_of_relative_residual_energy
    {n r : ℕ} (B A W H : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) (eta : ℝ) (hn : n ≠ 0) (q rho : ℝ)
    (hrho : 0 ≤ rho) (hmargin : 0 ≤ q - 2 * rho)
    (henergy :
      (n : ℝ) *
        (q * ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval‖ ^ 2 -
          2 * ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
            target.continuous_eval‖ *
            ((n : ℝ) * A * ((r : ℝ) * W *
              (2 * (n : ℝ) * |eta| * ((n : ℝ) * A * W) *
                (B + (n : ℝ) * A + target.coefficientSum))) +
              ((n : ℝ) + 1) * |eta| *
                (B + (n : ℝ) * A + target.coefficientSum))) ≤
        trainableNormSq
          (populationGradient (decodeInitialization z).1
            (simultaneousStep (decodeInitialization z).2
              (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
              eta)
            target.eval))
    (hrelative :
      (n : ℝ) * A * ((r : ℝ) * W *
        (2 * (n : ℝ) * |eta| * ((n : ℝ) * A * W) *
          (B + (n : ℝ) * A + target.coefficientSum))) +
        ((n : ℝ) + 1) * |eta| *
          (B + (n : ℝ) * A + target.coefficientSum) ≤
        rho * ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval‖) :
    (n : ℝ) * (q - 2 * rho) *
        (2 * populationLoss (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
            eta)
          target.eval) ≤
      (1 + rho) ^ 2 *
        trainableNormSq
          (populationGradient (decodeInitialization z).1
            (simultaneousStep (decodeInitialization z).2
              (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
              eta)
            target.eval) := by
  let R : ℝ := B + (n : ℝ) * A + target.coefficientSum
  let E : ℝ := (r : ℝ) * W *
    (2 * (n : ℝ) * |eta| * ((n : ℝ) * A * W) * R)
  let D : ℝ := (n : ℝ) * A * E + ((n : ℝ) + 1) * |eta| * R
  let updated := simultaneousStep (decodeInitialization z).2
    (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
    eta
  have hmovement :
      ‖residualL2 (decodeInitialization z).1 updated target.continuous_eval -
          residualL2 (decodeInitialization z).1 (decodeInitialization z).2
            target.continuous_eval‖ ≤ D := by
    dsimp only [updated, D, E]
    simpa only [R] using
      fullEntryEvent_norm_sub_residualL2_populationGradientStep_le
        B A W H hB hA hW z hz target hn eta
  have htransport := relative_residual_energy_lower
    (residualL2 (decodeInitialization z).1 (decodeInitialization z).2 target.continuous_eval)
    (residualL2 (decodeInitialization z).1 updated target.continuous_eval)
    (n : ℝ) q rho D
    (trainableNormSq (populationGradient (decodeInitialization z).1 updated target.eval))
    (Nat.cast_nonneg n) hrho hmargin
    (by simpa only [updated, D, E, R] using henergy)
    hmovement
    (by simpa only [D, E, R] using hrelative)
  rw [← real_inner_self_eq_norm_sq,
    residualL2_inner_self_eq_two_populationLoss
      (decodeInitialization z).1 updated target.continuous_eval] at htransport
  exact htransport

end

end MMNNTrain
