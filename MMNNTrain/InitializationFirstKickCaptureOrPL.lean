import MMNNTrain.InitializationFirstKickRelativePL

/-!
The first-kick capture-or-PL alternative.  It eliminates the separate relative
residual hypothesis in favor of an explicit scalar comparison between the
deterministic first-kick residual envelope and the target loss scale.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- On full entry, if the explicit absolute first-kick residual envelope is
small on the target-loss scale, then the post-kick iterate has either already
reached that target or satisfies the transported PL inequality. -/
theorem fullEntryEvent_populationGradientStep_capture_or_pl_of_energy
    {n r : ℕ} (B A W H : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) (eta : ℝ) (hn : n ≠ 0)
    (q rho epsilon : ℝ) (hepsilon : 0 ≤ epsilon) (hrho : 0 < rho)
    (hmargin : 0 ≤ q - 2 * rho)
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
    (hsmall :
      (1 + rho) *
          ((n : ℝ) * A * ((r : ℝ) * W *
            (2 * (n : ℝ) * |eta| * ((n : ℝ) * A * W) *
              (B + (n : ℝ) * A + target.coefficientSum))) +
            ((n : ℝ) + 1) * |eta| *
              (B + (n : ℝ) * A + target.coefficientSum)) ≤
        rho * Real.sqrt (2 * epsilon)) :
    populationLoss (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
          eta)
        target.eval ≤ epsilon ∨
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
  have htransport := relative_residual_energy_or_norm_sq_le
    (residualL2 (decodeInitialization z).1 (decodeInitialization z).2 target.continuous_eval)
    (residualL2 (decodeInitialization z).1 updated target.continuous_eval)
    (n : ℝ) q rho D
    (trainableNormSq (populationGradient (decodeInitialization z).1 updated target.eval)) epsilon
    (Nat.cast_nonneg n) hepsilon hrho hmargin
    (by simpa only [updated, D, E, R] using henergy)
    hmovement
    (by simpa only [D, E, R] using hsmall)
  rcases htransport with hcaptured | hpl
  · left
    rw [← real_inner_self_eq_norm_sq,
      residualL2_inner_self_eq_two_populationLoss
        (decodeInitialization z).1 updated target.continuous_eval] at hcaptured
    linarith
  · right
    rw [← real_inner_self_eq_norm_sq,
      residualL2_inner_self_eq_two_populationLoss
        (decodeInitialization z).1 updated target.continuous_eval] at hpl
    exact hpl

end

end MMNNTrain
