import MMNNTrain.InitializationPostKickStrictReferenceCanonicalRidgeBudget

/-!
# Loss-triggered post-kick residual floor

The first-hitting certificate asks for capture **or** a PL inequality at the
post-kick iterate. On the branch where capture has not occurred, the literal
post-kick loss itself supplies the residual floor. Hence an absolute
half-ridge quadratic budget on the target-loss scale suffices; no separate
small-ball event for the post-kick residual is required.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The canonical half-ridge quadratic estimate gives the entry
capture-or-PL alternative without any independent lower-residual shell.
The budget is charged against the requested target loss `epsilon`, not
against a random residual norm. -/
theorem InitializationPostFirstKickStrictReferenceCondition.capture_or_pl_of_canonicalQuadraticBounds
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu zeta : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (hn : n ≠ 0) {z : InitializationCoordinate n r → ℝ} (hz : z ∈ shell)
    (hsmall : covarianceError ≤ mu / 2)
    (epsilon delta residualUpper : ℝ)
    (hdelta_nonneg : 0 ≤ delta) (hdelta_lt_one : delta < 1) (hzeta : 0 ≤ zeta)
    (hquadratic : mu * inner ℝ
      (initializationPostFirstKickStrictReferenceRidgeCoefficient condition z)
      (initializationPostFirstKickOutputResidual target eta z) ≤ zeta ^ 2 / 2)
    (hresidualUpper : ‖initializationPostFirstKickOutputResidual target eta z‖ ≤ residualUpper)
    (hbudget : 2 * zeta * residualUpper + 2 * zeta ^ 2 ≤
      2 * delta ^ 2 * epsilon) :
    populationLoss (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1
            (decodeInitialization z).2 target.eval) eta) target.eval ≤ epsilon ∨
      (n : ℝ) * (2 * mu * (1 - delta) ^ 2) *
        populationLoss (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1
              (decodeInitialization z).2 target.eval) eta) target.eval ≤
        trainableNormSq
          (populationGradient (decodeInitialization z).1
            (simultaneousStep (decodeInitialization z).2
              (populationGradient (decodeInitialization z).1
                (decodeInitialization z).2 target.eval) eta) target.eval) := by
  let e := initializationPostFirstKickOutputResidual target eta z
  let loss := populationLoss (decodeInitialization z).1
    (simultaneousStep (decodeInitialization z).2
      (populationGradient (decodeInitialization z).1
        (decodeInitialization z).2 target.eval) eta) target.eval
  by_cases hcapture : loss ≤ epsilon
  · exact Or.inl hcapture
  · right
    have huncaptured : epsilon ≤ loss := le_of_lt (lt_of_not_ge hcapture)
    have hnormSq : ‖e‖ ^ 2 = 2 * loss := by
      dsimp only [e, loss, initializationPostFirstKickOutputResidual]
      rw [← real_inner_self_eq_norm_sq]
      exact residualL2_inner_self_eq_two_populationLoss _ _ target.continuous_eval
    have hdeltaSq : 0 ≤ delta ^ 2 := sq_nonneg delta
    have hbudget' : 2 * zeta * residualUpper + 2 * zeta ^ 2 ≤
        delta ^ 2 * ‖e‖ ^ 2 := by
      calc
        _ ≤ 2 * delta ^ 2 * epsilon := hbudget
        _ ≤ 2 * delta ^ 2 * loss := by
          exact mul_le_mul_of_nonneg_left huncaptured
            (mul_nonneg (by norm_num) hdeltaSq)
        _ = delta ^ 2 * ‖e‖ ^ 2 := by rw [hnormSq]; ring
    have hparametrix :=
      condition.hasRidgeReconstructionBudget_of_canonicalQuadraticBounds
        z delta hzeta hquadratic hresidualUpper (norm_nonneg e) (le_refl ‖e‖)
        (by simpa only [e] using hbudget')
    exact condition.populationGradientStep_pl_of_ridgeReconstructionBudget
      hn hz hsmall hdelta_nonneg hdelta_lt_one.le hparametrix

#print axioms InitializationPostFirstKickStrictReferenceCondition.capture_or_pl_of_canonicalQuadraticBounds

end

end MMNNTrain
