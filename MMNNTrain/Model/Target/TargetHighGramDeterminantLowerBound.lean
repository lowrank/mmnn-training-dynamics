import MMNNTrain.Model.Target.TargetHighGramStandardFacts
import MMNNTrain.Scaffold.LinearAlgebra.TwoByTwoGramLowerBound

/-!
Quantitative target-coordinate coercivity from a two-by-two Gram certificate.

This is only the finite-dimensional reduction: the determinant and trace
certificates remain the analytic population/empirical parametrix obligation.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- A determinant and trace certificate gives an explicit weighted lower bound
for the direct-Taylor high target Gram. -/
theorem directTaylorHighTargetGram_quadratic_lower_of_det_lower_trace_upper
    (target : RealTrigPolynomial) {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (M : ℕ) (τ : ℝ) {d T : ℝ}
    (hd : 0 ≤ d) (hdet : d ≤ (target.directTaylorHighTargetGram e M τ).det)
    (htrace : target.directTaylorHighTargetGram e M τ 0 0 +
        target.directTaylorHighTargetGram e M τ 1 1 ≤ T) (hT : 0 < T)
    (a : Fin 2 → ℝ) :
    (d / (T * max 1 target.centeredTargetL2Energy)) *
        (a 0 ^ 2 + a 1 ^ 2 * target.centeredTargetL2Energy) ≤
      dotProduct a (Matrix.mulVec (target.directTaylorHighTargetGram e M τ) a) := by
  exact Matrix.quadratic_lower_fin_two_weighted_of_posSemidef_det_lower_trace_upper
    (target.directTaylorHighTargetGram e M τ)
    (target.directTaylorHighTargetGram_posSemidef e M τ) hd hdet htrace hT a

/-- The same determinant/trace certificate gives high-covariance coercivity
on the literal target subspace. -/
theorem directTaylorHighCovariance_quadratic_lower_on_target_of_det_lower_trace_upper
    (target : RealTrigPolynomial) {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (M : ℕ) (τ : ℝ) {d T : ℝ}
    (hd : 0 ≤ d) (hdet : d ≤ (target.directTaylorHighTargetGram e M τ).det)
    (htrace : target.directTaylorHighTargetGram e M τ 0 0 +
        target.directTaylorHighTargetGram e M τ 1 1 ≤ T) (hT : 0 < T)
    (f : Lp ℝ 2 normalizedIntervalMeasure) (hf : f ∈ target.targetL2Subspace) :
    (d / (T * max 1 target.centeredTargetL2Energy)) * ‖f‖ ^ 2 ≤
      inner ℝ
        (sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighCovariance e M τ f) f := by
  exact target.directTaylorHighCovariance_quadratic_lower_on_target_of_matrix e M τ
    (d / (T * max 1 target.centeredTargetL2Energy))
    (fun a => target.directTaylorHighTargetGram_quadratic_lower_of_det_lower_trace_upper
      e M τ hd hdet htrace hT a) f hf

end RealTrigPolynomial

end

end MMNNTrain
