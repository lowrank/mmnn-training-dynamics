import MMNNTrain.Initialization.EntryKick.Output.InitializationFirstKickResidualL2Movement
import MMNNTrain.Model.Operators.OuterCovarianceLowerPerturbation
import MMNNTrain.Model.Operators.OuterCovariancePL
import MMNNTrain.Scaffold.LinearAlgebra.OperatorQuadraticNearbyVector

/-!
Local transport of initialized output-covariance energy through the literal
first population-gradient kick.  The input lower bound is intentionally only
at the raw residual: finite-rank covariance cannot be coercive on all of the
ambient source `L²` space.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- A covariance lower bound at the raw residual transfers to the literal
post-kick residual on full entry.  The losses are exactly the output-feature
covariance perturbation and the already proved normalized-`L²` residual
movement.  No global covariance lower form is assumed or concluded. -/
theorem fullEntryEvent_normalizedOutputFeatureCovariance_quadratic_lower_at_populationGradientStep
    {n r : ℕ} (B A W H : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) (eta : ℝ) (hn : n ≠ 0) (κ : ℝ)
    (hraw : κ * ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
      target.continuous_eval‖ ^ 2 ≤
      inner ℝ
        (normalizedOutputFeatureCovariance (decodeInitialization z).1
          (decodeInitialization z).2
          (residualL2 (decodeInitialization z).1 (decodeInitialization z).2
            target.continuous_eval))
        (residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval)) :
    (κ - 2 * ((r : ℝ) * W *
        (2 * (n : ℝ) * |eta| * ((n : ℝ) * A * W) *
          (B + (n : ℝ) * A + target.coefficientSum)))) *
        ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval‖ ^ 2 -
      2 * ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
        target.continuous_eval‖ *
        ((n : ℝ) * A * ((r : ℝ) * W *
          (2 * (n : ℝ) * |eta| * ((n : ℝ) * A * W) *
            (B + (n : ℝ) * A + target.coefficientSum))) +
          ((n : ℝ) + 1) * |eta| *
            (B + (n : ℝ) * A + target.coefficientSum)) ≤
      inner ℝ
        (normalizedOutputFeatureCovariance (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
            eta)
          (residualL2 (decodeInitialization z).1
            (simultaneousStep (decodeInitialization z).2
              (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
              eta)
            target.continuous_eval))
        (residualL2 (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
            eta)
          target.continuous_eval) := by
  let R : ℝ := B + (n : ℝ) * A + target.coefficientSum
  let E : ℝ := (r : ℝ) * W *
    (2 * (n : ℝ) * |eta| * ((n : ℝ) * A * W) * R)
  let D : ℝ := (n : ℝ) * A * E + ((n : ℝ) + 1) * |eta| * R
  let updated := simultaneousStep (decodeInitialization z).2
    (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
    eta
  have hR : 0 ≤ R := by
    dsimp only [R]
    exact add_nonneg (add_nonneg hB (mul_nonneg (by positivity) hA))
      target.coefficientSum_nonneg
  have hE : 0 ≤ E := by
    dsimp only [E]
    exact mul_nonneg (mul_nonneg (by positivity) hW)
      (mul_nonneg
        (mul_nonneg
          (mul_nonneg
            (mul_nonneg (by norm_num) (by positivity))
            (abs_nonneg _))
          (mul_nonneg (mul_nonneg (by positivity) hA) hW))
        hR)
  have hfeature (k : Fin n) :
      ‖outerFeatureL2 (decodeInitialization z).1 (decodeInitialization z).2 k -
        outerFeatureL2 (decodeInitialization z).1 updated k‖ ≤ E := by
    dsimp only [updated, E]
    simpa only [R] using
      fullEntryEvent_norm_sub_outerFeatureL2_populationGradientStep_le
        B A W H hB hA hW z hz target hn eta k
  have hperturb :
      ‖normalizedOutputFeatureCovariance (decodeInitialization z).1 (decodeInitialization z).2 -
        normalizedOutputFeatureCovariance (decodeInitialization z).1 updated‖ ≤ 2 * E :=
    opNorm_normalizedOutputFeatureCovariance_sub_le hn (decodeInitialization z).1
      (decodeInitialization z).2 updated E hE hfeature
  have hbase :
      (κ - 2 * E) * ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
        target.continuous_eval‖ ^ 2 ≤
      inner ℝ
        (normalizedOutputFeatureCovariance (decodeInitialization z).1 updated
          (residualL2 (decodeInitialization z).1 (decodeInitialization z).2
            target.continuous_eval))
        (residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval) :=
    quadratic_lower_at_vector_sub_opNorm
      (normalizedOutputFeatureCovariance (decodeInitialization z).1 (decodeInitialization z).2)
      (normalizedOutputFeatureCovariance (decodeInitialization z).1 updated)
      κ (2 * E)
      (residualL2 (decodeInitialization z).1 (decodeInitialization z).2 target.continuous_eval)
      hraw hperturb
  have hnear := quadratic_lower_of_nearby_vector
    (normalizedOutputFeatureCovariance (decodeInitialization z).1 updated)
    (normalizedOutputFeatureCovariance_isSelfAdjoint _ _)
    (normalizedOutputFeatureCovariance_quadratic_nonneg _ _)
    (opNorm_normalizedOutputFeatureCovariance_le_one hn (decodeInitialization z).1 updated)
    (κ - 2 * E)
    (residualL2 (decodeInitialization z).1 updated target.continuous_eval)
    (residualL2 (decodeInitialization z).1 (decodeInitialization z).2 target.continuous_eval)
    hbase
  have hmovement :
      ‖residualL2 (decodeInitialization z).1 updated target.continuous_eval -
        residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval‖ ≤ D := by
    dsimp only [updated, D, E]
    simpa only [R] using
      fullEntryEvent_norm_sub_residualL2_populationGradientStep_le
        B A W H hB hA hW z hz target hn eta
  have hcross :
      2 * ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
        target.continuous_eval‖ *
        ‖residualL2 (decodeInitialization z).1 updated target.continuous_eval -
          residualL2 (decodeInitialization z).1 (decodeInitialization z).2
            target.continuous_eval‖ ≤
        2 * ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval‖ * D := by
    exact mul_le_mul_of_nonneg_left hmovement
      (mul_nonneg (by norm_num) (norm_nonneg _))
  change (κ - 2 * E) * ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
      target.continuous_eval‖ ^ 2 -
      2 * ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
        target.continuous_eval‖ * D ≤
      inner ℝ
        (normalizedOutputFeatureCovariance (decodeInitialization z).1 updated
          (residualL2 (decodeInitialization z).1 updated target.continuous_eval))
        (residualL2 (decodeInitialization z).1 updated target.continuous_eval)
  exact (sub_le_sub_left hcross _).trans hnear

/-- The transported local covariance energy gives the corresponding lower
bound for the literal post-kick population-gradient squared norm.  The only
analytic premise is still the displayed lower bound at the raw residual. -/
theorem fullEntryEvent_trainableNormSq_populationGradientStep_lower_of_rawResidualCovariance
    {n r : ℕ} (B A W H : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) (eta : ℝ) (hn : n ≠ 0) (κ : ℝ)
    (hraw : κ * ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
      target.continuous_eval‖ ^ 2 ≤
      inner ℝ
        (normalizedOutputFeatureCovariance (decodeInitialization z).1
          (decodeInitialization z).2
          (residualL2 (decodeInitialization z).1 (decodeInitialization z).2
            target.continuous_eval))
        (residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval)) :
    (n : ℝ) *
      ((κ - 2 * ((r : ℝ) * W *
          (2 * (n : ℝ) * |eta| * ((n : ℝ) * A * W) *
            (B + (n : ℝ) * A + target.coefficientSum)))) *
          ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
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
          target.eval) := by
  have hlocal :=
    fullEntryEvent_normalizedOutputFeatureCovariance_quadratic_lower_at_populationGradientStep
      B A W H hB hA hW z hz target eta hn κ hraw
  have hscaled := mul_le_mul_of_nonneg_left hlocal (Nat.cast_nonneg n)
  exact hscaled.trans
    (width_mul_normalizedOutputFeatureCovariance_quadratic_le_trainableNormSq
      (decodeInitialization z).1
      (simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
        eta)
      target.continuous_eval hn)

end

end MMNNTrain
