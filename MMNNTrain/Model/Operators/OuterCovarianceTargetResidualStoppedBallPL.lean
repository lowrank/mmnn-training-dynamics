import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryEvent
import MMNNTrain.Scaffold.LinearAlgebra.OperatorQuadraticNearbyVector
import MMNNTrain.Model.Operators.OuterCovarianceResidualLocalPerturbation
import MMNNTrain.Model.Operators.OuterFeatureL2StoppedBall
import MMNNTrain.Model.Target.TargetL2Finite

/-!
Target-local covariance transport on a trainable ball.

The output covariance is finite rank, so its lower form is required only on
the target subspace.  A relative residual estimate and deterministic
outer-feature continuity then give the actual population-gradient PL bound.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- A target-subspace covariance lower form at a center, a relative residual
bound, and feature closeness to that center give a PL inequality at the
nearby parameter.  The two losses are, respectively, the target-residual
loss and the covariance perturbation loss. -/
theorem populationGradient_pl_of_targetCovariance_lower_relativeResidual_and_outerFeatureL2_close
    (target : RealTrigPolynomial) {n r : ℕ} (fixed : FixedParameters n r)
    (center parameters : TrainableParameters n r) (kappa relativeError featureError : ℝ)
    (hkappa : 0 ≤ kappa) (hrelativeError : 0 ≤ relativeError)
    (hrelativeError_lt_one : relativeError < 1) (hfeatureError : 0 ≤ featureError)
    (hn : n ≠ 0)
    (htarget : ∀ f : Lp ℝ 2 normalizedIntervalMeasure, f ∈ target.targetL2Subspace →
      kappa * ‖f‖ ^ 2 ≤
        inner ℝ (normalizedOutputFeatureCovariance fixed center f) f)
    (hresidual : ‖residualL2 fixed parameters target.continuous_eval -
        target.targetL2StarProjection (residualL2 fixed parameters target.continuous_eval)‖ ≤
      relativeError * ‖residualL2 fixed parameters target.continuous_eval‖)
    (hclose : ∀ k, ‖outerFeatureL2 fixed center k -
      outerFeatureL2 fixed parameters k‖ ≤ featureError) :
    (n : ℝ) *
        (2 * ((kappa * (1 - relativeError) ^ 2 - 2 * relativeError) -
          2 * featureError)) *
          populationLoss fixed parameters target.eval ≤
      trainableNormSq (populationGradient fixed parameters target.eval) := by
  let residual := residualL2 fixed parameters target.continuous_eval
  have htarget_lower : kappa * ‖target.targetL2StarProjection residual‖ ^ 2 ≤
      inner ℝ (normalizedOutputFeatureCovariance fixed center
        (target.targetL2StarProjection residual)) (target.targetL2StarProjection residual) := by
    apply htarget
    rw [← target.range_targetL2StarProjection]
    exact ⟨residual, rfl⟩
  have hprojection_lower : (1 - relativeError) * ‖residual‖ ≤
      ‖target.targetL2StarProjection residual‖ := by
    have htriangle : ‖residual‖ ≤
        ‖residual - target.targetL2StarProjection residual‖ +
          ‖target.targetL2StarProjection residual‖ := by
      calc
        ‖residual‖ =
            ‖(residual - target.targetL2StarProjection residual) +
              target.targetL2StarProjection residual‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    change ‖residual - target.targetL2StarProjection residual‖ ≤
      relativeError * ‖residual‖ at hresidual
    linarith
  have hprojection_upper : ‖target.targetL2StarProjection residual‖ ≤ ‖residual‖ :=
    target.norm_targetL2StarProjection_apply_le residual
  have hprojection_sq : (1 - relativeError) ^ 2 * ‖residual‖ ^ 2 ≤
      ‖target.targetL2StarProjection residual‖ ^ 2 := by
    calc
      (1 - relativeError) ^ 2 * ‖residual‖ ^ 2 =
          ((1 - relativeError) * ‖residual‖) ^ 2 := by ring
      _ ≤ ‖target.targetL2StarProjection residual‖ ^ 2 :=
        (sq_le_sq₀ (mul_nonneg (by linarith) (norm_nonneg _)) (norm_nonneg _)).mpr
          hprojection_lower
  have hcoefficient_sq : kappa * ((1 - relativeError) ^ 2 * ‖residual‖ ^ 2) ≤
      kappa * ‖target.targetL2StarProjection residual‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hprojection_sq hkappa
  have hcross : 2 * ‖target.targetL2StarProjection residual‖ *
      ‖residual - target.targetL2StarProjection residual‖ ≤
      2 * relativeError * ‖residual‖ ^ 2 := by
    calc
      2 * ‖target.targetL2StarProjection residual‖ *
          ‖residual - target.targetL2StarProjection residual‖ ≤
          2 * ‖target.targetL2StarProjection residual‖ *
            (relativeError * ‖residual‖) := by
              exact mul_le_mul_of_nonneg_left hresidual
                (mul_nonneg (by norm_num) (norm_nonneg _))
      _ ≤ 2 * ‖residual‖ * (relativeError * ‖residual‖) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hprojection_upper (by norm_num))
          (mul_nonneg hrelativeError (norm_nonneg _))
      _ = 2 * relativeError * ‖residual‖ ^ 2 := by ring
  have hnear := quadratic_lower_of_nearby_vector
    (normalizedOutputFeatureCovariance fixed center)
    (normalizedOutputFeatureCovariance_isSelfAdjoint fixed center)
    (normalizedOutputFeatureCovariance_quadratic_nonneg fixed center)
    (opNorm_normalizedOutputFeatureCovariance_le_one hn fixed center)
    kappa residual (target.targetL2StarProjection residual) htarget_lower
  have hlocal : (kappa * (1 - relativeError) ^ 2 - 2 * relativeError) * ‖residual‖ ^ 2 ≤
      inner ℝ (normalizedOutputFeatureCovariance fixed center residual) residual := by
    calc
      (kappa * (1 - relativeError) ^ 2 - 2 * relativeError) * ‖residual‖ ^ 2 =
          kappa * ((1 - relativeError) ^ 2 * ‖residual‖ ^ 2) -
            2 * relativeError * ‖residual‖ ^ 2 := by ring
      _ ≤ kappa * ‖target.targetL2StarProjection residual‖ ^ 2 -
          2 * relativeError * ‖residual‖ ^ 2 := sub_le_sub_right hcoefficient_sq _
      _ ≤ kappa * ‖target.targetL2StarProjection residual‖ ^ 2 -
          2 * ‖target.targetL2StarProjection residual‖ *
            ‖residual - target.targetL2StarProjection residual‖ := sub_le_sub_left hcross _
      _ ≤ _ := hnear
  apply populationGradient_pl_of_localOutputCovariance_lower_and_outerFeatureL2_close
    fixed center parameters target.continuous_eval
    (kappa * (1 - relativeError) ^ 2 - 2 * relativeError) featureError hfeatureError hn
  simpa only [residual] using hlocal
  exact hclose

/-- On full entry, the standard outer-row bound turns a trainable-ball radius
into the feature-closeness charge used by the target-local PL transport. -/
theorem fullEntryEvent_populationGradient_pl_of_targetCovariance_lower_relativeResidual_ball
    (target : RealTrigPolynomial) {n r : ℕ} (B A W H : ℝ) (hW : 0 ≤ W)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (center parameters : TrainableParameters n r) (radius kappa relativeError : ℝ)
    (hradius : 0 ≤ radius) (hkappa : 0 ≤ kappa) (hrelativeError : 0 ≤ relativeError)
    (hrelativeError_lt_one : relativeError < 1) (hn : n ≠ 0)
    (hball : trainableEuclideanDistance center parameters ≤ radius)
    (htarget : ∀ f : Lp ℝ 2 normalizedIntervalMeasure, f ∈ target.targetL2Subspace →
      kappa * ‖f‖ ^ 2 ≤
        inner ℝ (normalizedOutputFeatureCovariance (decodeInitialization z).1 center f) f)
    (hresidual : ‖residualL2 (decodeInitialization z).1 parameters target.continuous_eval -
        target.targetL2StarProjection
          (residualL2 (decodeInitialization z).1 parameters target.continuous_eval)‖ ≤
      relativeError * ‖residualL2 (decodeInitialization z).1 parameters target.continuous_eval‖) :
    (n : ℝ) *
        (2 * ((kappa * (1 - relativeError) ^ 2 - 2 * relativeError) -
          2 * ((r : ℝ) * W * ((n : ℝ) + 1) * radius))) *
          populationLoss (decodeInitialization z).1 parameters target.eval ≤
      trainableNormSq
        (populationGradient (decodeInitialization z).1 parameters target.eval) := by
  have hfeature_nonneg : 0 ≤ (r : ℝ) * W * ((n : ℝ) + 1) * radius := by
    positivity
  apply populationGradient_pl_of_targetCovariance_lower_relativeResidual_and_outerFeatureL2_close
    target (decodeInitialization z).1 center parameters kappa relativeError
    ((r : ℝ) * W * ((n : ℝ) + 1) * radius) hkappa hrelativeError hrelativeError_lt_one
    hfeature_nonneg hn htarget hresidual
  intro k
  calc
    ‖outerFeatureL2 (decodeInitialization z).1 center k -
        outerFeatureL2 (decodeInitialization z).1 parameters k‖ ≤
        (∑ i, |(decodeInitialization z).1.outerWeight k i|) * ((n : ℝ) + 1) * radius :=
      norm_sub_outerFeatureL2_le_of_trainableEuclideanDistance_le
        (decodeInitialization z).1 center parameters k radius hball
    _ = (∑ i, |(decodeInitialization z).1.outerWeight k i|) *
          (((n : ℝ) + 1) * radius) := by ring
    _ ≤ ((r : ℝ) * W) * (((n : ℝ) + 1) * radius) := by
      apply mul_le_mul_of_nonneg_right
      · calc
          ∑ i, |(decodeInitialization z).1.outerWeight k i| ≤ ∑ _i : Fin r, W := by
            apply Finset.sum_le_sum
            intro i _
            exact fullEntryEvent_decoded_outerWeight_bounds B A W H z hz k i
          _ = (r : ℝ) * W := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      · exact mul_nonneg (by positivity) hradius
    _ = (r : ℝ) * W * ((n : ℝ) + 1) * radius := by ring

end RealTrigPolynomial

end

end MMNNTrain
