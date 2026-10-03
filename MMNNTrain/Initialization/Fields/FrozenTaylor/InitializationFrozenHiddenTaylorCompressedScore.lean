import MMNNTrain.Initialization.EntryKick.Fields.InitializationFirstKickScoreExactAmplitudeSplit
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorCoefficientTangential
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorNormalScoreIntegrable
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorScoreSplit

/-!
The conditioning-correct tangential--normal decomposition of a frozen
hidden-Taylor score.  Its normal coefficient field is frozen at the exposed
tangential matrix, before the normal outer matrix is used.  This is an exact
scalar identity, not a covariance or small-ball estimate.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- Replacing the phase matrix in a frozen normal score by its hidden-Taylor
tangential projection leaves the score unchanged. -/
theorem outerWeightMatrixEnvironmentFrozenHiddenTaylorNormalScore_tangential_eq
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (A N : Fin n → Fin r → ℝ)
    (target v : ℝ → ℝ) (u : Fin r → ℝ) :
    outerWeightMatrixEnvironmentFrozenHiddenTaylorNormalScore n r M e
      (fun l => (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M e).mulVec (A l))
      N target v u =
    outerWeightMatrixEnvironmentFrozenHiddenTaylorNormalScore n r M e A N target v u := by
  unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorNormalScore
  apply integral_congr_ae
  filter_upwards [] with x
  rw [outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual_tangential_eq]
  apply congrArg
    (fun q : ℝ => outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual n r M e A target x *
      v x * q)
  apply Finset.sum_congr rfl
  intro k _
  rw [outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature_tangential_eq]

/-- The frozen full score splits into a tangential score and a normal score
whose coefficient field depends only on the exposed tangential matrix. -/
theorem outerWeightMatrixEnvironmentFrozenHiddenTaylorScore_eq_projected_add_normal
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    {target v : ℝ → ℝ} (htarget : Continuous target) (hv : Continuous v)
    (u : Fin r → ℝ) :
    outerWeightMatrixEnvironmentFrozenHiddenTaylorScore n r M e A target v u =
      outerWeightMatrixEnvironmentFrozenHiddenTaylorTangentialScore n r M e
        (fun l => (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M e).mulVec (A l))
        (fun l => (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M e).mulVec (A l))
        target v u +
      outerWeightMatrixEnvironmentFrozenHiddenTaylorNormalScore n r M e
        (fun l => (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M e).mulVec (A l))
        (fun l => (outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M e).mulVec
          (A l))
        target v u := by
  have hPQ (e : OuterWeightMatrixEnvironment n r) :
      outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M e +
        outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M e = 1 := by
    rw [outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix,
      ← add_sub_assoc, add_sub_cancel_left]
  have hdecompose := outerWeightMatrixParametricMatrixPairFunctional_fst_add_snd_eq n r
    (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M)
    (outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M) hPQ (e, A)
  have hsplit : ∀ k i, A k i =
      (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M e).mulVec (A k) i +
        (outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M e).mulVec
          (A k) i := by
    intro k i
    have hentry := congrFun (congrFun hdecompose k) i
    change
      (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M e).mulVec (A k) i +
          (outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M e).mulVec
            (A k) i = A k i at hentry
    exact hentry.symm
  have hintegrable : ∀ k : Fin n,
      Integrable
        (fun x ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual n r M e A target x *
          v x * outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M e A k x)
        normalizedIntervalMeasure := by
    intro k
    exact integrable_outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficientIntegrand
      n r M e A htarget hv k
  rw [outerWeightMatrixEnvironmentFrozenHiddenTaylorScore_eq_tangential_add_normal
    n r M e A
    (fun l => (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M e).mulVec (A l))
    (fun l => (outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M e).mulVec
      (A l))
    target v u hsplit hintegrable]
  unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorTangentialScore
  exact congrArg₂ (· + ·)
    (outerWeightMatrixEnvironmentFrozenHiddenTaylorNormalScore_tangential_eq n r M e A
      (fun l => (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M e).mulVec (A l))
      target v u).symm
    (outerWeightMatrixEnvironmentFrozenHiddenTaylorNormalScore_tangential_eq n r M e A
      (fun l => (outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M e).mulVec
        (A l))
      target v u).symm

/-- The normal summand of the projected frozen-score split is literally the
singleton normal-response action with tangentially frozen coefficients. -/
theorem outerWeightMatrixEnvironmentFrozenHiddenTaylorScore_eq_projected_add_normal_action
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    {target v : ℝ → ℝ} (htarget : Continuous target) (hv : Continuous v)
    (u : Fin r → ℝ) :
    outerWeightMatrixEnvironmentFrozenHiddenTaylorScore n r M e A target v u =
      outerWeightMatrixEnvironmentFrozenHiddenTaylorTangentialScore n r M e
        (fun l => (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M e).mulVec (A l))
        (fun l => (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M e).mulVec (A l))
        target v u +
      outerWeightMatrixNormalResponseAction n r 1
        (fun _ ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e
          (fun l => (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M e).mulVec
            (A l)) target v)
        (fun _ ↦ u)
        (fun l => (outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M e).mulVec
          (A l)) 0 := by
  rw [outerWeightMatrixEnvironmentFrozenHiddenTaylorScore_eq_projected_add_normal
    n r M e A htarget hv u]
  rw [outerWeightMatrixEnvironmentFrozenHiddenTaylorNormalScore_eq_action_apply_of_continuous
    n r M e
    (fun l => (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M e).mulVec (A l))
    (fun l => (outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M e).mulVec
      (A l))
    htarget hv u]

end

end MMNNTrain
