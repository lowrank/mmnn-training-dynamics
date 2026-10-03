import MMNNTrain.Model.Calculus.ResidualFirstVariation

/-!
The exact second variation of the MMNN output along an affine trainable
parameter line.  This is a pointwise calculus identity only; quantitative
Hessian estimates remain a separate analytic task.
-/

namespace MMNNTrain

noncomputable section

/-- The second directional variation of the network along an affine parameter line. -/
def networkSecondVariationAlong {n r : ℕ} (fixed : FixedParameters n r)
    (parameters direction : TrainableParameters n r) (t x : ℝ) : ℝ :=
  ∑ k, (2 * direction.outputAmplitude k *
      (Real.cos (outerPhase fixed (parameterPerturb parameters direction t) k x) *
        outerPhaseDirectionalVariation fixed direction k x) -
    (parameterPerturb parameters direction t).outputAmplitude k *
      (Real.sin (outerPhase fixed (parameterPerturb parameters direction t) k x) *
        (outerPhaseDirectionalVariation fixed direction k x) ^ 2))

private theorem hasDerivAt_affine_second (c d t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ c + s * d) d t := by
  apply HasDerivAt.congr_of_eventuallyEq
    (show HasDerivAt ((fun _ : ℝ ↦ c) + fun s ↦ s * d) d t by
      simpa only [zero_add, one_mul, id_eq] using
        (hasDerivAt_const t c).add ((hasDerivAt_id t).mul_const d))
  exact Filter.Eventually.of_forall fun _ ↦ rfl

/-- The cosine of a moving outer phase has its chain-rule derivative. -/
theorem hasDerivAt_outerCos_parameterPerturb {n r : ℕ}
    (fixed : FixedParameters n r) (parameters direction : TrainableParameters n r)
    (k : Fin n) (t x : ℝ) :
    HasDerivAt
      (fun u ↦ Real.cos (outerPhase fixed (parameterPerturb parameters direction u) k x))
      (-Real.sin (outerPhase fixed (parameterPerturb parameters direction t) k x) *
        outerPhaseDirectionalVariation fixed direction k x) t := by
  have hphase : HasDerivAt
      (fun u ↦ outerPhase fixed (parameterPerturb parameters direction u) k x)
      (outerPhaseDirectionalVariation fixed direction k x) t := by
    simpa only [outerPhase_parameterPerturb] using
      hasDerivAt_affine_second (outerPhase fixed parameters k x)
        (outerPhaseDirectionalVariation fixed direction k x) t
  exact hphase.cos

/-- The first variation itself has the exact second variation along the parameter line. -/
theorem hasDerivAt_networkFirstVariationAlong {n r : ℕ}
    (fixed : FixedParameters n r) (parameters direction : TrainableParameters n r)
    (t x : ℝ) :
    HasDerivAt
      (fun u ↦ networkFirstVariationAlong fixed parameters direction u x)
      (networkSecondVariationAlong fixed parameters direction t x) t := by
  have hAmplitude (k : Fin n) : HasDerivAt
      (fun u ↦ (parameterPerturb parameters direction u).outputAmplitude k)
      (direction.outputAmplitude k) t := by
    simpa only [parameterPerturb, simultaneousStep, neg_mul, sub_neg_eq_add] using
      hasDerivAt_affine_second (parameters.outputAmplitude k) (direction.outputAmplitude k) t
  have hTerm (k : Fin n) : HasDerivAt
      (fun u ↦ direction.outputAmplitude k *
          outerFeature fixed (parameterPerturb parameters direction u) k x +
        (parameterPerturb parameters direction u).outputAmplitude k *
          (Real.cos (outerPhase fixed (parameterPerturb parameters direction u) k x) *
            outerPhaseDirectionalVariation fixed direction k x))
      (2 * direction.outputAmplitude k *
          (Real.cos (outerPhase fixed (parameterPerturb parameters direction t) k x) *
            outerPhaseDirectionalVariation fixed direction k x) -
        (parameterPerturb parameters direction t).outputAmplitude k *
          (Real.sin (outerPhase fixed (parameterPerturb parameters direction t) k x) *
            (outerPhaseDirectionalVariation fixed direction k x) ^ 2)) t := by
    have hFirst : HasDerivAt
        (fun u ↦ direction.outputAmplitude k *
          outerFeature fixed (parameterPerturb parameters direction u) k x)
        (direction.outputAmplitude k *
          (Real.cos (outerPhase fixed (parameterPerturb parameters direction t) k x) *
            outerPhaseDirectionalVariation fixed direction k x)) t := by
      exact HasDerivAt.const_mul (direction.outputAmplitude k)
        (hasDerivAt_outerFeature_parameterPerturb fixed parameters direction k t x)
    have hCosTerm : HasDerivAt
        (fun u ↦ Real.cos (outerPhase fixed (parameterPerturb parameters direction u) k x) *
          outerPhaseDirectionalVariation fixed direction k x)
        ((-Real.sin (outerPhase fixed (parameterPerturb parameters direction t) k x) *
          outerPhaseDirectionalVariation fixed direction k x) *
          outerPhaseDirectionalVariation fixed direction k x) t := by
      exact (hasDerivAt_outerCos_parameterPerturb fixed parameters direction k t x).mul_const _
    have hSecond : HasDerivAt
        (fun u ↦ (parameterPerturb parameters direction u).outputAmplitude k *
          (Real.cos (outerPhase fixed (parameterPerturb parameters direction u) k x) *
            outerPhaseDirectionalVariation fixed direction k x))
        (direction.outputAmplitude k *
            (Real.cos (outerPhase fixed (parameterPerturb parameters direction t) k x) *
              outerPhaseDirectionalVariation fixed direction k x) +
          (parameterPerturb parameters direction t).outputAmplitude k *
            ((-Real.sin (outerPhase fixed (parameterPerturb parameters direction t) k x) *
              outerPhaseDirectionalVariation fixed direction k x) *
              outerPhaseDirectionalVariation fixed direction k x)) t :=
      (hAmplitude k).mul hCosTerm
    have hderivative :
        direction.outputAmplitude k *
            (Real.cos (outerPhase fixed (parameterPerturb parameters direction t) k x) *
              outerPhaseDirectionalVariation fixed direction k x) +
          (direction.outputAmplitude k *
              (Real.cos (outerPhase fixed (parameterPerturb parameters direction t) k x) *
                outerPhaseDirectionalVariation fixed direction k x) +
            (parameterPerturb parameters direction t).outputAmplitude k *
              ((-Real.sin (outerPhase fixed (parameterPerturb parameters direction t) k x) *
                outerPhaseDirectionalVariation fixed direction k x) *
                outerPhaseDirectionalVariation fixed direction k x)) =
          2 * direction.outputAmplitude k *
            (Real.cos (outerPhase fixed (parameterPerturb parameters direction t) k x) *
              outerPhaseDirectionalVariation fixed direction k x) -
            (parameterPerturb parameters direction t).outputAmplitude k *
              (Real.sin (outerPhase fixed (parameterPerturb parameters direction t) k x) *
                (outerPhaseDirectionalVariation fixed direction k x) ^ 2) := by
      ring
    rw [← hderivative]
    apply HasDerivAt.congr_of_eventuallyEq (hFirst.add hSecond)
    exact Filter.Eventually.of_forall fun _ ↦ rfl
  have hSum : HasDerivAt
      (fun u ↦ ∑ k, (direction.outputAmplitude k *
          outerFeature fixed (parameterPerturb parameters direction u) k x +
        (parameterPerturb parameters direction u).outputAmplitude k *
          (Real.cos (outerPhase fixed (parameterPerturb parameters direction u) k x) *
            outerPhaseDirectionalVariation fixed direction k x)))
      (∑ k, (2 * direction.outputAmplitude k *
          (Real.cos (outerPhase fixed (parameterPerturb parameters direction t) k x) *
            outerPhaseDirectionalVariation fixed direction k x) -
        (parameterPerturb parameters direction t).outputAmplitude k *
          (Real.sin (outerPhase fixed (parameterPerturb parameters direction t) k x) *
            (outerPhaseDirectionalVariation fixed direction k x) ^ 2))) t := by
    apply HasDerivAt.congr_of_eventuallyEq
      (HasDerivAt.sum (u := Finset.univ)
        (A := fun k u ↦ direction.outputAmplitude k *
          outerFeature fixed (parameterPerturb parameters direction u) k x +
          (parameterPerturb parameters direction u).outputAmplitude k *
            (Real.cos (outerPhase fixed (parameterPerturb parameters direction u) k x) *
              outerPhaseDirectionalVariation fixed direction k x))
        (A' := fun k ↦ 2 * direction.outputAmplitude k *
          (Real.cos (outerPhase fixed (parameterPerturb parameters direction t) k x) *
            outerPhaseDirectionalVariation fixed direction k x) -
          (parameterPerturb parameters direction t).outputAmplitude k *
            (Real.sin (outerPhase fixed (parameterPerturb parameters direction t) k x) *
              (outerPhaseDirectionalVariation fixed direction k x) ^ 2))
        (fun k _ ↦ hTerm k))
    exact Filter.Eventually.of_forall fun u ↦ by rw [Finset.sum_apply]
  apply HasDerivAt.congr_of_eventuallyEq
    (show HasDerivAt
        ((fun _ : ℝ ↦ direction.outputBias) +
          fun u ↦ ∑ k, (direction.outputAmplitude k *
              outerFeature fixed (parameterPerturb parameters direction u) k x +
            (parameterPerturb parameters direction u).outputAmplitude k *
              (Real.cos (outerPhase fixed (parameterPerturb parameters direction u) k x) *
                outerPhaseDirectionalVariation fixed direction k x)))
        (networkSecondVariationAlong fixed parameters direction t x) t by
      simpa only [networkSecondVariationAlong, zero_add] using
        (hasDerivAt_const t direction.outputBias).add hSum)
  exact Filter.Eventually.of_forall fun _ ↦ rfl

/-- The derivative of the squared-residual first variation is the exact pointwise
second variation. -/
theorem hasDerivAt_residual_sq_derivative_parameterPerturb_along {n r : ℕ}
    (fixed : FixedParameters n r) (parameters direction : TrainableParameters n r)
    (target : ℝ → ℝ) (t x : ℝ) :
    HasDerivAt
      (fun u ↦ 2 * residual fixed (parameterPerturb parameters direction u) target x *
        networkFirstVariationAlong fixed parameters direction u x)
      (2 * networkFirstVariationAlong fixed parameters direction t x ^ 2 +
        2 * residual fixed (parameterPerturb parameters direction t) target x *
          networkSecondVariationAlong fixed parameters direction t x) t := by
  have hderivative :
      2 * (networkFirstVariationAlong fixed parameters direction t x *
          networkFirstVariationAlong fixed parameters direction t x +
        residual fixed (parameterPerturb parameters direction t) target x *
          networkSecondVariationAlong fixed parameters direction t x) =
        2 * networkFirstVariationAlong fixed parameters direction t x ^ 2 +
          2 * residual fixed (parameterPerturb parameters direction t) target x *
            networkSecondVariationAlong fixed parameters direction t x := by
    ring
  rw [← hderivative]
  apply HasDerivAt.congr_of_eventuallyEq
    (HasDerivAt.const_mul 2
      ((hasDerivAt_residual_parameterPerturb_along fixed parameters direction target t x).mul
        (hasDerivAt_networkFirstVariationAlong fixed parameters direction t x)))
  exact Filter.Eventually.of_forall fun u ↦ by
    simp only [Pi.mul_apply]
    ring

end

end MMNNTrain
