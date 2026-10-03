import MMNNTrain.Model.Calculus.LineNetworkRegularity
import MMNNTrain.Model.Calculus.SecondVariation

/-!
Joint compact regularity for the literal second variation along one affine
trainable-parameter line.  These facts are the domination input for a later
second differentiation of the population loss; they state no Hessian bound.
-/

namespace MMNNTrain

noncomputable section

/-- One outer phase is jointly continuous in affine-line time and source. -/
theorem continuous_outerPhase_parameterPerturb_joint {n r : ℕ}
    (fixed : FixedParameters n r) (parameters direction : TrainableParameters n r)
    (k : Fin n) :
    Continuous (fun z : ℝ × ℝ =>
      outerPhase fixed (parameterPerturb parameters direction z.1) k z.2) := by
  have hhidden (i : Fin r) : Continuous (fun z : ℝ × ℝ =>
      hiddenCoordinate fixed (parameterPerturb parameters direction z.1) i z.2) := by
    change Continuous (fun z : ℝ × ℝ =>
      parameters.hiddenBias i - (-z.1) * direction.hiddenBias i +
        ∑ j, (parameters.hiddenWeight i j - (-z.1) * direction.hiddenWeight i j) *
          innerFeature fixed j z.2)
    apply (continuous_const.sub (continuous_fst.neg.mul continuous_const)).add
    apply continuous_finsetSum Finset.univ
    intro j _
    exact (continuous_const.sub (continuous_fst.neg.mul continuous_const)).mul
      ((continuous_innerFeature fixed j).comp continuous_snd)
  unfold outerPhase hiddenCurve
  apply continuous_const.add
  exact continuous_finsetSum Finset.univ fun i _ => continuous_const.mul (hhidden i)

/-- The literal second variation is jointly continuous in affine-line time
and source. -/
theorem continuous_networkSecondVariationAlong_joint {n r : ℕ}
    (fixed : FixedParameters n r) (parameters direction : TrainableParameters n r) :
    Continuous (fun z : ℝ × ℝ =>
      networkSecondVariationAlong fixed parameters direction z.1 z.2) := by
  have hphase (k : Fin n) : Continuous (fun z : ℝ × ℝ =>
      outerPhase fixed (parameterPerturb parameters direction z.1) k z.2) :=
    continuous_outerPhase_parameterPerturb_joint fixed parameters direction k
  have houtputAmplitude (k : Fin n) : Continuous (fun z : ℝ × ℝ =>
      (parameterPerturb parameters direction z.1).outputAmplitude k) := by
    change Continuous (fun z : ℝ × ℝ =>
      parameters.outputAmplitude k - (-z.1) * direction.outputAmplitude k)
    exact continuous_const.sub (continuous_fst.neg.mul continuous_const)
  have hdirectionalPhase (k : Fin n) : Continuous (fun z : ℝ × ℝ =>
      outerPhaseDirectionalVariation fixed direction k z.2) :=
    (continuous_outerPhaseDirectionalVariation fixed direction k).comp continuous_snd
  unfold networkSecondVariationAlong
  apply continuous_finsetSum Finset.univ
  intro k _
  exact
    (continuous_const.mul
      ((Real.continuous_cos.comp (hphase k)).mul (hdirectionalPhase k))).sub
      ((houtputAmplitude k).mul
        ((Real.continuous_sin.comp (hphase k)).mul ((hdirectionalPhase k).pow 2)))

/-- The derivative of the squared-residual derivative is jointly continuous
on the same parameter-line/source plane. -/
theorem continuous_residual_sq_second_derivative_parameterPerturb_joint {n r : ℕ}
    (fixed : FixedParameters n r) (parameters direction : TrainableParameters n r)
    {target : ℝ → ℝ} (htarget : Continuous target) :
    Continuous (fun z : ℝ × ℝ =>
      2 * networkFirstVariationAlong fixed parameters direction z.1 z.2 ^ 2 +
        2 * residual fixed (parameterPerturb parameters direction z.1) target z.2 *
          networkSecondVariationAlong fixed parameters direction z.1 z.2) := by
  exact
    (continuous_const.mul
      ((continuous_networkFirstVariationAlong_joint fixed parameters direction).pow 2)).add
      ((continuous_const.mul
        (continuous_residual_parameterPerturb_joint fixed parameters direction htarget)).mul
          (continuous_networkSecondVariationAlong_joint fixed parameters direction))

end

end MMNNTrain
