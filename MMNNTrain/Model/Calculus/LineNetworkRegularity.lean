import MMNNTrain.Model.Calculus.VariationRegularity

/-!
Joint parameter-line/source continuity for the MMNN output and the two
pointwise functions entering population-loss differentiation.  The statements
are deliberately curried through `ℝ × ℝ`, matching `CompactDomination`.
-/

namespace MMNNTrain

noncomputable section

/-- The network output is jointly continuous along every affine trainable
parameter line and in the source variable. -/
theorem continuous_network_parameterPerturb_joint {n r : ℕ}
    (fixed : FixedParameters n r) (parameters direction : TrainableParameters n r) :
    Continuous (fun z : ℝ × ℝ =>
      network fixed (parameterPerturb parameters direction z.1) z.2) := by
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
  have hphase (k : Fin n) : Continuous (fun z : ℝ × ℝ =>
      outerPhase fixed (parameterPerturb parameters direction z.1) k z.2) := by
    unfold outerPhase hiddenCurve
    apply continuous_const.add
    exact continuous_finsetSum Finset.univ fun i _ =>
      continuous_const.mul (hhidden i)
  have hfeature (k : Fin n) : Continuous (fun z : ℝ × ℝ =>
      outerFeature fixed (parameterPerturb parameters direction z.1) k z.2) := by
    unfold outerFeature
    exact Real.continuous_sin.comp (hphase k)
  have houtputAmplitude (k : Fin n) : Continuous (fun z : ℝ × ℝ =>
      (parameterPerturb parameters direction z.1).outputAmplitude k) := by
    change Continuous (fun z : ℝ × ℝ =>
      parameters.outputAmplitude k - (-z.1) * direction.outputAmplitude k)
    exact continuous_const.sub (continuous_fst.neg.mul continuous_const)
  have houtputBias : Continuous (fun z : ℝ × ℝ =>
      (parameterPerturb parameters direction z.1).outputBias) := by
    change Continuous (fun z : ℝ × ℝ =>
      parameters.outputBias - (-z.1) * direction.outputBias)
    exact continuous_const.sub (continuous_fst.neg.mul continuous_const)
  unfold network
  exact houtputBias.add (continuous_finsetSum Finset.univ fun k _ =>
    (houtputAmplitude k).mul (hfeature k))

/-- With a continuous target, the residual is jointly continuous along the
parameter line and in the source variable. -/
theorem continuous_residual_parameterPerturb_joint {n r : ℕ}
    (fixed : FixedParameters n r) (parameters direction : TrainableParameters n r)
    {target : ℝ → ℝ} (htarget : Continuous target) :
    Continuous (fun z : ℝ × ℝ =>
      residual fixed (parameterPerturb parameters direction z.1) target z.2) := by
  unfold residual
  exact (continuous_network_parameterPerturb_joint fixed parameters direction).sub
    (htarget.comp continuous_snd)

/-- The pointwise derivative of the squared residual is jointly continuous
on the parameter-line/source plane.  This is directly usable as the compact
domination integrand in the parametric integral theorem. -/
theorem continuous_residual_sq_derivative_parameterPerturb_joint {n r : ℕ}
    (fixed : FixedParameters n r) (parameters direction : TrainableParameters n r)
    {target : ℝ → ℝ} (htarget : Continuous target) :
    Continuous (fun z : ℝ × ℝ =>
      2 * residual fixed (parameterPerturb parameters direction z.1) target z.2 *
        networkFirstVariationAlong fixed parameters direction z.1 z.2) :=
  ((continuous_const.mul
      (continuous_residual_parameterPerturb_joint fixed parameters direction htarget)).mul
    (continuous_networkFirstVariationAlong_joint fixed parameters direction))

end

end MMNNTrain
