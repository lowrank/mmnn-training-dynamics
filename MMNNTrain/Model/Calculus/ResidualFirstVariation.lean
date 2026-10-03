import MMNNTrain.Model.Calculus.FirstVariation

/-!
Pointwise first variations of the MMNN residual and its square along an
affine trainable-parameter line.  These are the exact calculus inputs for
the dominated population-integral argument.
-/

namespace MMNNTrain

noncomputable section

/-- The residual has the network first variation along every affine
trainable-parameter line. -/
theorem hasDerivAt_residual_parameterPerturb_along {n r : ℕ}
    (fixed : FixedParameters n r) (parameters direction : TrainableParameters n r)
    (target : ℝ → ℝ) (t x : ℝ) :
    HasDerivAt
      (fun u => residual fixed (parameterPerturb parameters direction u) target x)
      (networkFirstVariationAlong fixed parameters direction t x) t := by
  unfold residual
  convert!
    (hasDerivAt_network_parameterPerturb_along fixed parameters direction t x).sub
      (hasDerivAt_const t (target x)) using 1
  simp

/-- The squared residual has the expected pointwise first variation. -/
theorem hasDerivAt_residual_sq_parameterPerturb_along {n r : ℕ}
    (fixed : FixedParameters n r) (parameters direction : TrainableParameters n r)
    (target : ℝ → ℝ) (t x : ℝ) :
    HasDerivAt
      (fun u => residual fixed (parameterPerturb parameters direction u) target x ^ 2)
      (2 * residual fixed (parameterPerturb parameters direction t) target x *
        networkFirstVariationAlong fixed parameters direction t x) t := by
  have hresidual :=
    hasDerivAt_residual_parameterPerturb_along fixed parameters direction target t x
  convert! hresidual.mul hresidual using 1
  · funext u
    simp only [pow_two, Pi.mul_apply]
  · ring

/-- The residual derivative at the base parameter is the base first
variation. -/
theorem hasDerivAt_residual_parameterPerturb {n r : ℕ}
    (fixed : FixedParameters n r) (parameters direction : TrainableParameters n r)
    (target : ℝ → ℝ) (x : ℝ) :
    HasDerivAt
      (fun u => residual fixed (parameterPerturb parameters direction u) target x)
      (networkFirstVariation fixed parameters direction x) 0 := by
  simpa only [networkFirstVariationAlong_zero] using
    hasDerivAt_residual_parameterPerturb_along fixed parameters direction target 0 x

/-- The squared residual derivative at the base parameter is twice the
residual times the base first variation. -/
theorem hasDerivAt_residual_sq_parameterPerturb {n r : ℕ}
    (fixed : FixedParameters n r) (parameters direction : TrainableParameters n r)
    (target : ℝ → ℝ) (x : ℝ) :
    HasDerivAt
      (fun u => residual fixed (parameterPerturb parameters direction u) target x ^ 2)
      (2 * residual fixed parameters target x *
        networkFirstVariation fixed parameters direction x) 0 := by
  simpa only [parameterPerturb_zero, networkFirstVariationAlong_zero] using
    hasDerivAt_residual_sq_parameterPerturb_along fixed parameters direction target 0 x

end

end MMNNTrain
