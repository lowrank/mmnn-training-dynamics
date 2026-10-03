import MMNNTrain.Dynamics.Descent.SimultaneousStepResidualL2TaylorIdentity
import MMNNTrain.Model.Calculus.SecondVariation
import MMNNTrain.Model.Calculus.PopulationLossLineTaylorDescent

/-!
# Quadratic remainder for the literal simultaneous network step

The second-variation envelope remains an explicit analytic input.  Taylor's
theorem then gives the pointwise output error and, because the normalized
source measure has mass one, the same bound for the literal `L²` remainder.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- The absolute-value form of the one-step second-order Taylor estimate. -/
private theorem abs_taylor_one_le_of_hasDerivAt_second_abs_le
    (f f' f'' : ℝ → ℝ) (H : ℝ)
    (hfirst : ∀ t, HasDerivAt f (f' t) t)
    (hsecond : ∀ t, HasDerivAt f' (f'' t) t)
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1, |f'' t| ≤ H) :
    |f 1 - f 0 - f' 0| ≤ H / 2 := by
  have hupper := taylor_one_upper_of_hasDerivAt_second_le
    f f' f'' H hfirst hsecond
      (fun t ht ↦ (le_abs_self _).trans (hbound t ht))
  have hlower := taylor_one_upper_of_hasDerivAt_second_le
    (fun t ↦ -f t) (fun t ↦ -f' t) (fun t ↦ -f'' t) H
    (fun t ↦ (hfirst t).neg) (fun t ↦ (hsecond t).neg)
    (fun t ht ↦ (neg_le_abs (f'' t)).trans (hbound t ht))
  rw [abs_le]
  constructor <;> linarith

/-- A uniform second-variation bound on the actual descent segment controls
the literal pointwise nonlinear output error quadratically in the step. -/
theorem abs_simultaneousStepNetworkTaylorRemainder_le_of_secondVariation
    {n r : ℕ} (fixed : FixedParameters n r)
    (parameters gradient : TrainableParameters n r) (eta Hf x : ℝ)
    (hsecond : ∀ t ∈ Icc (0 : ℝ) 1,
      |networkSecondVariationAlong fixed parameters gradient (-eta * t) x| ≤ Hf) :
    |simultaneousStepNetworkTaylorRemainder fixed parameters gradient eta x| ≤
      Hf * eta ^ 2 / 2 := by
  let f : ℝ → ℝ := fun t ↦ network fixed
    (parameterPerturb parameters gradient (-eta * t)) x
  let f' : ℝ → ℝ := fun t ↦
    -eta * networkFirstVariationAlong fixed parameters gradient (-eta * t) x
  let f'' : ℝ → ℝ := fun t ↦
    eta ^ 2 * networkSecondVariationAlong fixed parameters gradient (-eta * t) x
  have hline (t : ℝ) : HasDerivAt (fun s : ℝ ↦ -eta * s) (-eta) t := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul (-eta)
  have hfirst (t : ℝ) : HasDerivAt f (f' t) t := by
    have h := (hasDerivAt_network_parameterPerturb_along
      fixed parameters gradient (-eta * t) x).comp t (hline t)
    simpa only [f, f', Function.comp_def, mul_comm] using h
  have hsecondDeriv (t : ℝ) : HasDerivAt f' (f'' t) t := by
    have h := (hasDerivAt_networkFirstVariationAlong
      fixed parameters gradient (-eta * t) x).comp t (hline t)
    have hscaled := h.const_mul (-eta)
    have hcoef : -eta *
        (networkSecondVariationAlong fixed parameters gradient (-eta * t) x * -eta) =
        eta ^ 2 * networkSecondVariationAlong fixed parameters gradient (-eta * t) x := by
      ring
    rw [hcoef] at hscaled
    simpa only [f', f'', Function.comp_def] using hscaled
  have hbound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : |f'' t| ≤ Hf * eta ^ 2 := by
    dsimp only [f'']
    rw [abs_mul, abs_of_nonneg (sq_nonneg eta)]
    exact mul_le_mul_of_nonneg_left (hsecond t ht) (sq_nonneg eta) |>.trans_eq (by ring)
  have htaylor := abs_taylor_one_le_of_hasDerivAt_second_abs_le
    f f' f'' (Hf * eta ^ 2) hfirst hsecondDeriv hbound
  have hzero : simultaneousStep parameters gradient 0 = parameters := by
    cases parameters
    simp only [simultaneousStep, zero_mul, sub_zero]
  simpa only [f, f', mul_zero, mul_one, neg_zero, parameterPerturb_zero,
    parameterPerturb_neg_eq_simultaneousStep, networkFirstVariationAlong_zero,
    neg_mul, sub_neg_eq_add, simultaneousStepNetworkTaylorRemainder,
    hzero] using htaylor

/-- The literal `L²` remainder has the same quadratic allowance, without a
source-volume factor. -/
theorem norm_simultaneousStepNetworkTaylorRemainderL2_le_of_secondVariation
    {n r : ℕ} (fixed : FixedParameters n r)
    (parameters gradient : TrainableParameters n r) (eta Hf : ℝ)
    (hHf : 0 ≤ Hf)
    (hsecond : ∀ x t, t ∈ Icc (0 : ℝ) 1 →
      |networkSecondVariationAlong fixed parameters gradient (-eta * t) x| ≤ Hf) :
    ‖simultaneousStepNetworkTaylorRemainderL2 fixed parameters gradient eta‖ ≤
      Hf * eta ^ 2 / 2 := by
  apply norm_simultaneousStepNetworkTaylorRemainderL2_le_of_pointwise
    fixed parameters gradient eta (Hf * eta ^ 2 / 2)
      (by positivity)
  intro x
  exact abs_simultaneousStepNetworkTaylorRemainder_le_of_secondVariation
    fixed parameters gradient eta Hf x (hsecond x)

#print axioms abs_simultaneousStepNetworkTaylorRemainder_le_of_secondVariation
#print axioms norm_simultaneousStepNetworkTaylorRemainderL2_le_of_secondVariation

end

end MMNNTrain
