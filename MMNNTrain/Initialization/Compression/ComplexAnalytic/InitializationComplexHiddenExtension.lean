import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenCoordinateTaylor
import Mathlib.Analysis.Complex.RealDeriv

/-!
The deterministic entire extension of an initialized hidden coordinate.

This is only the analytic-continuation bridge needed before applying Cauchy
estimates.  It contains neither a random event nor a complex-disk bound.
-/

namespace MMNNTrain

noncomputable section

/-- The complex entire continuation of one fixed inner sine feature. -/
def complexInnerFeature {n r : ℕ} (fixed : FixedParameters n r)
    (j : Fin n) (z : ℂ) : ℂ :=
  Complex.sin (fixed.innerFrequency j * z + fixed.innerPhase j)

/-- The complex entire continuation of one initialized hidden coordinate. -/
def complexHiddenCoordinate {n r : ℕ} (fixed : FixedParameters n r)
    (trainable : TrainableParameters n r) (i : Fin r) (z : ℂ) : ℂ :=
  trainable.hiddenBias i +
    ∑ j, trainable.hiddenWeight i j * complexInnerFeature fixed j z

/-- The complex inner feature is differentiable on the whole complex plane. -/
theorem differentiable_complexInnerFeature {n r : ℕ} (fixed : FixedParameters n r)
    (j : Fin n) : Differentiable ℂ (complexInnerFeature fixed j) := by
  unfold complexInnerFeature
  fun_prop

/-- The complex hidden-coordinate continuation is entire. -/
theorem differentiable_complexHiddenCoordinate {n r : ℕ} (fixed : FixedParameters n r)
    (trainable : TrainableParameters n r) (i : Fin r) :
    Differentiable ℂ (complexHiddenCoordinate fixed trainable i) := by
  unfold complexHiddenCoordinate
  apply Differentiable.add (differentiable_const _)
  have hsum : Differentiable ℂ (∑ j : Fin n, fun z : ℂ =>
      (trainable.hiddenWeight i j : ℂ) * complexInnerFeature fixed j z) := by
    apply Differentiable.sum
    intro j _
    exact (differentiable_const _).mul (differentiable_complexInnerFeature fixed j)
  have hsum_apply : (fun z : ℂ => ∑ j, (trainable.hiddenWeight i j : ℂ) *
      complexInnerFeature fixed j z) = ∑ j : Fin n, fun z : ℂ =>
      (trainable.hiddenWeight i j : ℂ) * complexInnerFeature fixed j z := by
    funext z
    simp
  rw [hsum_apply]
  exact hsum

/-- On real inputs the complex hidden continuation agrees exactly with the
real initialized hidden coordinate. -/
theorem complexHiddenCoordinate_ofReal {n r : ℕ} (fixed : FixedParameters n r)
    (trainable : TrainableParameters n r) (i : Fin r) (x : ℝ) :
    complexHiddenCoordinate fixed trainable i x = hiddenCoordinate fixed trainable i x := by
  simp [complexHiddenCoordinate, complexInnerFeature, hiddenCoordinate, innerFeature,
    Complex.ofReal_sin]

/-- The source-rescaled complex hidden coordinate.  Its restriction to the
real axis is the source-rescaled real hidden coordinate used by the direct
Taylor modules. -/
def sourceTaylorRescaledComplexHiddenCoordinate {n r : ℕ} (fixed : FixedParameters n r)
    (trainable : TrainableParameters n r) (i : Fin r) (z : ℂ) : ℂ :=
  complexHiddenCoordinate fixed trainable i (2 * z - 1)

/-- The source-rescaled complex hidden coordinate is entire. -/
theorem differentiable_sourceTaylorRescaledComplexHiddenCoordinate {n r : ℕ}
    (fixed : FixedParameters n r) (trainable : TrainableParameters n r) (i : Fin r) :
    Differentiable ℂ (sourceTaylorRescaledComplexHiddenCoordinate fixed trainable i) := by
  unfold sourceTaylorRescaledComplexHiddenCoordinate
  apply (differentiable_complexHiddenCoordinate fixed trainable i).comp
  fun_prop

/-- Exact real-axis restriction needed by
`hasRescaledCauchyTaylorCoefficientEnvelope_of_complex`. -/
theorem sourceTaylorRescaledComplexHiddenCoordinate_restricts {n r : ℕ}
    (fixed : FixedParameters n r) (trainable : TrainableParameters n r) (i : Fin r) (t : ℝ) :
    sourceTaylorRescaled (hiddenCoordinate fixed trainable i) t =
      (sourceTaylorRescaledComplexHiddenCoordinate fixed trainable i t).re := by
  unfold sourceTaylorRescaled sourceTaylorRescaledComplexHiddenCoordinate
  rw [show ((2 : ℂ) * (t : ℂ) - 1) = ((2 * t - 1 : ℝ) : ℂ) by norm_num]
  rw [complexHiddenCoordinate_ofReal]
  rfl

end

end MMNNTrain
