import MMNNTrain.Model.Operators.OuterCovariancePerturbation

/-!
Deterministic transfer of a quadratic lower bound through an operator-norm
perturbation.  This is only an analytic interface: it assumes the reference
lower bound and the perturbation estimate, and makes no empirical or dynamics
assertion.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- An operator-norm perturbation transfers a quadratic lower bound with the
expected additive loss. -/
theorem quadratic_lower_bound_sub_opNorm {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (reference target : E →L[ℝ] E) (κ ε : ℝ)
    (hlower : ∀ f : E, κ * ‖f‖ ^ 2 ≤ inner ℝ (reference f) f)
    (hperturb : ‖reference - target‖ ≤ ε) (f : E) :
    (κ - ε) * ‖f‖ ^ 2 ≤ inner ℝ (target f) f := by
  have herror :
      inner ℝ (reference f) f - inner ℝ (target f) f ≤ ε * ‖f‖ ^ 2 := by
    calc
      inner ℝ (reference f) f - inner ℝ (target f) f =
          inner ℝ ((reference - target) f) f := by
        rw [sub_apply, inner_sub_left]
      _ ≤ ‖(reference - target) f‖ * ‖f‖ := real_inner_le_norm _ _
      _ ≤ (‖reference - target‖ * ‖f‖) * ‖f‖ := by
        gcongr
        exact (reference - target).le_opNorm f
      _ ≤ ε * ‖f‖ ^ 2 := by
        calc
          (‖reference - target‖ * ‖f‖) * ‖f‖ ≤ (ε * ‖f‖) * ‖f‖ := by
            gcongr
          _ = ε * ‖f‖ ^ 2 := by ring
  calc
    (κ - ε) * ‖f‖ ^ 2 = κ * ‖f‖ ^ 2 - ε * ‖f‖ ^ 2 := by ring
    _ ≤ inner ℝ (reference f) f - ε * ‖f‖ ^ 2 :=
      sub_le_sub_right (hlower f) _
    _ ≤ inner ℝ (target f) f := by linarith

/-- An operator-norm perturbation bounds the target quadratic form below by
the reference quadratic form minus its exact Cauchy--Schwarz error.  Unlike a
coercivity transfer, this does not assume a scalar lower bound for the
reference operator. -/
theorem quadratic_reference_sub_opNorm_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (reference target : E →L[ℝ] E) (ε : ℝ) (f : E)
    (hperturb : ‖reference - target‖ ≤ ε) :
    inner ℝ (reference f) f - ε * ‖f‖ ^ 2 ≤ inner ℝ (target f) f := by
  have herror :
      inner ℝ (reference f) f - inner ℝ (target f) f ≤ ε * ‖f‖ ^ 2 := by
    calc
      inner ℝ (reference f) f - inner ℝ (target f) f =
          inner ℝ ((reference - target) f) f := by
            rw [sub_apply, inner_sub_left]
      _ ≤ ‖(reference - target) f‖ * ‖f‖ := real_inner_le_norm _ _
      _ ≤ (‖reference - target‖ * ‖f‖) * ‖f‖ := by
            gcongr
            exact (reference - target).le_opNorm f
      _ ≤ ε * ‖f‖ ^ 2 := by
            calc
              (‖reference - target‖ * ‖f‖) * ‖f‖ ≤ (ε * ‖f‖) * ‖f‖ := by
                gcongr
              _ = ε * ‖f‖ ^ 2 := by ring
  linarith

/-- The same operator-norm transfer at one specified vector.  This local form
is the appropriate interface when a finite-rank covariance is only known to
be coercive on the actual residual, rather than on all of the ambient `L²`
space. -/
theorem quadratic_lower_at_vector_sub_opNorm {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (reference target : E →L[ℝ] E) (κ ε : ℝ) (f : E)
    (hlower : κ * ‖f‖ ^ 2 ≤ inner ℝ (reference f) f)
    (hperturb : ‖reference - target‖ ≤ ε) :
    (κ - ε) * ‖f‖ ^ 2 ≤ inner ℝ (target f) f := by
  have herror :
      inner ℝ (reference f) f - inner ℝ (target f) f ≤ ε * ‖f‖ ^ 2 := by
    calc
      inner ℝ (reference f) f - inner ℝ (target f) f =
          inner ℝ ((reference - target) f) f := by
        rw [sub_apply, inner_sub_left]
      _ ≤ ‖(reference - target) f‖ * ‖f‖ := real_inner_le_norm _ _
      _ ≤ (‖reference - target‖ * ‖f‖) * ‖f‖ := by
        gcongr
        exact (reference - target).le_opNorm f
      _ ≤ ε * ‖f‖ ^ 2 := by
        calc
          (‖reference - target‖ * ‖f‖) * ‖f‖ ≤ (ε * ‖f‖) * ‖f‖ := by
            gcongr
          _ = ε * ‖f‖ ^ 2 := by ring
  calc
    (κ - ε) * ‖f‖ ^ 2 = κ * ‖f‖ ^ 2 - ε * ‖f‖ ^ 2 := by ring
    _ ≤ inner ℝ (reference f) f - ε * ‖f‖ ^ 2 :=
      sub_le_sub_right hlower _
    _ ≤ inner ℝ (target f) f := by linarith

/-- The preceding transfer specialized to normalized MMNN output covariance.
The reference lower bound and the covariance perturbation are explicit
hypotheses. -/
theorem normalizedOutputFeatureCovariance_quadratic_lower_of_opNorm_sub_le
    {n r : ℕ} (fixed : FixedParameters n r)
    (parameters₀ parameters₁ : TrainableParameters n r) (κ ε : ℝ)
    (hlower : ∀ f : Lp ℝ 2 normalizedIntervalMeasure,
      κ * ‖f‖ ^ 2 ≤
        inner ℝ (normalizedOutputFeatureCovariance fixed parameters₀ f) f)
    (hperturb : ‖normalizedOutputFeatureCovariance fixed parameters₀ -
      normalizedOutputFeatureCovariance fixed parameters₁‖ ≤ ε)
    (f : Lp ℝ 2 normalizedIntervalMeasure) :
    (κ - ε) * ‖f‖ ^ 2 ≤
      inner ℝ (normalizedOutputFeatureCovariance fixed parameters₁ f) f := by
  exact quadratic_lower_bound_sub_opNorm
    (normalizedOutputFeatureCovariance fixed parameters₀)
    (normalizedOutputFeatureCovariance fixed parameters₁) κ ε hlower hperturb f

/-- A uniform outer-feature approximation transfers a reference output-
covariance lower bound, with the concrete loss supplied by the existing
covariance perturbation estimate. -/
theorem normalizedOutputFeatureCovariance_quadratic_lower_of_outerFeatureL2_close
    {n r : ℕ} (hn : n ≠ 0) (fixed : FixedParameters n r)
    (parameters₀ parameters₁ : TrainableParameters n r) (κ ε : ℝ) (hε : 0 ≤ ε)
    (hlower : ∀ f : Lp ℝ 2 normalizedIntervalMeasure,
      κ * ‖f‖ ^ 2 ≤
        inner ℝ (normalizedOutputFeatureCovariance fixed parameters₀ f) f)
    (hclose : ∀ k, ‖outerFeatureL2 fixed parameters₀ k -
      outerFeatureL2 fixed parameters₁ k‖ ≤ ε)
    (f : Lp ℝ 2 normalizedIntervalMeasure) :
    (κ - 2 * ε) * ‖f‖ ^ 2 ≤
      inner ℝ (normalizedOutputFeatureCovariance fixed parameters₁ f) f := by
  exact normalizedOutputFeatureCovariance_quadratic_lower_of_opNorm_sub_le
    fixed parameters₀ parameters₁ κ (2 * ε) hlower
    (opNorm_normalizedOutputFeatureCovariance_sub_le hn fixed parameters₀ parameters₁ ε hε hclose) f

end

end MMNNTrain
