import MMNNTrain.InitializationFrozenHiddenTaylorCandidateScoreFamilyFactorCertificate
import MMNNTrain.InitializationFrozenHiddenTaylorParametricNormalFamilyKernel

/-!
Covariance-form certificate for the frozen five-score small-ball interface.

This converts an already uniform, coordinatewise covariance diagonalization
into the factor certificate consumed by the frozen-candidate small-ball theorem.
It does not produce such a diagonalization or a uniform fifth-minor margin.
-/

namespace MMNNTrain

open ProbabilityTheory

noncomputable section

/-- A covariance-form certificate for the phase-exposed normal part of the
frozen five-score family.  It is convenient when a finite-dimensional argument
first constructs a diagonal covariance minor. -/
def HasFrozenCandidateFiveCovarianceCertificate
    (n r M : ℕ) (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (u : Fin 5 → Fin r → ℝ)
    (s : ℝ) (htarget : Continuous target) (hv : ∀ j, Continuous (v j)) : Prop :=
  (∀ ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ),
    ∀ i j : Fin 5, i ≠ j →
      cov[(fun x : Fin 5 → ℝ ↦ x i), (fun x : Fin 5 → ℝ ↦ x j);
        (((initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M) ⊗ₖ
          Kernel.deterministic
            (outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalFamily n r M 5
              target v u)
            (measurable_outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalFamily
              n r M 5 htarget hv u)).snd) ep] = 0) ∧
  (∀ ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ),
    ∀ i : Fin 5,
      s ^ 2 ≤ Var[(fun x : Fin 5 → ℝ ↦ x i);
        (((initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M) ⊗ₖ
          Kernel.deterministic
            (outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalFamily n r M 5
              target v u)
            (measurable_outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalFamily
              n r M 5 htarget hv u)).snd) ep])

/-- A uniform diagonal covariance certificate yields the raw factor
certificate used by the unconditional frozen-candidate small-ball theorem.
The only extra assumption is positive outer width, needed to cancel its
Gaussian variance from an off-diagonal zero covariance. -/
theorem HasFrozenCandidateFiveFactorCertificate.of_covariance
    {n r M : ℕ} {target : ℝ → ℝ} {v : Fin 5 → ℝ → ℝ} (u : Fin 5 → Fin r → ℝ)
    {s : ℝ} (hr : r ≠ 0) (htarget : Continuous target) (hv : ∀ j, Continuous (v j))
    (hcertificate : HasFrozenCandidateFiveCovarianceCertificate n r M target v u s htarget hv) :
    HasFrozenCandidateFiveFactorCertificate n r M target v u s := by
  constructor
  · intro ep i j hij
    have hzero := hcertificate.1 ep i j hij
    rw [initializationFrozenHiddenTaylorParametricNormalFamilyKernel_covariance
      n r M 5 htarget hv u ep i j] at hzero
    rcases mul_eq_zero.mp hzero with hscaled | hprojection
    · rcases mul_eq_zero.mp hscaled with hvariance | hrow
      · have hvariancePos : 0 < (outerWeightVariance r : ℝ) := by
          rw [outerWeightVariance_coe]
          have hrReal : 0 < (r : ℝ) := by
            exact_mod_cast Nat.pos_of_ne_zero hr
          positivity
        exact False.elim ((ne_of_gt hvariancePos) hvariance)
      · exact Or.inl hrow
    · exact Or.inr hprojection
  · intro ep i
    have hvariance := hcertificate.2 ep i
    rw [← covariance_self (measurable_pi_apply i).aemeasurable] at hvariance
    rw [initializationFrozenHiddenTaylorParametricNormalFamilyKernel_covariance
      n r M 5 htarget hv u ep i i, real_inner_self_eq_norm_sq] at hvariance
    simpa only [pow_two] using hvariance

/-- A covariance-form certificate valid only on a selected exposed-environment event. -/
def HasFrozenCandidateFiveCovarianceCertificateOn
    (n r M : ℕ) (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (u : Fin 5 → Fin r → ℝ)
    (s : ℝ) (htarget : Continuous target) (hv : ∀ j, Continuous (v j))
    (E : Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))) : Prop :=
  ∀ ep ∈ E,
    (∀ i j : Fin 5, i ≠ j →
      cov[(fun x : Fin 5 → ℝ ↦ x i), (fun x : Fin 5 → ℝ ↦ x j);
        (((initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M) ⊗ₖ
          Kernel.deterministic
            (outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalFamily n r M 5
              target v u)
            (measurable_outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalFamily
              n r M 5 htarget hv u)).snd) ep] = 0) ∧
    (∀ i : Fin 5,
      s ^ 2 ≤ Var[(fun x : Fin 5 → ℝ ↦ x i);
        (((initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M) ⊗ₖ
          Kernel.deterministic
            (outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalFamily n r M 5
              target v u)
            (measurable_outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalFamily
              n r M 5 htarget hv u)).snd) ep])

/-- An eventwise covariance diagonalization and variance floor give the eventwise factor
certificate consumed by the localized frozen-candidate small-ball theorem. -/
theorem HasFrozenCandidateFiveFactorCertificateOn.of_covariance
    {n r M : ℕ} {target : ℝ → ℝ} {v : Fin 5 → ℝ → ℝ} (u : Fin 5 → Fin r → ℝ)
    {s : ℝ} (hr : r ≠ 0) (htarget : Continuous target) (hv : ∀ j, Continuous (v j))
    (E : Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)))
    (hcertificate : HasFrozenCandidateFiveCovarianceCertificateOn
      n r M target v u s htarget hv E) :
    HasFrozenCandidateFiveFactorCertificateOn n r M target v u s E := by
  intro ep hep
  constructor
  · intro i j hij
    have hzero := (hcertificate ep hep).1 i j hij
    rw [initializationFrozenHiddenTaylorParametricNormalFamilyKernel_covariance
      n r M 5 htarget hv u ep i j] at hzero
    rcases mul_eq_zero.mp hzero with hscaled | hprojection
    · rcases mul_eq_zero.mp hscaled with hvariance | hrow
      · have hvariancePos : 0 < (outerWeightVariance r : ℝ) := by
          rw [outerWeightVariance_coe]
          have hrReal : 0 < (r : ℝ) := by
            exact_mod_cast Nat.pos_of_ne_zero hr
          positivity
        exact False.elim ((ne_of_gt hvariancePos) hvariance)
      · exact Or.inl hrow
    · exact Or.inr hprojection
  · intro i
    have hvariance := (hcertificate ep hep).2 i
    rw [← covariance_self (measurable_pi_apply i).aemeasurable] at hvariance
    rw [initializationFrozenHiddenTaylorParametricNormalFamilyKernel_covariance
      n r M 5 htarget hv u ep i i, real_inner_self_eq_norm_sq] at hvariance
    simpa only [pow_two] using hvariance

end

end MMNNTrain
