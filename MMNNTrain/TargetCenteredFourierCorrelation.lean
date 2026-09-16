import MMNNTrain.InitializationNearIdentityWitness
import MMNNTrain.NormalizedIntegralBounds
import MMNNTrain.TargetCenteredBasisRepresentative
import MMNNTrain.TargetCenteredEnergyCoefficient
import MMNNTrain.TargetCoefficientRecovery

/-!
Exact and stable Fourier correlations of the centered trigonometric target.

This module is deterministic source-space algebra.  It identifies a nonzero
positive-frequency correlation whenever the centered target energy is positive,
and transfers that correlation to a sufficiently accurate near-identity mode.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

private theorem integrable_normalized_of_continuous {f : ℝ → ℝ}
    (hf : Continuous f) : Integrable f normalizedIntervalMeasure := by
  rw [normalizedIntervalMeasure]
  exact hf.integrableOn_Icc.smul_measure (by norm_num)

private theorem ae_mem_unitInterval_normalizedIntervalMeasure_centeredFourier :
    ∀ᵐ x ∂normalizedIntervalMeasure, x ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [normalizedIntervalMeasure]
  exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc)
    (1 / 2 : ENNReal)

namespace RealTrigPolynomial

/-- The centered target representative has zero normalized source mean. -/
theorem normalized_integral_centeredTarget_eq_zero (target : RealTrigPolynomial) :
    (∫ x, target.eval x - target.cosine 0 ∂normalizedIntervalMeasure) = 0 := by
  have heval : Integrable target.eval normalizedIntervalMeasure :=
    integrable_normalized_of_continuous target.continuous_eval
  have hconst : Integrable (fun _ : ℝ ↦ target.cosine 0) normalizedIntervalMeasure :=
    integrable_normalized_of_continuous continuous_const
  rw [integral_sub heval hconst, target.normalized_integral_eval_eq_cosine_zero]
  rw [integral_const, Measure.real, normalizedIntervalMeasure_univ]
  norm_num

/-- Centering leaves every positive cosine Fourier correlation unchanged. -/
theorem normalized_integral_centeredTarget_mul_cos_pi_succ_eq_half_cosine
    (target : RealTrigPolynomial) (k : Fin target.degree) :
    (∫ x, (target.eval x - target.cosine 0) *
      Real.cos (Real.pi * ((k : ℝ) + 1) * x) ∂normalizedIntervalMeasure) =
      (1 / 2 : ℝ) * target.cosine k.succ := by
  have hmode : Continuous fun x : ℝ ↦
      Real.cos (Real.pi * ((k : ℝ) + 1) * x) := by fun_prop
  have heval : Integrable (fun x ↦ target.eval x *
      Real.cos (Real.pi * ((k : ℝ) + 1) * x)) normalizedIntervalMeasure :=
    integrable_normalized_of_continuous (target.continuous_eval.mul hmode)
  have hconst : Integrable (fun x ↦ target.cosine 0 *
      Real.cos (Real.pi * ((k : ℝ) + 1) * x)) normalizedIntervalMeasure :=
    integrable_normalized_of_continuous (continuous_const.mul hmode)
  have hzero :
      (∫ x, Real.cos (Real.pi * ((k : ℝ) + 1) * x) ∂normalizedIntervalMeasure) = 0 := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      normalized_integral_cos_pi_nat_eq_zero (k.val + 1) (Nat.succ_pos k.val)
  calc
    (∫ x, (target.eval x - target.cosine 0) *
        Real.cos (Real.pi * ((k : ℝ) + 1) * x) ∂normalizedIntervalMeasure) =
        (∫ x, target.eval x * Real.cos (Real.pi * ((k : ℝ) + 1) * x)
          ∂normalizedIntervalMeasure) -
        ∫ x, target.cosine 0 * Real.cos (Real.pi * ((k : ℝ) + 1) * x)
          ∂normalizedIntervalMeasure := by
      rw [show (fun x ↦ (target.eval x - target.cosine 0) *
          Real.cos (Real.pi * ((k : ℝ) + 1) * x)) =
          fun x ↦ target.eval x * Real.cos (Real.pi * ((k : ℝ) + 1) * x) -
            target.cosine 0 * Real.cos (Real.pi * ((k : ℝ) + 1) * x) by
            funext x
            ring]
      exact integral_sub heval hconst
    _ = (1 / 2 : ℝ) * target.cosine k.succ := by
      rw [target.normalized_integral_eval_mul_cos_pi_succ_eq_half_cosine k]
      rw [integral_const_mul, hzero, mul_zero]
      ring

/-- Centering leaves every positive sine Fourier correlation unchanged. -/
theorem normalized_integral_centeredTarget_mul_sin_pi_succ_eq_half_sine
    (target : RealTrigPolynomial) (k : Fin target.degree) :
    (∫ x, (target.eval x - target.cosine 0) *
      Real.sin (Real.pi * ((k : ℝ) + 1) * x) ∂normalizedIntervalMeasure) =
      (1 / 2 : ℝ) * target.sine k := by
  have hmode : Continuous fun x : ℝ ↦
      Real.sin (Real.pi * ((k : ℝ) + 1) * x) := by fun_prop
  have heval : Integrable (fun x ↦ target.eval x *
      Real.sin (Real.pi * ((k : ℝ) + 1) * x)) normalizedIntervalMeasure :=
    integrable_normalized_of_continuous (target.continuous_eval.mul hmode)
  have hconst : Integrable (fun x ↦ target.cosine 0 *
      Real.sin (Real.pi * ((k : ℝ) + 1) * x)) normalizedIntervalMeasure :=
    integrable_normalized_of_continuous (continuous_const.mul hmode)
  have hzero :
      (∫ x, Real.sin (Real.pi * ((k : ℝ) + 1) * x) ∂normalizedIntervalMeasure) = 0 := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      normalized_integral_sin_pi_nat_eq_zero (k.val + 1) (Nat.succ_pos k.val)
  calc
    (∫ x, (target.eval x - target.cosine 0) *
        Real.sin (Real.pi * ((k : ℝ) + 1) * x) ∂normalizedIntervalMeasure) =
        (∫ x, target.eval x * Real.sin (Real.pi * ((k : ℝ) + 1) * x)
          ∂normalizedIntervalMeasure) -
        ∫ x, target.cosine 0 * Real.sin (Real.pi * ((k : ℝ) + 1) * x)
          ∂normalizedIntervalMeasure := by
      rw [show (fun x ↦ (target.eval x - target.cosine 0) *
          Real.sin (Real.pi * ((k : ℝ) + 1) * x)) =
          fun x ↦ target.eval x * Real.sin (Real.pi * ((k : ℝ) + 1) * x) -
            target.cosine 0 * Real.sin (Real.pi * ((k : ℝ) + 1) * x) by
            funext x
            ring]
      exact integral_sub heval hconst
    _ = (1 / 2 : ℝ) * target.sine k := by
      rw [target.normalized_integral_eval_mul_sin_pi_succ_eq_half_sine k]
      rw [integral_const_mul, hzero, mul_zero]
      ring

/-- A nonzero positive cosine coefficient gives a nonzero centered correlation. -/
theorem normalized_integral_centeredTarget_mul_cos_pi_succ_ne_zero
    (target : RealTrigPolynomial) (k : Fin target.degree) (hcos : target.cosine k.succ ≠ 0) :
    (∫ x, (target.eval x - target.cosine 0) *
      Real.cos (Real.pi * ((k : ℝ) + 1) * x) ∂normalizedIntervalMeasure) ≠ 0 := by
  rw [target.normalized_integral_centeredTarget_mul_cos_pi_succ_eq_half_cosine k]
  exact mul_ne_zero (by norm_num) hcos

/-- A nonzero positive sine coefficient gives a nonzero centered correlation. -/
theorem normalized_integral_centeredTarget_mul_sin_pi_succ_ne_zero
    (target : RealTrigPolynomial) (k : Fin target.degree) (hsin : target.sine k ≠ 0) :
    (∫ x, (target.eval x - target.cosine 0) *
      Real.sin (Real.pi * ((k : ℝ) + 1) * x) ∂normalizedIntervalMeasure) ≠ 0 := by
  rw [target.normalized_integral_centeredTarget_mul_sin_pi_succ_eq_half_sine k]
  exact mul_ne_zero (by norm_num) hsin

/-- A positive centered energy selects a positive Fourier mode with a nonzero
centered target correlation. -/
theorem exists_nonzero_centeredTarget_positiveFourier_correlation_of_energy_pos
    (target : RealTrigPolynomial) (henergy : 0 < target.centeredTargetL2Energy) :
    ∃ k : Fin target.degree,
      (∫ x, (target.eval x - target.cosine 0) *
        Real.cos (Real.pi * ((k : ℝ) + 1) * x) ∂normalizedIntervalMeasure) ≠ 0 ∨
      (∫ x, (target.eval x - target.cosine 0) *
        Real.sin (Real.pi * ((k : ℝ) + 1) * x) ∂normalizedIntervalMeasure) ≠ 0 := by
  rcases exists_nonzero_positiveCoefficient_of_centeredTargetL2Energy_pos target henergy with
    ⟨k, hcos | hsin⟩
  · exact ⟨k, Or.inl
      (target.normalized_integral_centeredTarget_mul_cos_pi_succ_ne_zero k hcos)⟩
  · exact ⟨k, Or.inr
      (target.normalized_integral_centeredTarget_mul_sin_pi_succ_ne_zero k hsin)⟩

/-- Uniform near-identity cosine approximation controls its centered target
correlation with the target envelope as multiplier. -/
theorem abs_integral_centeredTarget_mul_nearIdentityOuterFeature_sub_cos_le
    (target : RealTrigPolynomial) {omega epsilon : ℝ} (hepsilon : 0 < epsilon) :
    |(∫ x, (target.eval x - target.cosine 0) *
        nearIdentityOuterFeature (Real.pi / 2) omega epsilon x
          ∂normalizedIntervalMeasure) -
        ∫ x, (target.eval x - target.cosine 0) * Real.cos (omega * x)
          ∂normalizedIntervalMeasure| ≤
      target.centeredTargetL2BasisRepresentativeEnvelope *
        (|omega| * (epsilon ^ 2 / 6)) := by
  let C : ℝ := target.centeredTargetL2BasisRepresentativeEnvelope
  have hC : 0 ≤ C := target.centeredTargetL2BasisRepresentativeEnvelope_nonneg
  have hcentered : Continuous fun x : ℝ ↦ target.eval x - target.cosine 0 :=
    target.continuous_eval.sub continuous_const
  have hnear : Integrable (fun x ↦ (target.eval x - target.cosine 0) *
      nearIdentityOuterFeature (Real.pi / 2) omega epsilon x) normalizedIntervalMeasure :=
    integrable_normalized_of_continuous
      (hcentered.mul (continuous_nearIdentityOuterFeature (Real.pi / 2) omega epsilon))
  have hideal : Integrable (fun x ↦ (target.eval x - target.cosine 0) *
      Real.cos (omega * x)) normalizedIntervalMeasure :=
    integrable_normalized_of_continuous (hcentered.mul (by fun_prop))
  rw [← integral_sub hnear hideal]
  rw [show (fun x ↦ (target.eval x - target.cosine 0) *
      nearIdentityOuterFeature (Real.pi / 2) omega epsilon x -
      (target.eval x - target.cosine 0) * Real.cos (omega * x)) =
      fun x ↦ (target.eval x - target.cosine 0) *
        (nearIdentityOuterFeature (Real.pi / 2) omega epsilon x - Real.cos (omega * x)) by
        funext x
        ring]
  apply abs_integral_normalizedIntervalMeasure_le_of_ae_abs_le
  filter_upwards [ae_mem_unitInterval_normalizedIntervalMeasure_centeredFourier] with x hx
  rw [abs_mul]
  apply mul_le_mul
  · simpa [C, centeredTargetL2BasisRepresentative] using
      target.abs_centeredTargetL2BasisRepresentative_le_envelope (1 : Fin 2) x
  · exact abs_nearIdentityOuterFeature_sub_cos_le hepsilon hx
  · exact abs_nonneg _
  · exact hC

/-- Uniform near-identity sine approximation controls its centered target
correlation with the target envelope as multiplier. -/
theorem abs_integral_centeredTarget_mul_nearIdentityOuterFeature_sub_sin_le
    (target : RealTrigPolynomial) {omega epsilon : ℝ} (hepsilon : 0 < epsilon) :
    |(∫ x, (target.eval x - target.cosine 0) * nearIdentityOuterFeature 0 omega epsilon x
          ∂normalizedIntervalMeasure) -
        ∫ x, (target.eval x - target.cosine 0) * Real.sin (omega * x)
          ∂normalizedIntervalMeasure| ≤
      target.centeredTargetL2BasisRepresentativeEnvelope *
        (|omega| * (epsilon ^ 2 / 6)) := by
  let C : ℝ := target.centeredTargetL2BasisRepresentativeEnvelope
  have hC : 0 ≤ C := target.centeredTargetL2BasisRepresentativeEnvelope_nonneg
  have hcentered : Continuous fun x : ℝ ↦ target.eval x - target.cosine 0 :=
    target.continuous_eval.sub continuous_const
  have hnear : Integrable (fun x ↦ (target.eval x - target.cosine 0) *
      nearIdentityOuterFeature 0 omega epsilon x) normalizedIntervalMeasure :=
    integrable_normalized_of_continuous
      (hcentered.mul (continuous_nearIdentityOuterFeature 0 omega epsilon))
  have hideal : Integrable (fun x ↦ (target.eval x - target.cosine 0) *
      Real.sin (omega * x)) normalizedIntervalMeasure :=
    integrable_normalized_of_continuous (hcentered.mul (by fun_prop))
  rw [← integral_sub hnear hideal]
  rw [show (fun x ↦ (target.eval x - target.cosine 0) * nearIdentityOuterFeature 0 omega epsilon x -
      (target.eval x - target.cosine 0) * Real.sin (omega * x)) =
      fun x ↦ (target.eval x - target.cosine 0) *
        (nearIdentityOuterFeature 0 omega epsilon x - Real.sin (omega * x)) by
        funext x
        ring]
  apply abs_integral_normalizedIntervalMeasure_le_of_ae_abs_le
  filter_upwards [ae_mem_unitInterval_normalizedIntervalMeasure_centeredFourier] with x hx
  rw [abs_mul]
  apply mul_le_mul
  · simpa [C, centeredTargetL2BasisRepresentative] using
      target.abs_centeredTargetL2BasisRepresentative_le_envelope (1 : Fin 2) x
  · exact abs_nearIdentityOuterFeature_sub_sin_le hepsilon hx
  · exact abs_nonneg _
  · exact hC

/-- A sufficiently accurate near-identity cosine mode keeps the selected
centered target correlation nonzero. -/
theorem integral_centeredTarget_mul_nearIdentityOuterFeature_cos_ne_zero
    (target : RealTrigPolynomial) (k : Fin target.degree)
    (_hcos : target.cosine k.succ ≠ 0) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (hsmall : target.centeredTargetL2BasisRepresentativeEnvelope *
      (|Real.pi * ((k : ℝ) + 1)| * (epsilon ^ 2 / 6)) <
        |(1 / 2 : ℝ) * target.cosine k.succ|) :
    (∫ x, (target.eval x - target.cosine 0) *
      nearIdentityOuterFeature (Real.pi / 2) (Real.pi * ((k : ℝ) + 1)) epsilon x
        ∂normalizedIntervalMeasure) ≠ 0 := by
  have hbound := target.abs_integral_centeredTarget_mul_nearIdentityOuterFeature_sub_cos_le
    (omega := Real.pi * ((k : ℝ) + 1)) hepsilon
  have hideal := target.normalized_integral_centeredTarget_mul_cos_pi_succ_eq_half_cosine k
  intro hzero
  rw [hzero] at hbound
  simp only [zero_sub, abs_neg] at hbound
  rw [hideal] at hbound
  exact (not_lt_of_ge hbound) hsmall

/-- A sufficiently accurate near-identity sine mode keeps the selected
centered target correlation nonzero. -/
theorem integral_centeredTarget_mul_nearIdentityOuterFeature_sin_ne_zero
    (target : RealTrigPolynomial) (k : Fin target.degree)
    (_hsin : target.sine k ≠ 0) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (hsmall : target.centeredTargetL2BasisRepresentativeEnvelope *
      (|Real.pi * ((k : ℝ) + 1)| * (epsilon ^ 2 / 6)) <
        |(1 / 2 : ℝ) * target.sine k|) :
    (∫ x, (target.eval x - target.cosine 0) *
      nearIdentityOuterFeature 0 (Real.pi * ((k : ℝ) + 1)) epsilon x
        ∂normalizedIntervalMeasure) ≠ 0 := by
  have hbound := target.abs_integral_centeredTarget_mul_nearIdentityOuterFeature_sub_sin_le
    (omega := Real.pi * ((k : ℝ) + 1)) hepsilon
  have hideal := target.normalized_integral_centeredTarget_mul_sin_pi_succ_eq_half_sine k
  intro hzero
  rw [hzero] at hbound
  simp only [zero_sub, abs_neg] at hbound
  rw [hideal] at hbound
  exact (not_lt_of_ge hbound) hsmall

end RealTrigPolynomial

end

end MMNNTrain
