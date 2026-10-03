import MMNNTrain.Initialization.EntryKick.Fields.InitializationFirstKickScoreComplementDifference
import MMNNTrain.Model.Target.TargetL2Subspace

/-!
Measurability of the amplitude-free initial residual offset.

The strict compactified-score tail needs a condition on the `L²` residual
offset after the non-amplitude environment is exposed.  The offset is simply
the output bias times the constant function minus a fixed continuous target,
so it is a measurable affine `L²` field.  This file records that fact without
introducing a measurable ambient `Lp` random variable for unrelated fields.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- A fixed continuous real target as an element of normalized `L²`. -/
def continuousTargetL2 (target : ℝ → ℝ) (htarget : Continuous target) :
    Lp ℝ 2 normalizedIntervalMeasure :=
  (show MemLp target 2 normalizedIntervalMeasure by
    rw [memLp_two_iff_integrable_sq htarget.aestronglyMeasurable]
    rw [normalizedIntervalMeasure]
    exact (htarget.pow 2).integrableOn_Icc.smul_measure (by norm_num)).toLp target

/-- The continuous-target `L²` representative has its pointwise function as
an almost-everywhere representative. -/
theorem continuousTargetL2_coeFn_ae (target : ℝ → ℝ) (htarget : Continuous target) :
    continuousTargetL2 target htarget =ᵐ[normalizedIntervalMeasure] target :=
  (show MemLp target 2 normalizedIntervalMeasure by
    rw [memLp_two_iff_integrable_sq htarget.aestronglyMeasurable]
    rw [normalizedIntervalMeasure]
    exact (htarget.pow 2).integrableOn_Icc.smul_measure (by norm_num)).coeFn_toLp

/-- The residual offset is exactly the affine output-bias/target `L²`
expression. -/
theorem initialResidualOffsetL2_eq_bias_smul_sub_continuousTargetL2
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (htarget : Continuous target) :
    initialResidualOffsetL2 e target htarget =
      initialOutputBiasFromEnvironment e • RealTrigPolynomial.oneL2 -
        continuousTargetL2 target htarget := by
  apply Lp.ext
  have hone : (RealTrigPolynomial.oneL2 : ℝ → ℝ) =ᵐ[normalizedIntervalMeasure]
      fun _ ↦ (1 : ℝ) :=
    RealTrigPolynomial.one_memLpTwo.coeFn_toLp
  filter_upwards [initialResidualOffsetL2_coeFn_ae e target htarget,
    Lp.coeFn_sub (initialOutputBiasFromEnvironment e • RealTrigPolynomial.oneL2)
      (continuousTargetL2 target htarget),
    Lp.coeFn_smul (initialOutputBiasFromEnvironment e) RealTrigPolynomial.oneL2, hone,
    continuousTargetL2_coeFn_ae target htarget] with x hleft hsub hsmul hone htargetx
  calc
    initialResidualOffsetL2 e target htarget x = initialResidualOffset e target x := hleft
    _ = initialOutputBiasFromEnvironment e - target x := rfl
    _ = (initialOutputBiasFromEnvironment e •
        (RealTrigPolynomial.oneL2 : ℝ → ℝ)) x -
        (continuousTargetL2 target htarget : ℝ → ℝ) x := by
      rw [htargetx]
      change initialOutputBiasFromEnvironment e - target x =
        initialOutputBiasFromEnvironment e *
          (RealTrigPolynomial.oneL2 : ℝ → ℝ) x - target x
      rw [hone]
      ring
    _ = ((initialOutputBiasFromEnvironment e • RealTrigPolynomial.oneL2 :
        Lp ℝ 2 normalizedIntervalMeasure) - continuousTargetL2 target htarget) x := by
      rw [hsub]
      change (initialOutputBiasFromEnvironment e •
          (RealTrigPolynomial.oneL2 : ℝ → ℝ)) x -
          (continuousTargetL2 target htarget : ℝ → ℝ) x =
        (initialOutputBiasFromEnvironment e • RealTrigPolynomial.oneL2 :
          Lp ℝ 2 normalizedIntervalMeasure) x -
          (continuousTargetL2 target htarget : ℝ → ℝ) x
      rw [hsmul]

/-- The norm of the amplitude-free initial residual offset is measurable in
the non-amplitude environment. -/
theorem measurable_initialResidualOffsetL2_norm
    {n r : ℕ} (target : ℝ → ℝ) (htarget : Continuous target) :
    Measurable (fun e : NonAmplitudeEnvironment n r ↦
      ‖initialResidualOffsetL2 e target htarget‖) := by
  rw [show (fun e : NonAmplitudeEnvironment n r ↦
      ‖initialResidualOffsetL2 e target htarget‖) =
      fun e ↦ ‖initialOutputBiasFromEnvironment e • RealTrigPolynomial.oneL2 -
        continuousTargetL2 target htarget‖ by
    funext e
    rw [initialResidualOffsetL2_eq_bias_smul_sub_continuousTargetL2]]
  exact
    (((continuous_id.smul continuous_const).sub continuous_const).norm.measurable.comp
      measurable_initialOutputBiasFromEnvironment)

/-- The affine residual offset is controlled by the absolute output bias and
the fixed target's normalized `L²` norm. -/
theorem norm_initialResidualOffsetL2_le_abs_bias_add_target
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (htarget : Continuous target) :
    ‖initialResidualOffsetL2 e target htarget‖ ≤
      |initialOutputBiasFromEnvironment e| + ‖continuousTargetL2 target htarget‖ := by
  rw [initialResidualOffsetL2_eq_bias_smul_sub_continuousTargetL2]
  calc
    ‖initialOutputBiasFromEnvironment e • RealTrigPolynomial.oneL2 -
        continuousTargetL2 target htarget‖ ≤
        ‖initialOutputBiasFromEnvironment e • RealTrigPolynomial.oneL2‖ +
          ‖continuousTargetL2 target htarget‖ := norm_sub_le _ _
    _ = |initialOutputBiasFromEnvironment e| * ‖RealTrigPolynomial.oneL2‖ +
        ‖continuousTargetL2 target htarget‖ := by
      rw [norm_smul, Real.norm_eq_abs]
    _ ≤ |initialOutputBiasFromEnvironment e| * 1 +
        ‖continuousTargetL2 target htarget‖ :=
      add_le_add
        (mul_le_mul_of_nonneg_left RealTrigPolynomial.norm_oneL2_le_one
          (abs_nonneg _)) le_rfl
    _ = |initialOutputBiasFromEnvironment e| + ‖continuousTargetL2 target htarget‖ := by
      ring

/-- An output-bias cap supplies a uniform residual-offset radius. -/
theorem norm_initialResidualOffsetL2_le_of_abs_bias_le
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (htarget : Continuous target) {B : ℝ}
    (hB : |initialOutputBiasFromEnvironment e| ≤ B) :
    ‖initialResidualOffsetL2 e target htarget‖ ≤
      B + ‖continuousTargetL2 target htarget‖ :=
  (norm_initialResidualOffsetL2_le_abs_bias_add_target e target htarget).trans
    (add_le_add hB le_rfl)

end

end MMNNTrain
