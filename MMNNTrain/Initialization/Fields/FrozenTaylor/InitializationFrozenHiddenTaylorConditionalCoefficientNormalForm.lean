import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorConditionalAmplitudeFactorization
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorResidualIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
The offset--interaction normal form of a frozen hidden-Taylor coefficient
after conditioning on the non-amplitude initialization environment.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The amplitude-independent offset in one conditional frozen coefficient. -/
def frozenHiddenTaylorConditionalCoefficientOffset (n r M : ℕ)
    (e : NonAmplitudeEnvironment n r) (target v : ℝ → ℝ) (k : Fin n) : ℝ :=
  ∫ x,
    (outerWeightMatrixEnvironmentOutputBias n r
      (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e)) - target x) *
      v x *
      outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) k x ∂
      normalizedIntervalMeasure

/-- The ordered amplitude interaction in one conditional frozen coefficient. -/
def frozenHiddenTaylorConditionalCoefficientInteraction (n r M : ℕ)
    (e : NonAmplitudeEnvironment n r) (v : ℝ → ℝ) (l k : Fin n) : ℝ :=
  ∫ x,
    outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) l x *
      v x *
      outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) k x ∂
      normalizedIntervalMeasure

/-- With continuous deterministic data, a conditional frozen coefficient is
one amplitude coordinate times an offset plus a finite interaction sum. -/
theorem frozenHiddenTaylorConditionalCoefficient_eq_amplitude_mul_offset_add_interaction
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (a : Fin n → ℝ) (M : ℕ)
    {target v : ℝ → ℝ} (htarget : Continuous target) (hv : Continuous v) (k : Fin n) :
    frozenHiddenTaylorConditionalCoefficient n r M e a target v k =
      a k *
        (frozenHiddenTaylorConditionalCoefficientOffset n r M e target v k +
          ∑ l, a l * frozenHiddenTaylorConditionalCoefficientInteraction n r M e v l k) := by
  have hOffset : Integrable (fun x ↦
      (outerWeightMatrixEnvironmentOutputBias n r
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e)) - target x) *
        v x *
        outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M
          (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
          (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) k x)
      normalizedIntervalMeasure := by
    rw [normalizedIntervalMeasure]
    have hContinuous : Continuous (fun x ↦
        (outerWeightMatrixEnvironmentOutputBias n r
          (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e)) - target x) *
          v x *
          outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M
            (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
            (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) k x) :=
      ((continuous_const.sub htarget).mul hv).mul
      (continuous_outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) k)
    exact hContinuous.integrableOn_Icc.smul_measure (by norm_num)
  have hInteraction (l : Fin n) : Integrable (fun x ↦
      outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M
          (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
          (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) l x *
        v x *
        outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M
          (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
          (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) k x)
      normalizedIntervalMeasure := by
    rw [normalizedIntervalMeasure]
    have hContinuous : Continuous (fun x ↦
        outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M
            (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
            (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) l x *
          v x *
          outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M
            (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
            (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) k x) :=
      ((continuous_outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) l).mul hv).mul
      (continuous_outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) k)
    exact hContinuous.integrableOn_Icc.smul_measure (by norm_num)
  have hInteractionScaled (l : Fin n) : Integrable (fun x ↦ a l *
      (outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M
          (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
          (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) l x *
        v x *
        outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M
          (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
          (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) k x))
      normalizedIntervalMeasure :=
    (hInteraction l).const_mul (a l)
  have hInteractionSum : Integrable (fun x ↦ ∑ l, a l *
      (outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M
          (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
          (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) l x *
        v x *
        outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M
          (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
          (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) k x))
      normalizedIntervalMeasure :=
    integrable_finsetSum Finset.univ fun l _ ↦ hInteractionScaled l
  have hPointwise : (fun x ↦ frozenHiddenTaylorAffineResidual n r M e a target x * v x *
      outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) k x) =
      fun x ↦
        (outerWeightMatrixEnvironmentOutputBias n r
          (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e)) - target x) *
          v x *
          outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M
            (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
            (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) k x +
          ∑ l, a l *
            (outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M
                (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
                (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) l x *
              v x *
              outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M
                (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
                (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) k x) := by
    funext x
    unfold frozenHiddenTaylorAffineResidual
    rw [add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
    apply congrArg (fun q : ℝ ↦
      (outerWeightMatrixEnvironmentOutputBias n r
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e)) - target x) *
        v x *
        outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M
          (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
          (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) k x + q)
    apply Finset.sum_congr rfl
    intro l _
    ring
  unfold frozenHiddenTaylorConditionalCoefficient
  rw [hPointwise, integral_add hOffset hInteractionSum,
    integral_finsetSum Finset.univ fun l _ ↦ hInteractionScaled l]
  simp_rw [integral_const_mul]
  rfl

/-- The conditional coefficient energy is the sum of squares of the explicit
degree-two offset--interaction normal form. -/
theorem frozenHiddenTaylorConditionalCoefficientEnergy_eq_sum_sq_normalForm
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (a : Fin n → ℝ) (M : ℕ)
    {target v : ℝ → ℝ} (htarget : Continuous target) (hv : Continuous v) :
    frozenHiddenTaylorConditionalCoefficientEnergy n r M e a target v =
      ∑ k, (a k *
        (frozenHiddenTaylorConditionalCoefficientOffset n r M e target v k +
          ∑ l, a l * frozenHiddenTaylorConditionalCoefficientInteraction n r M e v l k)) ^ 2 := by
  unfold frozenHiddenTaylorConditionalCoefficientEnergy
  apply Finset.sum_congr rfl
  intro k _
  rw [frozenHiddenTaylorConditionalCoefficient_eq_amplitude_mul_offset_add_interaction
    e a M htarget hv]

end

end MMNNTrain
