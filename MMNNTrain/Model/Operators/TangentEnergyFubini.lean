import MMNNTrain.Model.Calculus.PopulationTangentEnergy
import Mathlib.MeasureTheory.Integral.Prod

/-!
Fubini's bridge for the MMNN tangent energy.

The normalized source measure is explicitly a scaled interval restriction, so
joint integrability is proved by reducing its product to a scaled Lebesgue
restriction on the compact square.  This avoids introducing a spurious global
finite-measure instance for the normalized measure.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The two-variable scalar integrand underlying the tangent-kernel energy. -/
def residualTangentKernelIntegrand {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) (target : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  residual fixed parameters target p.1 * residual fixed parameters target p.2 *
    tangentKernel fixed parameters p.1 p.2

/-- The MMNN tangent kernel is jointly continuous in its two source points. -/
theorem continuous_tangentKernel_uncurried {n r : ℕ}
    (fixed : FixedParameters n r) (parameters : TrainableParameters n r) :
    Continuous (fun p : ℝ × ℝ => tangentKernel fixed parameters p.1 p.2) := by
  have hOuter (k : Fin n) : Continuous (fun p : ℝ × ℝ =>
      outerFeature fixed parameters k p.1 * outerFeature fixed parameters k p.2) := by
    change Continuous ((fun p : ℝ × ℝ => outerFeature fixed parameters k p.1) *
      fun p => outerFeature fixed parameters k p.2)
    exact ((continuous_outerFeature fixed parameters k).comp continuous_fst).mul
      ((continuous_outerFeature fixed parameters k).comp continuous_snd)
  have hHidden (i : Fin r) : Continuous (fun p : ℝ × ℝ =>
      hiddenTangentCoefficient fixed parameters i p.1 *
        hiddenTangentCoefficient fixed parameters i p.2) := by
    change Continuous ((fun p : ℝ × ℝ => hiddenTangentCoefficient fixed parameters i p.1) *
      fun p => hiddenTangentCoefficient fixed parameters i p.2)
    exact ((continuous_hiddenTangentCoefficient fixed parameters i).comp continuous_fst).mul
      ((continuous_hiddenTangentCoefficient fixed parameters i).comp continuous_snd)
  have hWeight (i : Fin r) (j : Fin n) : Continuous (fun p : ℝ × ℝ =>
      (hiddenTangentCoefficient fixed parameters i p.1 * innerFeature fixed j p.1) *
        (hiddenTangentCoefficient fixed parameters i p.2 * innerFeature fixed j p.2)) := by
    change Continuous
      (((fun p : ℝ × ℝ => hiddenTangentCoefficient fixed parameters i p.1) *
        fun p => innerFeature fixed j p.1) *
        ((fun p => hiddenTangentCoefficient fixed parameters i p.2) *
          fun p => innerFeature fixed j p.2))
    exact (((continuous_hiddenTangentCoefficient fixed parameters i).comp continuous_fst).mul
      ((continuous_innerFeature fixed j).comp continuous_fst)).mul
      (((continuous_hiddenTangentCoefficient fixed parameters i).comp continuous_snd).mul
        ((continuous_innerFeature fixed j).comp continuous_snd))
  change Continuous (fun p : ℝ × ℝ => 1 * 1 +
    (∑ k, outerFeature fixed parameters k p.1 * outerFeature fixed parameters k p.2) +
    (∑ i, hiddenTangentCoefficient fixed parameters i p.1 *
      hiddenTangentCoefficient fixed parameters i p.2) +
    ∑ i, ∑ j, (hiddenTangentCoefficient fixed parameters i p.1 * innerFeature fixed j p.1) *
      (hiddenTangentCoefficient fixed parameters i p.2 * innerFeature fixed j p.2))
  apply Continuous.add
  · apply Continuous.add
    · apply Continuous.add
      · fun_prop
      · exact continuous_finsetSum Finset.univ fun k _ => hOuter k
    · exact continuous_finsetSum Finset.univ fun i _ => hHidden i
  · exact continuous_finsetSum Finset.univ fun i _ =>
      continuous_finsetSum Finset.univ fun j _ => hWeight i j

/-- For a continuous target, the residual--kernel energy integrand is jointly
continuous on the source square. -/
theorem continuous_residualTangentKernelIntegrand {n r : ℕ}
    (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    {target : ℝ → ℝ} (htarget : Continuous target) :
    Continuous (residualTangentKernelIntegrand fixed parameters target) := by
  have hResidualFst : Continuous (fun p : ℝ × ℝ => residual fixed parameters target p.1) := by
    simpa only [Function.comp_def] using
      (continuous_residual fixed parameters htarget).comp continuous_fst
  have hResidualSnd : Continuous (fun p : ℝ × ℝ => residual fixed parameters target p.2) := by
    simpa only [Function.comp_def] using
      (continuous_residual fixed parameters htarget).comp continuous_snd
  exact (hResidualFst.mul hResidualSnd).mul
    (continuous_tangentKernel_uncurried fixed parameters)

/-- The compact source square makes the residual--kernel energy integrable
under the product of the two normalized interval measures. -/
theorem integrable_residualTangentKernelIntegrand {n r : ℕ}
    (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    {target : ℝ → ℝ} (htarget : Continuous target) :
    Integrable (residualTangentKernelIntegrand fixed parameters target)
      (normalizedIntervalMeasure.prod normalizedIntervalMeasure) := by
  rw [normalizedIntervalMeasure, Measure.prod_smul_left, Measure.prod_smul_right,
    Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hCompact : IntegrableOn (residualTangentKernelIntegrand fixed parameters target)
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) (volume : Measure (ℝ × ℝ)) :=
    ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      (continuous_residualTangentKernelIntegrand fixed parameters htarget).continuousOn
  exact (hCompact.smul_measure (by norm_num)).smul_measure (by norm_num)

/-- Fubini turns the iterated tangent energy into the product-measure
quadratic form on the compact normalized square. -/
theorem iterated_residual_tangentKernel_integral_eq_product_integral {n r : ℕ}
    (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    {target : ℝ → ℝ} (htarget : Continuous target) :
    (∫ x, residual fixed parameters target x *
      (∫ y, residual fixed parameters target y * tangentKernel fixed parameters x y
        ∂normalizedIntervalMeasure) ∂normalizedIntervalMeasure) =
      ∫ p, residualTangentKernelIntegrand fixed parameters target p
        ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure) := by
  have hSFinite : SFinite normalizedIntervalMeasure := by
    rw [normalizedIntervalMeasure]
    infer_instance
  symm
  rw [@integral_prod ℝ ℝ ℝ _ _ normalizedIntervalMeasure normalizedIntervalMeasure _ hSFinite _
    hSFinite (residualTangentKernelIntegrand fixed parameters target)
    (integrable_residualTangentKernelIntegrand fixed parameters htarget)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    change (∫ y, residual fixed parameters target x * residual fixed parameters target y *
        tangentKernel fixed parameters x y ∂normalizedIntervalMeasure) =
      residual fixed parameters target x *
        ∫ y, residual fixed parameters target y * tangentKernel fixed parameters x y
          ∂normalizedIntervalMeasure
    rw [show (fun y => residual fixed parameters target x * residual fixed parameters target y *
        tangentKernel fixed parameters x y) =
      fun y => residual fixed parameters target x *
        (residual fixed parameters target y * tangentKernel fixed parameters x y) by
          funext y
          ring]
    rw [integral_const_mul]

/-- The squared norm of the concrete population gradient is the genuine
product-measure tangent-kernel quadratic energy. -/
theorem trainableNormSq_populationGradient_eq_product_tangentKernel_energy {n r : ℕ}
    (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    {target : ℝ → ℝ} (htarget : Continuous target) :
    trainableNormSq (populationGradient fixed parameters target) =
      ∫ p, residualTangentKernelIntegrand fixed parameters target p
        ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure) := by
  rw [trainableNormSq_populationGradient_eq_iterated_tangentKernel_energy
    fixed parameters htarget]
  exact iterated_residual_tangentKernel_integral_eq_product_integral fixed parameters htarget

end

end MMNNTrain
