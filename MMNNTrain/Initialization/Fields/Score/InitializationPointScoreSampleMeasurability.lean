import MMNNTrain.Initialization.Fields.Score.InitializationPointKernelExposedMeasurability
import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenResponseL2Fields
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Measurability of the literal initialized point score

The source test in the point score depends on the same initialized sample as
the residual and response.  Keeping the source variable explicit makes the
whole integrand jointly measurable before taking its normalized integral.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The point-kernel test selected by the initialized fixed parameters is
jointly measurable in the raw sample and source variable. -/
theorem measurable_initializationPointKernel_joint {n r : ℕ} (x : ℝ) :
    Measurable (fun zy : (InitializationCoordinate n r → ℝ) × ℝ ↦
      innerKernel (decodeInitialization zy.1).1 x zy.2) := by
  have he : Measurable (outerFeatureMatrixEnvironmentTuple n r) := by
    unfold outerFeatureMatrixEnvironmentTuple
    exact measurable_pi_lambda _ fun j ↦
      measurable_pi_apply (j : InitializationCoordinate n r)
  have h := (measurable_exposedPointKernel (n := n) (r := r) x).comp
    ((he.comp measurable_fst).prodMk measurable_snd)
  convert h using 1
  funext zy
  exact (innerKernel_decoded_eq_pointKernelExposedFixed zy.1 x zy.2)

/-- Every coordinate of the exact random-fixed point score is measurable
under the literal initialization law. -/
theorem measurable_initializationHiddenKickPointScore
    {n r : ℕ} (target : ℝ → ℝ) (htarget : Measurable target)
    (x : ℝ) (i : Fin r) :
    Measurable (fun z : InitializationCoordinate n r → ℝ ↦
      initialHiddenKickPointScore (nonAmplitudeEnvironmentTuple n r z) target
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x i) := by
  let _ : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  have he : Measurable (nonAmplitudeEnvironmentTuple n r) := by
    unfold nonAmplitudeEnvironmentTuple
    exact measurable_pi_lambda _ fun j ↦
      measurable_pi_apply (j : InitializationCoordinate n r)
  have ha : Measurable (initializationOutputAmplitudeVector n r) := by
    change Measurable (fun z : InitializationCoordinate n r → ℝ ↦
      fun k ↦ z (.outputAmplitude k))
    exact measurable_pi_lambda _ fun k ↦ measurable_pi_apply _
  have hsource : Measurable (fun zy : (InitializationCoordinate n r → ℝ) × ℝ ↦
      initialResidualOffset (nonAmplitudeEnvironmentTuple n r zy.1) target zy.2) := by
    unfold initialResidualOffset
    exact (measurable_initialOutputBiasFromEnvironment.comp
      (he.comp measurable_fst)).sub (htarget.comp measurable_snd)
  have houtput : Measurable (fun zy : (InitializationCoordinate n r → ℝ) × ℝ ↦
      initialOutputAmplitudeLinearMap (nonAmplitudeEnvironmentTuple n r zy.1) zy.2
        (initializationOutputAmplitudeVector n r zy.1)) := by
    change Measurable (fun zy : (InitializationCoordinate n r → ℝ) × ℝ ↦
      ∑ k, initializationOutputAmplitudeVector n r zy.1 k *
        initialOuterFeatureFromEnvironment (nonAmplitudeEnvironmentTuple n r zy.1) k zy.2)
    apply Finset.measurable_sum
    intro k _
    have hf : Measurable (fun zy : (InitializationCoordinate n r → ℝ) × ℝ ↦
        initialOuterFeatureFromEnvironment (nonAmplitudeEnvironmentTuple n r zy.1) k zy.2) := by
      simpa only [Function.comp_def] using
        (measurable_uncurry_initialOuterFeatureFromEnvironment k).comp
          ((he.comp measurable_fst).prodMk measurable_snd)
    exact (((measurable_pi_apply k).comp ha).comp measurable_fst).mul hf
  have hresponse : Measurable (fun zy : (InitializationCoordinate n r → ℝ) × ℝ ↦
      initialHiddenResponseLinearMap (nonAmplitudeEnvironmentTuple n r zy.1) i zy.2
        (initializationOutputAmplitudeVector n r zy.1)) := by
    have hsum : Measurable (fun zy : (InitializationCoordinate n r → ℝ) × ℝ ↦
        ∑ k, initializationOutputAmplitudeVector n r zy.1 k *
          initialHiddenResponseFeature (nonAmplitudeEnvironmentTuple n r zy.1) k i zy.2) := by
      apply Finset.measurable_sum
      intro k _
      have hf : Measurable (fun zy : (InitializationCoordinate n r → ℝ) × ℝ ↦
          initialHiddenResponseFeature (nonAmplitudeEnvironmentTuple n r zy.1) k i zy.2) := by
        simpa only [Function.comp_def] using
          (measurable_uncurry_initialHiddenResponseFeature k i).comp
            ((he.comp measurable_fst).prodMk measurable_snd)
      exact (((measurable_pi_apply k).comp ha).comp measurable_fst).mul hf
    convert hsum using 1
    funext zy
    simp only [initialHiddenResponseLinearMap, initialHiddenResponseFeature, mul_assoc]
    rfl
  have hintegrand : Measurable (fun zy : (InitializationCoordinate n r → ℝ) × ℝ ↦
      (initialResidualOffset (nonAmplitudeEnvironmentTuple n r zy.1) target zy.2 +
        initialOutputAmplitudeLinearMap (nonAmplitudeEnvironmentTuple n r zy.1) zy.2
          (initializationOutputAmplitudeVector n r zy.1)) *
        initialHiddenResponseLinearMap (nonAmplitudeEnvironmentTuple n r zy.1) i zy.2
          (initializationOutputAmplitudeVector n r zy.1) *
        innerKernel (decodeInitialization zy.1).1 x zy.2) :=
    ((hsource.add houtput).mul hresponse).mul
      (measurable_initializationPointKernel_joint x)
  change Measurable (fun z : InitializationCoordinate n r → ℝ ↦
    ∫ y, (initialResidualOffset (nonAmplitudeEnvironmentTuple n r z) target y +
      initialOutputAmplitudeLinearMap (nonAmplitudeEnvironmentTuple n r z) y
        (initializationOutputAmplitudeVector n r z)) *
      initialHiddenResponseLinearMap (nonAmplitudeEnvironmentTuple n r z) i y
        (initializationOutputAmplitudeVector n r z) *
      innerKernel (decodeInitialization z).1 x y ∂normalizedIntervalMeasure)
  exact hintegrand.stronglyMeasurable.integral_prod_right'.measurable

#print axioms measurable_initializationHiddenKickPointScore

/-- The exact finite-grid point-score event retains the random inner kernel
from the same initialization sample. -/
def initializationActualPointScoreFiniteGridLowerEvent {n r m : ℕ}
    (target : ℝ → ℝ) (grid : Fin m → ℝ) (q : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  {z | ∀ j, q < ∑ i, (initialHiddenKickPointScore
    (nonAmplitudeEnvironmentTuple n r z) target
    (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 (grid j) i) ^ 2}

/-- The literal random-fixed finite-grid lower event is measurable. -/
theorem measurableSet_initializationActualPointScoreFiniteGridLowerEvent
    {n r m : ℕ} (target : ℝ → ℝ) (htarget : Measurable target)
    (grid : Fin m → ℝ) (q : ℝ) :
    MeasurableSet (initializationActualPointScoreFiniteGridLowerEvent
      (n := n) (r := r) target grid q) := by
  have hj (j : Fin m) : MeasurableSet
      {z : InitializationCoordinate n r → ℝ | q < ∑ i,
        (initialHiddenKickPointScore (nonAmplitudeEnvironmentTuple n r z) target
          (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
          (grid j) i) ^ 2} := by
    apply measurableSet_lt measurable_const
    apply Finset.measurable_sum
    intro i _
    exact (measurable_initializationHiddenKickPointScore target htarget (grid j) i).pow_const 2
  simpa only [initializationActualPointScoreFiniteGridLowerEvent, Set.iInter_ofPred] using
    (MeasurableSet.iInter hj)

#print axioms measurableSet_initializationActualPointScoreFiniteGridLowerEvent

end

end MMNNTrain
