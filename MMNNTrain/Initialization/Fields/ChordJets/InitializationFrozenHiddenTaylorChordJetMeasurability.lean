import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetCoefficientEnergy

/-!
# Measurability of the environment-selected compactified chord endpoint jet

The derivative components are compact-interval averages of finite
trigonometric expressions in the exposed environment coordinates.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

private theorem continuous_intervalAverage_environment {n r : ℕ}
    (F : (OuterWeightMatrixEnvironment n r × ℝ) → ℝ → ℝ)
    (hF : Continuous (fun p : (OuterWeightMatrixEnvironment n r × ℝ) × ℝ ↦
      F p.1 p.2)) :
    Continuous (fun ez : OuterWeightMatrixEnvironment n r × ℝ ↦
      ∫ t in (0 : ℝ)..1, F ez t) := by
  have hcontinuous : Continuous (fun ez : OuterWeightMatrixEnvironment n r × ℝ ↦
      ∫ t in Set.Icc (0 : ℝ) 1, F ez t ∂volume) :=
    continuous_parametric_integral_of_continuous hF isCompact_Icc
  convert hcontinuous using 1
  funext ez
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    ← integral_Icc_eq_integral_Ioc]

private theorem measurable_weighted_secondDerivative {n r : ℕ}
    (a b : ℝ) (w : ℝ → ℝ) (hw : Continuous w) :
    Measurable (fun ez : OuterWeightMatrixEnvironment n r × ℝ ↦
      ∫ t in (0 : ℝ)..1, w t * innerKernelLeftSecondDerivative
        (fixedParametersOfUniformFixedBlock (r := r)
          (uniformFixedBlockFromOuterWeightMatrixEnvironment n r ez.1))
        (a + t * (b - a)) ez.2) := by
  apply Continuous.measurable
  apply continuous_intervalAverage_environment
  dsimp [innerKernelLeftSecondDerivative, innerFeature,
    fixedParametersOfUniformFixedBlock,
    uniformFixedBlockFromOuterWeightMatrixEnvironment]
  fun_prop

private theorem measurable_weighted_thirdDerivative {n r : ℕ}
    (a b : ℝ) (w : ℝ → ℝ) (hw : Continuous w) :
    Measurable (fun ez : OuterWeightMatrixEnvironment n r × ℝ ↦
      ∫ t in (0 : ℝ)..1, w t * innerKernelLeftThirdDerivative
        (fixedParametersOfUniformFixedBlock (r := r)
          (uniformFixedBlockFromOuterWeightMatrixEnvironment n r ez.1))
        (a + t * (b - a)) ez.2) := by
  apply Continuous.measurable
  apply continuous_intervalAverage_environment
  dsimp [innerKernelLeftThirdDerivative, innerFeature,
    fixedParametersOfUniformFixedBlock,
    uniformFixedBlockFromOuterWeightMatrixEnvironment]
  fun_prop

private theorem measurable_weighted_fourthDerivative {n r : ℕ}
    (a b : ℝ) (w : ℝ → ℝ) (hw : Continuous w) :
    Measurable (fun ez : OuterWeightMatrixEnvironment n r × ℝ ↦
      ∫ t in (0 : ℝ)..1, w t * innerKernelLeftFourthDerivative
        (fixedParametersOfUniformFixedBlock (r := r)
          (uniformFixedBlockFromOuterWeightMatrixEnvironment n r ez.1))
        (a + t * (b - a)) ez.2) := by
  apply Continuous.measurable
  apply continuous_intervalAverage_environment
  dsimp [innerKernelLeftFourthDerivative, innerFeature,
    fixedParametersOfUniformFixedBlock,
    uniformFixedBlockFromOuterWeightMatrixEnvironment]
  fun_prop

/-- Every component of the actual environment-selected endpoint jet is jointly
measurable in the exposed environment and the source variable. -/
theorem measurable_uncurry_outerWeightMatrixEnvironmentCompactifiedChordEndpointJetTest
    (n r : ℕ) (x y : ℝ) (j : Fin 10) :
    Measurable (fun ez : OuterWeightMatrixEnvironment n r × ℝ ↦
      outerWeightMatrixEnvironmentCompactifiedChordEndpointJetTest n r x y ez.1 j ez.2) := by
  fin_cases j
  · simpa [outerWeightMatrixEnvironmentCompactifiedChordEndpointJetTest,
      innerKernelCompactifiedChordEndpointJetTest,
      outerWeightMatrixEnvironmentCompactifiedChordSection] using
      measurable_uncurry_outerWeightMatrixEnvironmentCompactifiedChordSection n r x y
  · simpa [outerWeightMatrixEnvironmentCompactifiedChordEndpointJetTest,
      innerKernelCompactifiedChordEndpointJetTest] using
      (measurable_weighted_secondDerivative (n := n) (r := r) y x
        (fun t ↦ t) continuous_id)
  · simpa [outerWeightMatrixEnvironmentCompactifiedChordEndpointJetTest,
      innerKernelCompactifiedChordEndpointJetTest] using
      (measurable_weighted_secondDerivative (n := n) (r := r) x y
        (fun t ↦ t) continuous_id)
  · simpa [outerWeightMatrixEnvironmentCompactifiedChordEndpointJetTest,
      innerKernelCompactifiedChordEndpointJetTest] using
      (measurable_weighted_thirdDerivative (n := n) (r := r) y x
        (fun t ↦ t ^ 2) (continuous_id.pow 2))
  · simpa [outerWeightMatrixEnvironmentCompactifiedChordEndpointJetTest,
      innerKernelCompactifiedChordEndpointJetTest] using
      (measurable_weighted_thirdDerivative (n := n) (r := r) y x
        (fun t ↦ t * (1 - t)) (continuous_id.mul (continuous_const.sub continuous_id)))
  · simpa [outerWeightMatrixEnvironmentCompactifiedChordEndpointJetTest,
      innerKernelCompactifiedChordEndpointJetTest] using
      (measurable_weighted_thirdDerivative (n := n) (r := r) x y
        (fun t ↦ t ^ 2) (continuous_id.pow 2))
  · simpa [outerWeightMatrixEnvironmentCompactifiedChordEndpointJetTest,
      innerKernelCompactifiedChordEndpointJetTest] using
      (measurable_weighted_fourthDerivative (n := n) (r := r) y x
        (fun t ↦ t ^ 3) (continuous_id.pow 3))
  · simpa [outerWeightMatrixEnvironmentCompactifiedChordEndpointJetTest,
      innerKernelCompactifiedChordEndpointJetTest] using
      (measurable_weighted_fourthDerivative (n := n) (r := r) y x
        (fun t ↦ t ^ 2 * (1 - t))
        ((continuous_id.pow 2).mul (continuous_const.sub continuous_id)))
  · simpa [outerWeightMatrixEnvironmentCompactifiedChordEndpointJetTest,
      innerKernelCompactifiedChordEndpointJetTest] using
      (measurable_weighted_fourthDerivative (n := n) (r := r) y x
        (fun t ↦ t * (1 - t) ^ 2)
        (continuous_id.mul ((continuous_const.sub continuous_id).pow 2)))
  · simpa [outerWeightMatrixEnvironmentCompactifiedChordEndpointJetTest,
      innerKernelCompactifiedChordEndpointJetTest] using
      (measurable_weighted_fourthDerivative (n := n) (r := r) x y
        (fun t ↦ t ^ 3) (continuous_id.pow 3))

#print axioms measurable_uncurry_outerWeightMatrixEnvironmentCompactifiedChordEndpointJetTest

/-- The environment-selected jet test attached to a flattened
output-coordinate/derivative index. -/
def outerWeightMatrixEnvironmentCompactifiedChordNormalJetSection
    (n r : ℕ) (x y : ℝ) (e : OuterWeightMatrixEnvironment n r)
    (p : Fin (r * 10)) : ℝ → ℝ :=
  outerWeightMatrixEnvironmentCompactifiedChordEndpointJetTest n r x y e
    (finProdFinEquiv.symm p).2

/-- The flattened ten-derivative normal-response field is measurable in the
exposed environment, phase matrix, and conditionally Gaussian normal matrix. -/
theorem measurable_outerWeightMatrixEnvironmentCompactifiedChordNormalJetFamily
    (n r M : ℕ) (target : ℝ → ℝ) (htarget : Continuous target) (x y : ℝ) :
    Measurable (outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricNormalFamily
      n r M (r * 10) target
      (outerWeightMatrixEnvironmentCompactifiedChordNormalJetSection n r x y)
      (outerWeightNormalJetCoordinateCovectors r 10)) := by
  apply measurable_outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricNormalFamily
    n r M (r * 10) _ htarget
  intro p
  exact measurable_uncurry_outerWeightMatrixEnvironmentCompactifiedChordEndpointJetTest
    n r x y (finProdFinEquiv.symm p).2

#print axioms measurable_outerWeightMatrixEnvironmentCompactifiedChordNormalJetFamily

/-- The literal flattened chord-jet normal response has the established
conditional Gaussian law after environment and phase exposure. -/
theorem initializationOuterWeightMatrixEnvironmentCompactifiedChordNormalJet_hasCondDistrib
    (n r M : ℕ) (target : ℝ → ℝ) (htarget : Continuous target) (x y : ℝ) :
    HasCondDistrib
      (fun z ↦ outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricNormalFamily
        n r M (r * 10) target
        (outerWeightMatrixEnvironmentCompactifiedChordNormalJetSection n r x y)
        (outerWeightNormalJetCoordinateCovectors r 10)
        ((outerWeightMatrixEnvironmentTuple n r z,
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r M z).fst),
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r M z).snd))
      (fun z ↦
        (outerWeightMatrixEnvironmentTuple n r z,
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r M z).fst))
      ((initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M) ⊗ₖ
        Kernel.deterministic
          (outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorParametricNormalFamily
            n r M (r * 10) target
            (outerWeightMatrixEnvironmentCompactifiedChordNormalJetSection n r x y)
            (outerWeightNormalJetCoordinateCovectors r 10))
          (measurable_outerWeightMatrixEnvironmentCompactifiedChordNormalJetFamily
            n r M target htarget x y)).snd
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) := by
  exact initializationEnvironmentDependentFrozenHiddenTaylorParametricNormalFamily_hasCondDistrib
    n r M (r * 10)
    (outerWeightMatrixEnvironmentCompactifiedChordNormalJetSection n r x y)
    htarget
    (fun p ↦ measurable_uncurry_outerWeightMatrixEnvironmentCompactifiedChordEndpointJetTest
      n r x y (finProdFinEquiv.symm p).2)
    (outerWeightNormalJetCoordinateCovectors r 10)

#print axioms initializationOuterWeightMatrixEnvironmentCompactifiedChordNormalJet_hasCondDistrib

end

end MMNNTrain
