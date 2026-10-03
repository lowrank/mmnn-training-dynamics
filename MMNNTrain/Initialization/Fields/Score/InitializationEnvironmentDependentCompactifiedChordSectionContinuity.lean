import MMNNTrain.Initialization.Fields.Score.InitializationEnvironmentDependentCompactifiedChordSection
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightEnvironmentHiddenTaylorContinuity

/-!
Joint continuity of the compactified chord section in its finite environment
and source coordinate.
-/

namespace MMNNTrain

noncomputable section

private theorem continuous_uncurry_uniformFixedBlock_innerKernelCompactifiedChord
    (n r : ℕ) (x y : ℝ) :
    Continuous (fun ut : UniformFixedBlock n × ℝ ↦
      innerKernelCompactifiedChord
        (fixedParametersOfUniformFixedBlock (r := r) ut.1) x y ut.2) := by
  have hfrequency (j : Fin n) : Continuous (fun ut : UniformFixedBlock n × ℝ ↦
      ut.1.1 j) :=
    (continuous_apply j).comp continuous_fst.fst
  have hphase (j : Fin n) : Continuous (fun ut : UniformFixedBlock n × ℝ ↦
      ut.1.2.1 j) :=
    (continuous_apply j).comp continuous_fst.snd.fst
  have hfeature (t : ℝ) (j : Fin n) : Continuous (fun ut : UniformFixedBlock n × ℝ ↦
      innerFeature (fixedParametersOfUniformFixedBlock (r := r) ut.1) j t) := by
    change Continuous (fun ut : UniformFixedBlock n × ℝ ↦
      Real.sin (ut.1.1 j * t + ut.1.2.1 j))
    exact Real.continuous_sin.comp ((hfrequency j).mul continuous_const |>.add (hphase j))
  have hfeatureVar (j : Fin n) : Continuous (fun ut : UniformFixedBlock n × ℝ ↦
      innerFeature (fixedParametersOfUniformFixedBlock (r := r) ut.1) j ut.2) := by
    change Continuous (fun ut : UniformFixedBlock n × ℝ ↦
      Real.sin (ut.1.1 j * ut.2 + ut.1.2.1 j))
    exact Real.continuous_sin.comp ((hfrequency j).mul continuous_snd |>.add (hphase j))
  have hkernel (t : ℝ) : Continuous (fun ut : UniformFixedBlock n × ℝ ↦
      innerKernel (fixedParametersOfUniformFixedBlock (r := r) ut.1) t ut.2) := by
    unfold innerKernel innerKernelNumerator
    refine continuous_const.mul (continuous_const.add ?_)
    apply continuous_finsetSum
    intro j _
    exact (hfeature t j).mul (hfeatureVar j)
  by_cases hxy : x = y
  · subst y
    simp only [innerKernelCompactifiedChord, ↓reduceIte]
    unfold innerKernelLeftDerivative
    refine continuous_const.mul ?_
    apply continuous_finsetSum
    intro j _
    exact ((hfrequency j).mul
      (Real.continuous_cos.comp ((hfrequency j).mul continuous_const |>.add (hphase j)))).mul
      (hfeatureVar j)
  · simp only [innerKernelCompactifiedChord, hxy, ↓reduceIte]
    exact ((hkernel x).sub (hkernel y)).div continuous_const
      (fun _ ↦ sub_ne_zero.mpr hxy)

/-- The compactified chord section is jointly continuous in the exposed
environment and its source coordinate. -/
theorem continuous_uncurry_outerWeightMatrixEnvironmentCompactifiedChordSection
    (n r : ℕ) (x y : ℝ) :
    Continuous (fun ez : OuterWeightMatrixEnvironment n r × ℝ ↦
      outerWeightMatrixEnvironmentCompactifiedChordSection n r x y ez.1 ez.2) := by
  unfold outerWeightMatrixEnvironmentCompactifiedChordSection
  let g : OuterWeightMatrixEnvironment n r × ℝ → UniformFixedBlock n × ℝ :=
    fun ez ↦ (uniformFixedBlockFromOuterWeightMatrixEnvironment n r ez.1, ez.2)
  have hg : Continuous g :=
    ((continuous_uniformFixedBlockFromOuterWeightMatrixEnvironment n r).comp continuous_fst).prodMk
      continuous_snd
  change Continuous ((fun ut : UniformFixedBlock n × ℝ ↦
    innerKernelCompactifiedChord
      (fixedParametersOfUniformFixedBlock (r := r) ut.1) x y ut.2) ∘ g)
  exact (continuous_uncurry_uniformFixedBlock_innerKernelCompactifiedChord n r x y).comp hg

end

end MMNNTrain
