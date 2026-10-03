import MMNNTrain.Initialization.Fields.Score.InitializationEnvironmentDependentFrozenHiddenTaylorConditionalLaw
import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedChordScore
import MMNNTrain.Model.Operators.InnerKernelCompactifiedChord

/-!
The literal compactified inner-kernel section selected by the exposed
outer-weight environment.

Only the uniformly initialized inner frequency and phase fields enter this
section.  This file packages its raw-sample identity, fiberwise continuity,
and joint measurability, so the environment-dependent frozen-candidate law
can be applied to the actual diagonal-aware compactified chart.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The literal compactified chord section read from the exposed fixed block. -/
def outerWeightMatrixEnvironmentCompactifiedChordSection
    (n r : ℕ) (x y : ℝ) (e : OuterWeightMatrixEnvironment n r) : ℝ → ℝ :=
  innerKernelCompactifiedChord
    (fixedParametersOfUniformFixedBlock (r := r)
      (uniformFixedBlockFromOuterWeightMatrixEnvironment n r e)) x y

/-- The environment-selected compactified section is continuous in its source
variable for every fixed exposed environment. -/
theorem continuous_outerWeightMatrixEnvironmentCompactifiedChordSection
    (n r : ℕ) (x y : ℝ) (e : OuterWeightMatrixEnvironment n r) :
    Continuous (outerWeightMatrixEnvironmentCompactifiedChordSection n r x y e) := by
  exact continuous_innerKernelCompactifiedChord_right
    (fixedParametersOfUniformFixedBlock (r := r)
      (uniformFixedBlockFromOuterWeightMatrixEnvironment n r e)) x y

/-- The compactified section has exactly the inner kernel read from the full
decoded fixed parameters at a raw initialization sample. -/
theorem outerWeightMatrixEnvironmentCompactifiedChordSection_apply
    {n r : ℕ} (x y : ℝ) (z : InitializationCoordinate n r → ℝ) :
    outerWeightMatrixEnvironmentCompactifiedChordSection n r x y
      (outerWeightMatrixEnvironmentTuple n r z) =
      innerKernelCompactifiedChord (decodeInitialization z).1 x y := by
  unfold outerWeightMatrixEnvironmentCompactifiedChordSection
  rw [uniformFixedBlockFromOuterWeightMatrixEnvironment_apply]
  funext w
  by_cases hxy : x = y
  · subst y
    rw [innerKernelCompactifiedChord_eq_derivative,
      innerKernelCompactifiedChord_eq_derivative]
    unfold innerKernelLeftDerivative innerFeature fixedParametersOfUniformFixedBlock
      initializationUniformFixedBlock
    simp only [decodeInitialization_innerFrequency, decodeInitialization_innerPhase]
  · rw [innerKernelCompactifiedChord_eq_quotient _ hxy,
      innerKernelCompactifiedChord_eq_quotient _ hxy]
    unfold innerKernel innerKernelNumerator innerFeature fixedParametersOfUniformFixedBlock
      initializationUniformFixedBlock
    simp only [decodeInitialization_innerFrequency, decodeInitialization_innerPhase]

/-- The finite inner feature read from an exposed environment is jointly
measurable in that environment and its source variable. -/
theorem measurable_uncurry_outerWeightMatrixEnvironmentInnerFeature
    (n r : ℕ) (j : Fin n) :
    Measurable (fun ez : OuterWeightMatrixEnvironment n r × ℝ ↦
      innerFeature
        (fixedParametersOfUniformFixedBlock (r := r)
          (uniformFixedBlockFromOuterWeightMatrixEnvironment n r ez.1)) j ez.2) := by
  have hfixed : Measurable (fun ez : OuterWeightMatrixEnvironment n r × ℝ ↦
      uniformFixedBlockFromOuterWeightMatrixEnvironment n r ez.1) :=
    (measurable_uniformFixedBlockFromOuterWeightMatrixEnvironment n r).comp measurable_fst
  have hfrequency : Measurable (fun ez : OuterWeightMatrixEnvironment n r × ℝ ↦
      (uniformFixedBlockFromOuterWeightMatrixEnvironment n r ez.1).1 j) :=
    (measurable_pi_apply j).comp (measurable_fst.comp hfixed)
  have hphase : Measurable (fun ez : OuterWeightMatrixEnvironment n r × ℝ ↦
      (uniformFixedBlockFromOuterWeightMatrixEnvironment n r ez.1).2.1 j) :=
    (measurable_pi_apply j).comp (measurable_fst.comp (measurable_snd.comp hfixed))
  change Measurable (fun ez : OuterWeightMatrixEnvironment n r × ℝ ↦
    Real.sin ((uniformFixedBlockFromOuterWeightMatrixEnvironment n r ez.1).1 j * ez.2 +
      (uniformFixedBlockFromOuterWeightMatrixEnvironment n r ez.1).2.1 j))
  exact Real.continuous_sin.measurable.comp ((hfrequency.mul measurable_snd).add hphase)

/-- The literal compactified section is jointly measurable in the exposed
environment and source variable. -/
theorem measurable_uncurry_outerWeightMatrixEnvironmentCompactifiedChordSection
    (n r : ℕ) (x y : ℝ) :
    Measurable (fun ez : OuterWeightMatrixEnvironment n r × ℝ ↦
      outerWeightMatrixEnvironmentCompactifiedChordSection n r x y ez.1 ez.2) := by
  have hfixed : Measurable (fun ez : OuterWeightMatrixEnvironment n r × ℝ ↦
      uniformFixedBlockFromOuterWeightMatrixEnvironment n r ez.1) :=
    (measurable_uniformFixedBlockFromOuterWeightMatrixEnvironment n r).comp measurable_fst
  have hfrequency (j : Fin n) : Measurable (fun ez :
      OuterWeightMatrixEnvironment n r × ℝ ↦
      (uniformFixedBlockFromOuterWeightMatrixEnvironment n r ez.1).1 j) :=
    (measurable_pi_apply j).comp (measurable_fst.comp hfixed)
  have hphase (j : Fin n) : Measurable (fun ez : OuterWeightMatrixEnvironment n r × ℝ ↦
      (uniformFixedBlockFromOuterWeightMatrixEnvironment n r ez.1).2.1 j) :=
    (measurable_pi_apply j).comp (measurable_fst.comp (measurable_snd.comp hfixed))
  have hfeature (j : Fin n) : Measurable (fun ez : OuterWeightMatrixEnvironment n r × ℝ ↦
      innerFeature
        (fixedParametersOfUniformFixedBlock (r := r)
          (uniformFixedBlockFromOuterWeightMatrixEnvironment n r ez.1)) j ez.2) :=
    measurable_uncurry_outerWeightMatrixEnvironmentInnerFeature n r j
  have hfeatureAt (j : Fin n) (t : ℝ) : Measurable (fun ez :
      OuterWeightMatrixEnvironment n r × ℝ ↦
      innerFeature
        (fixedParametersOfUniformFixedBlock (r := r)
          (uniformFixedBlockFromOuterWeightMatrixEnvironment n r ez.1)) j t) := by
    change Measurable (fun ez : OuterWeightMatrixEnvironment n r × ℝ ↦
      Real.sin ((uniformFixedBlockFromOuterWeightMatrixEnvironment n r ez.1).1 j * t +
        (uniformFixedBlockFromOuterWeightMatrixEnvironment n r ez.1).2.1 j))
    exact Real.continuous_sin.measurable.comp
      ((hfrequency j).mul measurable_const |>.add (hphase j))
  have hkernel (t : ℝ) : Measurable (fun ez : OuterWeightMatrixEnvironment n r × ℝ ↦
      innerKernel
        (fixedParametersOfUniformFixedBlock (r := r)
          (uniformFixedBlockFromOuterWeightMatrixEnvironment n r ez.1)) t ez.2) := by
    unfold innerKernel innerKernelNumerator
    apply Measurable.mul measurable_const
    apply Measurable.add measurable_const
    apply Finset.measurable_sum
    intro j _
    exact (hfeatureAt j t).mul (hfeature j)
  by_cases hxy : x = y
  · subst y
    unfold outerWeightMatrixEnvironmentCompactifiedChordSection
    simp only [innerKernelCompactifiedChord, ↓reduceIte]
    unfold innerKernelLeftDerivative
    apply measurable_const.mul
    apply Finset.measurable_sum
    intro j _
    exact ((hfrequency j).mul
      (Real.continuous_cos.measurable.comp ((hfrequency j).mul measurable_const |>.add
        (hphase j)))).mul (hfeature j)
  · unfold outerWeightMatrixEnvironmentCompactifiedChordSection
    simp only [innerKernelCompactifiedChord, hxy, ↓reduceIte]
    exact (hkernel x).sub (hkernel y) |>.div measurable_const

/-- The same compactified chord section assigned to each coordinate of a
finite selected hidden-score family. -/
def outerWeightMatrixEnvironmentCompactifiedChordSectionFamily
    (n r q : ℕ) (x y : ℝ) :
    OuterWeightMatrixEnvironment n r → Fin q → ℝ → ℝ :=
  fun e _ ↦ outerWeightMatrixEnvironmentCompactifiedChordSection n r x y e

/-- Every coordinate of the selected compactified family is continuous in the
source variable at a fixed exposed environment. -/
theorem continuous_outerWeightMatrixEnvironmentCompactifiedChordSectionFamily
    (n r q : ℕ) (x y : ℝ) (e : OuterWeightMatrixEnvironment n r) (j : Fin q) :
    Continuous (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r q x y e j) := by
  simpa only [outerWeightMatrixEnvironmentCompactifiedChordSectionFamily] using
    continuous_outerWeightMatrixEnvironmentCompactifiedChordSection n r x y e

/-- Every coordinate of the selected compactified family is jointly
measurable in the exposed environment and source variable. -/
theorem measurable_outerWeightMatrixEnvironmentCompactifiedChordSectionFamily
    (n r q : ℕ) (x y : ℝ) (j : Fin q) :
    Measurable (fun ez : OuterWeightMatrixEnvironment n r × ℝ ↦
      outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r q x y ez.1 j ez.2) := by
  simpa only [outerWeightMatrixEnvironmentCompactifiedChordSectionFamily] using
    measurable_uncurry_outerWeightMatrixEnvironmentCompactifiedChordSection n r x y

/-- The environment-selected exact score is exactly the literal
diagonal-aware compactified chord score at every raw sample. -/
theorem initializationEnvironmentDependentActualScore_eq_compactifiedChordScore
    {n r q : ℕ} (target : ℝ → ℝ) (x y : ℝ) (a : Fin q → Fin r)
    (z : InitializationCoordinate n r → ℝ) (j : Fin q) :
    initializationEnvironmentDependentActualHiddenKickScoreFamily n r q target
      (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r q x y) a z j =
      initialHiddenKickCompactifiedChordScore (nonAmplitudeEnvironmentTuple n r z) target
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y (a j) := by
  unfold initializationEnvironmentDependentActualHiddenKickScoreFamily
    outerWeightMatrixEnvironmentCompactifiedChordSectionFamily
  rw [outerWeightMatrixEnvironmentCompactifiedChordSection_apply x y z]
  rfl

/-- For coordinate covectors, the generic environment-selected frozen family
is definitionally the selected candidate used by the deterministic Taylor
comparison. -/
theorem initializationEnvironmentDependentCompactifiedChordCandidate_eq
    {n r M q : ℕ} (target : ℝ → ℝ) (x y : ℝ) (a : Fin q → Fin r)
    (z : InitializationCoordinate n r → ℝ) :
    initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors
      n r M q target
      (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r q x y)
      (initializationCoordinateCovectorFamily a) z =
      initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamily n r M q target
        (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r q x y) a z := by
  rfl

end

end MMNNTrain
