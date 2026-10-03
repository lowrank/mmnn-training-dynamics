import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorWeightedCosineEnergy
import MMNNTrain.Initialization.Fields.Score.InitializationEnvironmentDependentCompactifiedChordSection
import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedChordFullMesh

/-!
# Frozen residual section perturbation in source `L²`

The frozen residual is the common factor of two section-valued fields. A
uniform multiplier difference therefore costs the `L²` norm of the residual,
not a pointwise residual cap. This is the deterministic Lipschitz mechanism
used by the manuscript's Gaussian chart argument.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- Replacing the multiplier in a frozen residual section costs at most its
uniform difference times the `L²` norm of the unmultiplied residual. -/
theorem norm_sub_frozenResidualSectionL2_le_mul_residualL2
    {n r M : ℕ} (e : OuterWeightMatrixEnvironment n r)
    (A : Fin n → Fin r → ℝ) (target v w : ℝ → ℝ)
    (htarget : Continuous target) (hv : Continuous v) (hw : Continuous w)
    {delta : ℝ} (hdiff : ∀ x, |v x - w x| ≤ delta) :
    ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2
        n r M e A target v htarget hv -
      outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2
        n r M e A target w htarget hw‖ ≤
      delta * ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2
        n r M e A target (fun _ ↦ 1) htarget continuous_const‖ := by
  let fv := outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2
    n r M e A target v htarget hv
  let fw := outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2
    n r M e A target w htarget hw
  let fone := outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2
    n r M e A target (fun _ ↦ 1) htarget continuous_const
  change ‖fv - fw‖ ≤ delta * ‖fone‖
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub fv fw,
    outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2_coeFn_ae
      n r M e A target v htarget hv,
    outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2_coeFn_ae
      n r M e A target w htarget hw,
    outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2_coeFn_ae
      n r M e A target (fun _ ↦ 1) htarget continuous_const]
      with x hsub hvx hwx honex
  rw [hsub]
  dsimp only [fv, fw, fone]
  rw [Pi.sub_apply]
  rw [hvx, hwx, honex]
  simp only [outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSection,
    mul_one, Real.norm_eq_abs]
  rw [← mul_sub, abs_mul]
  simpa only [mul_comm] using
    mul_le_mul_of_nonneg_left (hdiff x)
      (abs_nonneg (outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual n r M e A target x))

/-- On the literal compactified chord chart, the frozen residual section is
Lipschitz with constant equal to the unmultiplied residual's `L²` norm. -/
theorem norm_sub_frozenResidualCompactifiedChordSectionL2_le
    {n r M : ℕ} (hn : 0 < n) (e : OuterWeightMatrixEnvironment n r)
    (A : Fin n → Fin r → ℝ) (target : ℝ → ℝ) (htarget : Continuous target)
    (hfrequency : ∀ j,
      |(fixedParametersOfUniformFixedBlock (r := r)
        (uniformFixedBlockFromOuterWeightMatrixEnvironment n r e)).innerFrequency j| ≤ 1)
    (x y x' y' : ℝ) :
    ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2 n r M e A target
        (outerWeightMatrixEnvironmentCompactifiedChordSection n r x y e) htarget
        (continuous_outerWeightMatrixEnvironmentCompactifiedChordSection n r x y e) -
      outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2 n r M e A target
        (outerWeightMatrixEnvironmentCompactifiedChordSection n r x' y' e) htarget
        (continuous_outerWeightMatrixEnvironmentCompactifiedChordSection n r x' y' e)‖ ≤
      (|x - x'| + |y - y'|) *
        ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2 n r M e A target
          (fun _ ↦ 1) htarget continuous_const‖ := by
  let fixed := fixedParametersOfUniformFixedBlock (r := r)
    (uniformFixedBlockFromOuterWeightMatrixEnvironment n r e)
  apply norm_sub_frozenResidualSectionL2_le_mul_residualL2 e A target _ _ htarget
    (continuous_outerWeightMatrixEnvironmentCompactifiedChordSection n r x y e)
    (continuous_outerWeightMatrixEnvironmentCompactifiedChordSection n r x' y' e)
  intro z
  change |innerKernelCompactifiedChord fixed x y z -
    innerKernelCompactifiedChord fixed x' y' z| ≤ |x - x'| + |y - y'|
  exact abs_innerKernelCompactifiedChord_sub_le_of_abs_innerFrequency_le_one fixed hn
    x y x' y' z hfrequency

end

end MMNNTrain
