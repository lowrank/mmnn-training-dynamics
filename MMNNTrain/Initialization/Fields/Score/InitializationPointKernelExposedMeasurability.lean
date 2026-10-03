import MMNNTrain.Initialization.Fields.Score.InitializationPointKernelExposedEnvironmentBridge

/-!
# Measurability of the environment-selected point kernel

The exact point-kernel test can be selected jointly measurably from the
exposed common environment and its source argument.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The source test for the random-fixed point score is jointly measurable
in the exposed environment and the source variable. -/
theorem measurable_exposedPointKernel
    {n r : ℕ} (x : ℝ) :
    Measurable (fun ey : ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) × ℝ ↦
      innerKernel (pointKernelExposedFixed ey.1) x ey.2) := by
  have hraw : Measurable (fun e : ((Finset.univ \
      initializationOuterFeatureCoordinates n r : Finset (InitializationCoordinate n r)) → ℝ) ↦
      outerFeatureMatrixReassembly n r e (fun _ ↦ (0, fun _ ↦ 0))) :=
    (measurable_outerFeatureMatrixReassembly n r).comp
      (measurable_id.prodMk measurable_const)
  have hfreq (j : Fin n) : Measurable (fun e : ((Finset.univ \
      initializationOuterFeatureCoordinates n r : Finset (InitializationCoordinate n r)) → ℝ) ↦
      (pointKernelExposedFixed e).innerFrequency j) := by
    exact (measurable_pi_apply (InitializationCoordinate.innerFrequency j)).comp hraw
  have hphase (j : Fin n) : Measurable (fun e : ((Finset.univ \
      initializationOuterFeatureCoordinates n r : Finset (InitializationCoordinate n r)) → ℝ) ↦
      (pointKernelExposedFixed e).innerPhase j) := by
    exact (measurable_pi_apply (InitializationCoordinate.innerPhase j)).comp hraw
  unfold innerKernel innerKernelNumerator innerFeature
  apply measurable_const.mul
  apply measurable_const.add
  apply Finset.measurable_sum
  intro j _
  have ha : Measurable (fun ey : ((Finset.univ \
      initializationOuterFeatureCoordinates n r : Finset (InitializationCoordinate n r)) → ℝ) × ℝ ↦
      Real.sin ((pointKernelExposedFixed ey.1).innerFrequency j * x +
        (pointKernelExposedFixed ey.1).innerPhase j)) :=
    Real.measurable_sin.comp
      (((hfreq j).comp measurable_fst).mul_const x |>.add
        ((hphase j).comp measurable_fst))
  have hb : Measurable (fun ey : ((Finset.univ \
      initializationOuterFeatureCoordinates n r : Finset (InitializationCoordinate n r)) → ℝ) × ℝ ↦
      Real.sin ((pointKernelExposedFixed ey.1).innerFrequency j * ey.2 +
        (pointKernelExposedFixed ey.1).innerPhase j)) :=
    Real.measurable_sin.comp
      ((((hfreq j).comp measurable_fst).mul measurable_snd).add
        ((hphase j).comp measurable_fst))
  exact ha.mul hb

#print axioms measurable_exposedPointKernel

end

end MMNNTrain
