import MMNNTrain.InitializationCompressedSourceGramRidge

/-!
The fixed-test analysis-Gram ridge action may depend on the complete
non-amplitude environment, while its amplitude input remains conditionally
distributed according to the explicit initialized Gaussian law.  This file
only packages that exact measurable conditional kernel; it makes no tail,
covariance-comparison, or dynamical assertion.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The conditional kernel of the measurable analysis-Gram ridge action over
the non-amplitude initialization environment. -/
def initializationSourceShiftedLegendreAnalysisGramRidgeApplyConditionalKernel
    (n r M : ℕ) (mu : ℝ) :
    Kernel (NonAmplitudeEnvironment n r) (Fin n → ℝ) :=
  ((Kernel.id ×ₖ Kernel.const (NonAmplitudeEnvironment n r)
    ((initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
      (initializationStandardizedOutputAmplitudeVector n r))).map
    (fun ex : NonAmplitudeEnvironment n r × (Fin n → ℝ) =>
      sourceShiftedLegendreAnalysisGramRidgeApply (M := M) ex.1 mu ex.2))

/-- Conditional on the complete non-amplitude initialization environment,
the regularized fixed-test analysis action is the pushforward of the
unchanged standardized amplitude law through its measurable ridge map. -/
theorem initialization_sourceShiftedLegendreAnalysisGramRidgeApply_hasCondDistrib
    (n r M : ℕ) (mu : ℝ) :
    HasCondDistrib
      (fun z : InitializationCoordinate n r → ℝ =>
        sourceShiftedLegendreAnalysisGramRidgeApply (M := M)
          (nonAmplitudeEnvironmentTuple n r z) mu
          (initializationStandardizedOutputAmplitudeVector n r z))
      (nonAmplitudeEnvironmentTuple n r)
      (initializationSourceShiftedLegendreAnalysisGramRidgeApplyConditionalKernel n r M mu)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  have hEnvironment : Measurable (nonAmplitudeEnvironmentTuple n r) := by
    unfold nonAmplitudeEnvironmentTuple
    exact measurable_pi_lambda _
      (fun j => measurable_pi_apply (j : InitializationCoordinate n r))
  have hAmplitude : Measurable (initializationOutputAmplitudeVector n r) := by
    unfold initializationOutputAmplitudeVector
    exact measurable_pi_lambda _ (fun k => measurable_pi_apply _)
  have hStandardized : Measurable (initializationStandardizedOutputAmplitudeVector n r) :=
    (initialAmplitudeStandardizationContinuousLinearMap n).continuous.measurable.comp hAmplitude
  have hIndependent :
      IndepFun (initializationStandardizedOutputAmplitudeVector n r)
        (nonAmplitudeEnvironmentTuple n r)
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)) := by
    have h := (initialization_outputAmplitudeVector_indepFun_nonAmplitudeEnvironmentTuple n r).comp
      (initialAmplitudeStandardizationContinuousLinearMap n).continuous.measurable measurable_id
    refine h.congr (Filter.Eventually.of_forall ?_) (Filter.Eventually.of_forall fun _ => rfl)
    intro z
    rfl
  simpa only [initializationSourceShiftedLegendreAnalysisGramRidgeApplyConditionalKernel] using
    (IndepFun.hasCondDistrib_parametric_map
      hIndependent hEnvironment hStandardized
      (fun ex : NonAmplitudeEnvironment n r × (Fin n → ℝ) =>
        sourceShiftedLegendreAnalysisGramRidgeApply (M := M) ex.1 mu ex.2)
      (measurable_uncurry_sourceShiftedLegendreAnalysisGramRidgeApply
        (n := n) (r := r) (M := M) mu))

end

end MMNNTrain
