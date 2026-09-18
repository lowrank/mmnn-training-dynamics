import MMNNTrain.InitializationActualStrictComplementSourceGlobalTail
import MMNNTrain.InitializationSourceHilbertJointMeasurability

/-!
Measurability of the strict-complement source Hilbert--Schmidt event.  The
strict-complement matrix is measurable in the exposed environment, and the
joint source-field theorem turns each of its finitely many basis images into
a measurable Hilbert-field column.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

private theorem measurable_sourceInitialAmplitudeL2HilbertEuclidean_strictComplement_basisFun
    {n r M : ℕ} (tau : ℝ) (k : Fin n) :
    Measurable (fun e : NonAmplitudeEnvironment n r ↦
      sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
        (Matrix.toEuclideanCLM
          (sourceActualCompressionStrictHighComplementMatrix (M := M) e tau)
          (EuclideanSpace.basisFun (Fin n) ℝ k))) := by
  have hcomplement : Measurable (fun e : NonAmplitudeEnvironment n r ↦
      Matrix.toEuclideanCLM
        (sourceActualCompressionStrictHighComplementMatrix (M := M) e tau)
        (EuclideanSpace.basisFun (Fin n) ℝ k)) :=
    Matrix.continuous_uncurry_toEuclideanCLM.measurable.comp
      ((measurable_sourceActualCompressionStrictHighComplementMatrix
        (n := n) (r := r) (M := M) tau).prodMk measurable_const)
  exact measurable_uncurry_sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap.comp
    (measurable_id.prodMk hcomplement)

private theorem measurable_euclideanBasisHilbertSchmidtNorm_sourceInitialAmplitude_strictComplement
    {n r M : ℕ} (tau : ℝ) :
    Measurable (fun e : NonAmplitudeEnvironment n r ↦
      euclideanBasisHilbertSchmidtNorm
        ((sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e).comp
          (Matrix.toEuclideanCLM
            (sourceActualCompressionStrictHighComplementMatrix (M := M) e tau)))) := by
  unfold euclideanBasisHilbertSchmidtNorm
  apply continuous_norm.measurable.comp
  apply PiLp.continuous_toLp.measurable.comp
  refine measurable_pi_lambda _ ?_
  intro k
  simpa only [ContinuousLinearMap.comp_apply] using
    measurable_sourceInitialAmplitudeL2HilbertEuclidean_strictComplement_basisFun
      (n := n) (r := r) (M := M) tau k

/-- The environment-level Hilbert--Schmidt source condition for the actual
strict complement is measurable. -/
theorem measurableSet_initializationActualStrictComplementSourceHSEvent
    (n r M : ℕ) (tau rho : ℝ) :
    MeasurableSet (initializationActualStrictComplementSourceHSEvent n r M tau rho) := by
  unfold initializationActualStrictComplementSourceHSEvent
  exact measurableSet_le
    (measurable_euclideanBasisHilbertSchmidtNorm_sourceInitialAmplitude_strictComplement
      (n := n) (r := r) (M := M) tau)
    measurable_const

end

end MMNNTrain
