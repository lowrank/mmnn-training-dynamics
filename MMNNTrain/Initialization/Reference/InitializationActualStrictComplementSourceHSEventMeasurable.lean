import MMNNTrain.Initialization.Reference.InitializationActualStrictComplementSourceGlobalTail
import MMNNTrain.Initialization.SourceOutput.InitializationSourceHilbertJointMeasurability
import Mathlib.Analysis.Normed.Lp.PiLp

/-!
Measurability of the strict-complement source Hilbert--Schmidt event.  The
strict-complement matrix is measurable in the exposed environment, and the
joint source-field theorem turns each of its finitely many basis images into
a measurable Hilbert-field column.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

private theorem measurable_sourceActualCompressionStrictHighComplement_basisFun
    {n r M : ℕ} (tau : ℝ) (k : Fin n) :
    Measurable (fun e : NonAmplitudeEnvironment n r ↦
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        (sourceActualCompressionStrictHighComplementMatrix (M := M) e tau)
        (EuclideanSpace.basisFun (Fin n) ℝ k)) := by
  change Measurable ((fun ex : NonAmplitudeEnvironment n r ×
      InitialAmplitudeEuclideanSpace n ↦
      (sourceActualCompressionStrictProjectedAmplitudePair ex.1 M tau ex.2).snd) ∘
    fun e ↦ (e, EuclideanSpace.basisFun (Fin n) ℝ k))
  exact (measurable_sourceActualCompressionStrictProjectedAmplitudePair n r M tau).snd.comp
    (measurable_id.prodMk measurable_const)

private theorem measurable_sourceInitialAmplitudeL2HilbertEuclidean_strictComplement_basisFun
    {n r M : ℕ} (tau : ℝ) (k : Fin n) :
    Measurable (fun e : NonAmplitudeEnvironment n r ↦
      sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
          (sourceActualCompressionStrictHighComplementMatrix (M := M) e tau)
          (EuclideanSpace.basisFun (Fin n) ℝ k))) := by
  change Measurable ((fun eu : NonAmplitudeEnvironment n r ×
      InitialAmplitudeEuclideanSpace n ↦
      sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap eu.1 eu.2) ∘
    fun e ↦ (e, Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
      (sourceActualCompressionStrictHighComplementMatrix (M := M) e tau)
      (EuclideanSpace.basisFun (Fin n) ℝ k)))
  exact measurable_uncurry_sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap.comp
    (measurable_id.prodMk
      (measurable_sourceActualCompressionStrictHighComplement_basisFun
        (n := n) (r := r) (M := M) tau k))

private theorem measurable_euclideanBasisHilbertSchmidtNorm_sourceInitialAmplitude_strictComplement
    {n r M : ℕ} (tau : ℝ) :
    Measurable (fun e : NonAmplitudeEnvironment n r ↦
      euclideanBasisHilbertSchmidtNorm
        ((sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e).comp
          (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
            (sourceActualCompressionStrictHighComplementMatrix (M := M) e tau)))) := by
  unfold euclideanBasisHilbertSchmidtNorm
  apply continuous_norm.measurable.comp
  apply (PiLp.continuous_toLp (2 : ℝ≥0∞)
    (fun _ : Fin n ↦ InitialAmplitudeL2HilbertField r)).measurable.comp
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
