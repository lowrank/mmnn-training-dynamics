import MMNNTrain.Initialization.Covariance.InitializationTrigonometricFiveFiniteMargin
import Mathlib.Topology.Instances.Matrix

/-!
The measurable row-Gram determinant of the trigonometric five-test analysis.

This supplies a concrete measurable candidate environment event for the
remaining finite margin problem.  No determinant-to-singular-value lower
bound is asserted here.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- The finite row Gram matrix of the trigonometric `5 × n` output-analysis
matrix. -/
def sourceTrigonometricFiveOutputAnalysisRowGram {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j ↦ ∑ k, sourceTrigonometricFiveAnalysisCoefficient e i k *
    sourceTrigonometricFiveAnalysisCoefficient e j k

/-- Every row-Gram entry is measurable in the exposed environment. -/
theorem measurable_sourceTrigonometricFiveOutputAnalysisRowGram_apply
    {n r : ℕ} (i j : Fin 5) :
    Measurable (fun e : NonAmplitudeEnvironment n r ↦
      sourceTrigonometricFiveOutputAnalysisRowGram e i j) := by
  unfold sourceTrigonometricFiveOutputAnalysisRowGram
  apply Finset.measurable_sum
  intro k _
  exact (measurable_sourceTrigonometricFiveAnalysisCoefficient i k).mul
    (measurable_sourceTrigonometricFiveAnalysisCoefficient j k)

/-- The determinant of the finite trigonometric row-Gram matrix is measurable
in the non-amplitude environment. -/
theorem measurable_sourceTrigonometricFiveOutputAnalysisRowGram_det
    {n r : ℕ} :
    Measurable (fun e : NonAmplitudeEnvironment n r ↦
      (sourceTrigonometricFiveOutputAnalysisRowGram e).det) := by
  simp_rw [Matrix.det_apply']
  apply Finset.measurable_sum
  intro σ _
  exact measurable_const.mul <|
    Finset.measurable_prod _ fun i _ ↦
      measurable_sourceTrigonometricFiveOutputAnalysisRowGram_apply (σ i) i

/-- A concrete determinant-threshold candidate for the trigonometric
five-dimensional margin event. -/
def sourceTrigonometricFiveOutputAnalysisRowGramDetEvent {n r : ℕ}
    (δ : ℝ) : Set (NonAmplitudeEnvironment n r) :=
  {e | δ ≤ (sourceTrigonometricFiveOutputAnalysisRowGram e).det}

/-- Every fixed determinant threshold event for the finite trigonometric
row-Gram is measurable. -/
theorem measurableSet_sourceTrigonometricFiveOutputAnalysisRowGramDetEvent
    {n r : ℕ} (δ : ℝ) :
    MeasurableSet (sourceTrigonometricFiveOutputAnalysisRowGramDetEvent
      (n := n) (r := r) δ) := by
  unfold sourceTrigonometricFiveOutputAnalysisRowGramDetEvent
  exact measurableSet_le measurable_const
    measurable_sourceTrigonometricFiveOutputAnalysisRowGram_det

end RealTrigPolynomial

end

end MMNNTrain
