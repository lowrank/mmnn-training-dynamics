import MMNNTrain.InitializationTrigonometricFiveTests
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
A fixed five-test determinant certificate for injective source operators.

Infinite-dimensional singular values are not needed: an injective operator
maps the existing orthonormal five-test family to a linearly independent
family, whose Gram determinant is strictly positive.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The Gram matrix of the images of the fixed trigonometric five-test
family under a source `L²` endomorphism. -/
def sourceOperatorTrigonometricFiveImageGram
    (T : Lp ℝ 2 normalizedIntervalMeasure →L[ℝ]
      Lp ℝ 2 normalizedIntervalMeasure) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.gram ℝ (fun i ↦ T (trigonometricFiveTests i))

/-- Injectivity of a source operator makes its fixed five-image Gram matrix
positive definite. -/
theorem sourceOperatorTrigonometricFiveImageGram_posDef
    (T : Lp ℝ 2 normalizedIntervalMeasure →L[ℝ]
      Lp ℝ 2 normalizedIntervalMeasure)
    (hT : Function.Injective T) :
    Matrix.PosDef (sourceOperatorTrigonometricFiveImageGram T) := by
  apply Matrix.posDef_gram_of_linearIndependent
  apply orthonormal_trigonometricFiveTests.linearIndependent.map' T.toLinearMap
  exact LinearMap.ker_eq_bot.mpr hT

/-- Consequently, every injective source operator has a strictly positive
fixed five-image Gram determinant. -/
theorem sourceOperatorTrigonometricFiveImageGram_det_pos
    (T : Lp ℝ 2 normalizedIntervalMeasure →L[ℝ]
      Lp ℝ 2 normalizedIntervalMeasure)
    (hT : Function.Injective T) :
    0 < (sourceOperatorTrigonometricFiveImageGram T).det :=
  (sourceOperatorTrigonometricFiveImageGram_posDef T hT).det_pos

/-- Operator-norm continuity gives entrywise continuity of the fixed
five-image Gram matrix. -/
theorem continuous_sourceOperatorTrigonometricFiveImageGram
    {P : Type*} [TopologicalSpace P]
    (T : P → Lp ℝ 2 normalizedIntervalMeasure →L[ℝ]
      Lp ℝ 2 normalizedIntervalMeasure)
    (hT : Continuous T) :
    Continuous (fun p ↦ sourceOperatorTrigonometricFiveImageGram (T p)) := by
  apply continuous_matrix
  intro i j
  exact (hT.clm_apply continuous_const).inner (hT.clm_apply continuous_const)

/-- A continuous family of injective source operators has one positive
five-image Gram determinant floor on every compact parameter set. -/
theorem exists_pos_uniform_sourceOperatorTrigonometricFiveImageGram_det_lower
    {P : Type*} [TopologicalSpace P] (s : Set P) (hs : IsCompact s)
    (T : P → Lp ℝ 2 normalizedIntervalMeasure →L[ℝ]
      Lp ℝ 2 normalizedIntervalMeasure)
    (hT : Continuous T) (hinj : ∀ p ∈ s, Function.Injective (T p)) :
    ∃ d : ℝ, 0 < d ∧ ∀ p ∈ s,
      d ≤ (sourceOperatorTrigonometricFiveImageGram (T p)).det := by
  apply hs.exists_forall_le'
    (Continuous.matrix_det (continuous_sourceOperatorTrigonometricFiveImageGram T hT)).continuousOn
  intro p hp
  exact sourceOperatorTrigonometricFiveImageGram_det_pos (T p) (hinj p hp)

end

end MMNNTrain
