import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedChordScore
import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedChordSourceL2
import MMNNTrain.Initialization.EntryKick.Output.InitializationFirstKickQuadraticRemainderBound

/-!
The nonlinear amplitude remainder of the exact compactified first-kick score.

The compactified kernel chart has a sharper unit envelope than a raw point
kernel.  This module records the resulting deterministic `ℓ¹` bound, while
keeping the exact degree-two amplitude term separate from the source-linear
Gaussian functional.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The degree-two amplitude part of the compactified first-kick score. -/
def initialHiddenKickCompactifiedChordQuadraticRemainder {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (fixed : FixedParameters n r) (x y : ℝ) (i : Fin r)
    (a : Fin n → ℝ) : ℝ :=
  initialHiddenKickQuadraticRemainder e (innerKernelCompactifiedChord fixed x y) i a

private theorem abs_initialOuterFeatureFromEnvironment_le_one_for_compactifiedRemainder
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (k : Fin n) (z : ℝ) :
    |initialOuterFeatureFromEnvironment e k z| ≤ 1 := by
  unfold initialOuterFeatureFromEnvironment
  exact Real.abs_sin_le_one _

private theorem abs_initialHiddenResponseFeature_le_outerWeight_for_compactifiedRemainder
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (l : Fin n) (i : Fin r) (z : ℝ) :
    |initialHiddenResponseFeature e l i z| ≤ |initialOuterWeightFromEnvironment e l i| := by
  unfold initialHiddenResponseFeature
  rw [abs_mul]
  calc
    |Real.cos (initialOuterPhaseFromEnvironment e l z)| *
        |initialOuterWeightFromEnvironment e l i| ≤
        1 * |initialOuterWeightFromEnvironment e l i| :=
      mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)
    _ = |initialOuterWeightFromEnvironment e l i| := by ring

/-- Under the unit-frequency event, every compactified-chord quadratic score
coefficient is bounded by the magnitude of its hidden-response row weight. -/
theorem abs_initialHiddenKickScoreQuadraticCoefficient_innerKernelCompactifiedChord_le
    {n r : ℕ} (hn : 0 < n) (e : NonAmplitudeEnvironment n r) (fixed : FixedParameters n r)
    (x y : ℝ) (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1) (i : Fin r) (k l : Fin n) :
    |initialHiddenKickScoreQuadraticCoefficient e (innerKernelCompactifiedChord fixed x y) i k l| ≤
      |initialOuterWeightFromEnvironment e l i| := by
  unfold initialHiddenKickScoreQuadraticCoefficient
  apply abs_integral_normalizedIntervalMeasure_le_of_abs_le
  intro z
  simp only [abs_mul]
  calc
    |initialOuterFeatureFromEnvironment e k z| * |initialHiddenResponseFeature e l i z| *
        |innerKernelCompactifiedChord fixed x y z| =
        |initialOuterFeatureFromEnvironment e k z| *
          (|initialHiddenResponseFeature e l i z| * |innerKernelCompactifiedChord fixed x y z|) := by
      ring
    _ ≤ 1 *
        (|initialHiddenResponseFeature e l i z| * |innerKernelCompactifiedChord fixed x y z|) :=
      mul_le_mul_of_nonneg_right
        (abs_initialOuterFeatureFromEnvironment_le_one_for_compactifiedRemainder e k z)
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ ≤ 1 *
        (|initialOuterWeightFromEnvironment e l i| * |innerKernelCompactifiedChord fixed x y z|) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right
          (abs_initialHiddenResponseFeature_le_outerWeight_for_compactifiedRemainder e l i z)
          (abs_nonneg _))
        (by norm_num)
    _ ≤ 1 * (|initialOuterWeightFromEnvironment e l i| * 1) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (abs_innerKernelCompactifiedChord_le_one fixed hn hfrequency x y z) (abs_nonneg _))
        (by norm_num)
    _ = |initialOuterWeightFromEnvironment e l i| := by ring

/-- The exact compactified-chord quadratic remainder has a one-times weighted
`ℓ¹` bound in the physical initialized amplitudes. -/
theorem abs_initialHiddenKickCompactifiedChordQuadraticRemainder_le
    {n r : ℕ} (hn : 0 < n) (e : NonAmplitudeEnvironment n r) (fixed : FixedParameters n r)
    (x y : ℝ) (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1) (i : Fin r) (a : Fin n → ℝ) :
    |initialHiddenKickCompactifiedChordQuadraticRemainder e fixed x y i a| ≤
      (∑ k, |a k|) * ∑ l, |a l| * |initialOuterWeightFromEnvironment e l i| := by
  unfold initialHiddenKickCompactifiedChordQuadraticRemainder initialHiddenKickQuadraticRemainder
  have hterm (k l : Fin n) :
      |a k| * |a l| *
          |initialHiddenKickScoreQuadraticCoefficient e (innerKernelCompactifiedChord fixed x y) i k l| ≤
        |a k| * |a l| * |initialOuterWeightFromEnvironment e l i| := by
    exact mul_le_mul_of_nonneg_left
      (abs_initialHiddenKickScoreQuadraticCoefficient_innerKernelCompactifiedChord_le
        hn e fixed x y hfrequency i k l)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hfactor :
      (∑ k, ∑ l, |a k| * |a l| * |initialOuterWeightFromEnvironment e l i|) =
        (∑ k, |a k|) * ∑ l, |a l| * |initialOuterWeightFromEnvironment e l i| := by
    calc
      (∑ k, ∑ l, |a k| * |a l| * |initialOuterWeightFromEnvironment e l i|) =
          ∑ k, |a k| * ∑ l, |a l| * |initialOuterWeightFromEnvironment e l i| := by
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro l _
        ring
      _ = (∑ k, |a k|) * ∑ l, |a l| * |initialOuterWeightFromEnvironment e l i| := by
        rw [Finset.sum_mul]
  calc
    |∑ k, ∑ l, a k * a l * initialHiddenKickScoreQuadraticCoefficient e
        (innerKernelCompactifiedChord fixed x y) i k l| ≤
        ∑ k, |∑ l, a k * a l * initialHiddenKickScoreQuadraticCoefficient e
          (innerKernelCompactifiedChord fixed x y) i k l| :=
      Finset.abs_sum_le_sum_abs _ Finset.univ
    _ ≤ ∑ k, ∑ l, |a k * a l * initialHiddenKickScoreQuadraticCoefficient e
        (innerKernelCompactifiedChord fixed x y) i k l| := by
      apply Finset.sum_le_sum
      intro k _
      exact Finset.abs_sum_le_sum_abs _ Finset.univ
    _ = ∑ k, ∑ l, |a k| * |a l| *
        |initialHiddenKickScoreQuadraticCoefficient e (innerKernelCompactifiedChord fixed x y) i k l| := by
      simp only [abs_mul]
    _ ≤ ∑ k, ∑ l, |a k| * |a l| * |initialOuterWeightFromEnvironment e l i| := by
      apply Finset.sum_le_sum
      intro k _
      apply Finset.sum_le_sum
      intro l _
      exact hterm k l
    _ = _ := hfactor

/-- The exact compactified first-kick score is its source-linear functional
plus the displayed quadratic amplitude remainder.  In particular this theorem
does not identify the complete score with a Gaussian random variable. -/
theorem initialHiddenKickCompactifiedChordScore_eq_sourceLinear_add_remainder
    {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (a : Fin n → ℝ) (fixed : FixedParameters n r) (x y : ℝ) (i : Fin r)
    (htarget : Continuous target) :
    initialHiddenKickCompactifiedChordScore e target a fixed x y i =
      sourceAmplitudeHiddenResponseSectionPostcompose i
        (initialHiddenKickResidualWeightedCompactifiedChordSectionL2 e target fixed x y htarget)
        (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
          ((EuclideanSpace.equiv (Fin n) ℝ).symm (Real.sqrt (n : ℝ) • a))) +
        initialHiddenKickCompactifiedChordQuadraticRemainder e fixed x y i a := by
  unfold initialHiddenKickCompactifiedChordScore
    initialHiddenKickCompactifiedChordQuadraticRemainder
  rw [initialHiddenKickScore_eq_amplitude_linear_add_quadratic_of_continuous e target a
      (innerKernelCompactifiedChord fixed x y) i htarget
      (continuous_innerKernelCompactifiedChord_right fixed x y)]
  rw [← sourceAmplitudeResidualWeightedCompactifiedChordSection_standardized_apply_eq_linear_score
    hn e target a fixed x y i htarget]
  rfl

end

end MMNNTrain
