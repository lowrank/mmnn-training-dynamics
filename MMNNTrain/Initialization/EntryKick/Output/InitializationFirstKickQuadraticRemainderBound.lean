import MMNNTrain.Initialization.EntryKick.Output.InitializationFirstKickLinearSourceBridge
import MMNNTrain.Model.Target.NormalizedIntegralBounds

/-!
Deterministic amplitude bounds for the quadratic first-kick score remainder.

These estimates use only pointwise sine/cosine bounds and the normalized
inner-kernel envelope.  In particular, they neither treat the exact score as
Gaussian nor provide a lower anti-concentration bound.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The explicit degree-two amplitude remainder from the exact score polynomial. -/
def initialHiddenKickQuadraticRemainder {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (v : ℝ → ℝ) (i : Fin r) (a : Fin n → ℝ) : ℝ :=
  ∑ k, ∑ l, a k * a l * initialHiddenKickScoreQuadraticCoefficient e v i k l

private theorem abs_initialOuterFeatureFromEnvironment_le_one {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (k : Fin n) (x : ℝ) :
    |initialOuterFeatureFromEnvironment e k x| ≤ 1 := by
  unfold initialOuterFeatureFromEnvironment
  exact Real.abs_sin_le_one _

private theorem abs_initialHiddenResponseFeature_le_outerWeight {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (l : Fin n) (i : Fin r) (x : ℝ) :
    |initialHiddenResponseFeature e l i x| ≤ |initialOuterWeightFromEnvironment e l i| := by
  unfold initialHiddenResponseFeature
  rw [abs_mul]
  calc
    |Real.cos (initialOuterPhaseFromEnvironment e l x)| *
        |initialOuterWeightFromEnvironment e l i| ≤
        1 * |initialOuterWeightFromEnvironment e l i| :=
      mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)
    _ = |initialOuterWeightFromEnvironment e l i| := by ring

/-- At positive width, each point-score quadratic coefficient is bounded by
twice the magnitude of its hidden-response row weight. -/
theorem abs_initialHiddenKickScoreQuadraticCoefficient_innerKernel_le
    {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (fixed : FixedParameters n r) (x : ℝ) (i : Fin r) (k l : Fin n) :
    |initialHiddenKickScoreQuadraticCoefficient e (innerKernel fixed x) i k l| ≤
      2 * |initialOuterWeightFromEnvironment e l i| := by
  unfold initialHiddenKickScoreQuadraticCoefficient
  apply abs_integral_normalizedIntervalMeasure_le_of_abs_le
  intro y
  simp only [abs_mul]
  calc
    |initialOuterFeatureFromEnvironment e k y| *
        |initialHiddenResponseFeature e l i y| * |innerKernel fixed x y| =
        |initialOuterFeatureFromEnvironment e k y| *
          (|initialHiddenResponseFeature e l i y| * |innerKernel fixed x y|) := by ring
    _ ≤ 1 * (|initialHiddenResponseFeature e l i y| * |innerKernel fixed x y|) :=
      mul_le_mul_of_nonneg_right (abs_initialOuterFeatureFromEnvironment_le_one e k y)
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ ≤ 1 * (|initialOuterWeightFromEnvironment e l i| * |innerKernel fixed x y|) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (abs_initialHiddenResponseFeature_le_outerWeight e l i y)
          (abs_nonneg _))
        (by norm_num)
    _ ≤ 1 * (|initialOuterWeightFromEnvironment e l i| * 2) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (abs_innerKernel_le_two fixed (Nat.pos_of_ne_zero hn) x y) (abs_nonneg _))
        (by norm_num)
    _ = 2 * |initialOuterWeightFromEnvironment e l i| := by ring

/-- The exact quadratic remainder of a point score has an explicit weighted
`ℓ¹` bound in the physical initialized amplitudes. -/
theorem abs_initialHiddenKickQuadraticRemainder_innerKernel_le
    {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (fixed : FixedParameters n r) (x : ℝ) (i : Fin r) (a : Fin n → ℝ) :
    |initialHiddenKickQuadraticRemainder e (innerKernel fixed x) i a| ≤
      2 * (∑ k, |a k|) * ∑ l, |a l| * |initialOuterWeightFromEnvironment e l i| := by
  unfold initialHiddenKickQuadraticRemainder
  have hterm (k l : Fin n) :
      |a k| * |a l| *
          |initialHiddenKickScoreQuadraticCoefficient e (innerKernel fixed x) i k l| ≤
        |a k| * |a l| * (2 * |initialOuterWeightFromEnvironment e l i|) := by
    exact mul_le_mul_of_nonneg_left
      (abs_initialHiddenKickScoreQuadraticCoefficient_innerKernel_le hn e fixed x i k l)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hfactor :
      (∑ k, ∑ l, |a k| * |a l| * (2 * |initialOuterWeightFromEnvironment e l i|)) =
        2 * (∑ k, |a k|) * ∑ l, |a l| * |initialOuterWeightFromEnvironment e l i| := by
    calc
      (∑ k, ∑ l, |a k| * |a l| * (2 * |initialOuterWeightFromEnvironment e l i|)) =
          ∑ k, |a k| * ∑ l, 2 * (|a l| * |initialOuterWeightFromEnvironment e l i|) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro l _
        ring
      _ = (∑ k, |a k|) * ∑ l, 2 * (|a l| * |initialOuterWeightFromEnvironment e l i|) := by
        rw [Finset.sum_mul]
      _ = 2 * (∑ k, |a k|) * ∑ l, |a l| * |initialOuterWeightFromEnvironment e l i| := by
        have hinner :
            (∑ l, 2 * (|a l| * |initialOuterWeightFromEnvironment e l i|)) =
              2 * ∑ l, |a l| * |initialOuterWeightFromEnvironment e l i| := by
          rw [Finset.mul_sum]
        rw [hinner]
        ring
  calc
    |∑ k, ∑ l, a k * a l * initialHiddenKickScoreQuadraticCoefficient e
        (innerKernel fixed x) i k l| ≤
        ∑ k, |∑ l, a k * a l * initialHiddenKickScoreQuadraticCoefficient e
          (innerKernel fixed x) i k l| :=
      Finset.abs_sum_le_sum_abs _ Finset.univ
    _ ≤ ∑ k, ∑ l, |a k * a l * initialHiddenKickScoreQuadraticCoefficient e
        (innerKernel fixed x) i k l| := by
      apply Finset.sum_le_sum
      intro k _
      exact Finset.abs_sum_le_sum_abs _ Finset.univ
    _ = ∑ k, ∑ l, |a k| * |a l| *
        |initialHiddenKickScoreQuadraticCoefficient e (innerKernel fixed x) i k l| := by
      simp only [abs_mul]
    _ ≤ ∑ k, ∑ l, |a k| * |a l| * (2 * |initialOuterWeightFromEnvironment e l i|) := by
      apply Finset.sum_le_sum
      intro k _
      apply Finset.sum_le_sum
      intro l _
      exact hterm k l
    _ = _ := hfactor

/-- The difference of two point quadratic remainders has the corresponding
four-times weighted `ℓ¹` bound. -/
theorem abs_initialHiddenKickQuadraticRemainder_innerKernel_sub_le
    {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (fixed : FixedParameters n r) (x y : ℝ) (i : Fin r) (a : Fin n → ℝ) :
    |initialHiddenKickQuadraticRemainder e (innerKernel fixed x) i a -
        initialHiddenKickQuadraticRemainder e (innerKernel fixed y) i a| ≤
      4 * (∑ k, |a k|) * ∑ l, |a l| * |initialOuterWeightFromEnvironment e l i| := by
  calc
    |initialHiddenKickQuadraticRemainder e (innerKernel fixed x) i a -
        initialHiddenKickQuadraticRemainder e (innerKernel fixed y) i a| ≤
        |initialHiddenKickQuadraticRemainder e (innerKernel fixed x) i a| +
          |initialHiddenKickQuadraticRemainder e (innerKernel fixed y) i a| :=
      by simpa using (abs_sub_le
        (initialHiddenKickQuadraticRemainder e (innerKernel fixed x) i a) 0
        (initialHiddenKickQuadraticRemainder e (innerKernel fixed y) i a))
    _ ≤ 2 * (∑ k, |a k|) * ∑ l, |a l| * |initialOuterWeightFromEnvironment e l i| +
        2 * (∑ k, |a k|) * ∑ l, |a l| * |initialOuterWeightFromEnvironment e l i| :=
      add_le_add
        (abs_initialHiddenKickQuadraticRemainder_innerKernel_le hn e fixed x i a)
        (abs_initialHiddenKickQuadraticRemainder_innerKernel_le hn e fixed y i a)
    _ = _ := by ring

/-- The exact point score is its source-linear response plus the bounded
quadratic remainder defined in this module. -/
theorem initialHiddenKickPointScore_eq_sourceLinear_add_remainder
    {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (a : Fin n → ℝ) (fixed : FixedParameters n r) (x : ℝ) (i : Fin r)
    (htarget : Continuous target) :
    initialHiddenKickPointScore e target a fixed x i =
      sourceAmplitudeHiddenResponseSectionPostcompose i
        (initialHiddenKickResidualWeightedPointSectionL2 e target fixed x htarget)
        (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
          ((EuclideanSpace.equiv (Fin n) ℝ).symm (Real.sqrt (n : ℝ) • a))) +
        initialHiddenKickQuadraticRemainder e (innerKernel fixed x) i a := by
  simpa only [initialHiddenKickQuadraticRemainder] using
    initialHiddenKickPointScore_eq_sourceLinear_add_quadratic hn e target a fixed x i htarget

/-- The exact two-point chord score is its source-linear response plus the
difference of the corresponding quadratic remainders. -/
theorem initialHiddenKickChordScore_eq_sourceLinear_add_remainderDifference
    {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (a : Fin n → ℝ) (fixed : FixedParameters n r) (x y : ℝ) (i : Fin r)
    (htarget : Continuous target) :
    initialHiddenKickChordScore e target a fixed x y i =
      sourceAmplitudeHiddenResponseSectionPostcompose i
        (initialHiddenKickResidualWeightedChordSectionL2 e target fixed x y htarget)
        (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
          ((EuclideanSpace.equiv (Fin n) ℝ).symm (Real.sqrt (n : ℝ) • a))) +
        (initialHiddenKickQuadraticRemainder e (innerKernel fixed x) i a -
          initialHiddenKickQuadraticRemainder e (innerKernel fixed y) i a) := by
  simpa only [initialHiddenKickQuadraticRemainder] using
    initialHiddenKickChordScore_eq_sourceLinear_add_quadraticDifference hn e target a fixed x y i
      htarget

end

end MMNNTrain
