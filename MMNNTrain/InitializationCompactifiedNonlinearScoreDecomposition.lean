import MMNNTrain.InitializationCompactifiedChordQuadraticRemainder
import MMNNTrain.InitializationCompactifiedChordScore
import MMNNTrain.InitializationFirstKickLinearSourceBridge

/-!
The exact nonlinear compactified first-kick score decomposition.

The physical point-score chart is divided by its chord length off the
diagonal and uses the genuine derivative of the full point score on the
diagonal.  This file identifies that chart with its compactified source-linear
functional plus the corresponding compactified quadratic remainder.  The
latter is itself the divided difference of the point quadratic remainder,
where the diagonal is the explicit derivative-kernel value.  No comparison,
concentration, or shell hypothesis is introduced here.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The degree-two amplitude remainder in one physical point-score section. -/
def initialHiddenKickPointQuadraticRemainder {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (fixed : FixedParameters n r) (x : ℝ) (i : Fin r) (a : Fin n → ℝ) : ℝ :=
  initialHiddenKickQuadraticRemainder e (innerKernel fixed x) i a

/-- The compactified divided-difference chart for the point quadratic
remainder.  At the diagonal it uses the literal derivative kernel, so no
singular quotient is present. -/
def initialHiddenKickPointQuadraticRemainderDividedDifference {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (fixed : FixedParameters n r)
    (x y : ℝ) (i : Fin r) (a : Fin n → ℝ) : ℝ :=
  if x = y then
    initialHiddenKickQuadraticRemainder e (innerKernelLeftDerivative fixed x) i a
  else
    (initialHiddenKickPointQuadraticRemainder e fixed x i a -
      initialHiddenKickPointQuadraticRemainder e fixed y i a) / (x - y)

/-- On the diagonal, the compactified quadratic remainder is exactly its
derivative-kernel value. -/
theorem initialHiddenKickCompactifiedChordQuadraticRemainder_diagonal
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (fixed : FixedParameters n r)
    (x : ℝ) (i : Fin r) (a : Fin n → ℝ) :
    initialHiddenKickCompactifiedChordQuadraticRemainder e fixed x x i a =
      initialHiddenKickQuadraticRemainder e (innerKernelLeftDerivative fixed x) i a := by
  unfold initialHiddenKickCompactifiedChordQuadraticRemainder
  apply congrArg (fun v ↦ initialHiddenKickQuadraticRemainder e v i a)
  funext z
  exact innerKernelCompactifiedChord_eq_derivative fixed x z

/-- The displayed quadratic divided-difference chart uses precisely that
derivative-kernel value on its diagonal. -/
theorem initialHiddenKickPointQuadraticRemainderDividedDifference_diagonal
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (fixed : FixedParameters n r)
    (x : ℝ) (i : Fin r) (a : Fin n → ℝ) :
    initialHiddenKickPointQuadraticRemainderDividedDifference e fixed x x i a =
      initialHiddenKickQuadraticRemainder e (innerKernelLeftDerivative fixed x) i a := by
  simp only [initialHiddenKickPointQuadraticRemainderDividedDifference, ↓reduceIte]

/-- Away from the diagonal, the quadratic chart is the literal quotient of
the two physical point quadratic remainders. -/
theorem initialHiddenKickPointQuadraticRemainderDividedDifference_eq_quotient
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (fixed : FixedParameters n r)
    {x y : ℝ} (hxy : x ≠ y) (i : Fin r) (a : Fin n → ℝ) :
    initialHiddenKickPointQuadraticRemainderDividedDifference e fixed x y i a =
      (initialHiddenKickPointQuadraticRemainder e fixed x i a -
        initialHiddenKickPointQuadraticRemainder e fixed y i a) / (x - y) := by
  simp only [initialHiddenKickPointQuadraticRemainderDividedDifference, if_neg hxy]

private theorem initialHiddenKickScoreQuadraticCoefficient_compactified_eq_quotient
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (fixed : FixedParameters n r)
    {x y : ℝ} (hxy : x ≠ y) (i : Fin r) (k l : Fin n) :
    initialHiddenKickScoreQuadraticCoefficient e (innerKernelCompactifiedChord fixed x y) i k l =
      (initialHiddenKickScoreQuadraticCoefficient e (innerKernel fixed x) i k l -
        initialHiddenKickScoreQuadraticCoefficient e (innerKernel fixed y) i k l) / (x - y) := by
  have hx : Integrable (fun z ↦
      initialOuterFeatureFromEnvironment e k z * initialHiddenResponseFeature e l i z *
        innerKernel fixed x z) normalizedIntervalMeasure :=
    integrable_initialHiddenKickScoreQuadraticCoefficient_integrand e (innerKernel fixed x) i k l
      (continuous_innerKernel_right fixed x)
  have hy : Integrable (fun z ↦
      initialOuterFeatureFromEnvironment e k z * initialHiddenResponseFeature e l i z *
        innerKernel fixed y z) normalizedIntervalMeasure :=
    integrable_initialHiddenKickScoreQuadraticCoefficient_integrand e (innerKernel fixed y) i k l
      (continuous_innerKernel_right fixed y)
  unfold initialHiddenKickScoreQuadraticCoefficient
  have hsection :
      (fun z ↦ initialOuterFeatureFromEnvironment e k z * initialHiddenResponseFeature e l i z *
        innerKernelCompactifiedChord fixed x y z) =
      fun z ↦
        (initialOuterFeatureFromEnvironment e k z * initialHiddenResponseFeature e l i z *
            innerKernel fixed x z -
          initialOuterFeatureFromEnvironment e k z * initialHiddenResponseFeature e l i z *
            innerKernel fixed y z) / (x - y) := by
    funext z
    rw [innerKernelCompactifiedChord_eq_quotient fixed hxy]
    ring
  rw [hsection, integral_div, integral_sub hx hy]

private theorem finite_double_sum_mul_sub_div {n : ℕ} (a : Fin n → ℝ)
    (u v : Fin n → Fin n → ℝ) (d : ℝ) :
    (∑ k, ∑ l, a k * a l * ((u k l - v k l) / d)) =
      ((∑ k, ∑ l, a k * a l * u k l) - ∑ k, ∑ l, a k * a l * v k l) / d := by
  calc
    (∑ k, ∑ l, a k * a l * ((u k l - v k l) / d)) =
        ∑ k, ∑ l, (a k * a l * u k l - a k * a l * v k l) / d := by
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      ring
    _ = ((∑ k, ∑ l, a k * a l * u k l) - ∑ k, ∑ l, a k * a l * v k l) / d := by
      simp_rw [← Finset.sum_div, Finset.sum_sub_distrib]

/-- The compactified quadratic remainder is the same literal quotient of the
physical point remainder away from the diagonal. -/
theorem initialHiddenKickCompactifiedChordQuadraticRemainder_eq_quotient
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (fixed : FixedParameters n r)
    {x y : ℝ} (hxy : x ≠ y) (i : Fin r) (a : Fin n → ℝ) :
    initialHiddenKickCompactifiedChordQuadraticRemainder e fixed x y i a =
      (initialHiddenKickPointQuadraticRemainder e fixed x i a -
        initialHiddenKickPointQuadraticRemainder e fixed y i a) / (x - y) := by
  unfold initialHiddenKickCompactifiedChordQuadraticRemainder
    initialHiddenKickPointQuadraticRemainder initialHiddenKickQuadraticRemainder
  calc
    (∑ k, ∑ l, a k * a l *
        initialHiddenKickScoreQuadraticCoefficient e (innerKernelCompactifiedChord fixed x y)
          i k l) =
        ∑ k, ∑ l, a k * a l *
          ((initialHiddenKickScoreQuadraticCoefficient e (innerKernel fixed x) i k l -
            initialHiddenKickScoreQuadraticCoefficient e (innerKernel fixed y) i k l) /
              (x - y)) := by
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      rw [initialHiddenKickScoreQuadraticCoefficient_compactified_eq_quotient e fixed hxy i k l]
    _ = _ := finite_double_sum_mul_sub_div a
      (fun k l ↦ initialHiddenKickScoreQuadraticCoefficient e (innerKernel fixed x) i k l)
      (fun k l ↦ initialHiddenKickScoreQuadraticCoefficient e (innerKernel fixed y) i k l)
      (x - y)

/-- The compactified quadratic remainder is exactly the point remainder's
divided-difference chart, including the derivative-kernel diagonal. -/
theorem initialHiddenKickCompactifiedChordQuadraticRemainder_eq_pointDividedDifference
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (fixed : FixedParameters n r)
    (x y : ℝ) (i : Fin r) (a : Fin n → ℝ) :
    initialHiddenKickCompactifiedChordQuadraticRemainder e fixed x y i a =
      initialHiddenKickPointQuadraticRemainderDividedDifference e fixed x y i a := by
  by_cases hxy : x = y
  · subst y
    rw [initialHiddenKickPointQuadraticRemainderDividedDifference_diagonal]
    exact initialHiddenKickCompactifiedChordQuadraticRemainder_diagonal e fixed x i a
  · rw [initialHiddenKickPointQuadraticRemainderDividedDifference_eq_quotient e fixed hxy]
    exact initialHiddenKickCompactifiedChordQuadraticRemainder_eq_quotient e fixed hxy i a

/-- The genuine compactified divided difference of the full nonlinear point
score is its source-linear compactified functional plus the point quadratic
remainder's divided-difference chart. -/
theorem initialHiddenKickPointScoreDividedDifference_eq_sourceLinear_add_quadraticDividedDifference
    {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (a : Fin n → ℝ) (fixed : FixedParameters n r) (x y : ℝ)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1) (htarget : Continuous target) (i : Fin r) :
    initialHiddenKickPointScoreDividedDifference e target a fixed x y i =
      sourceAmplitudeHiddenResponseSectionPostcompose i
        (initialHiddenKickResidualWeightedCompactifiedChordSectionL2 e target fixed x y htarget)
        (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
          ((EuclideanSpace.equiv (Fin n) ℝ).symm (Real.sqrt (n : ℝ) • a))) +
        initialHiddenKickPointQuadraticRemainderDividedDifference e fixed x y i a := by
  calc
    initialHiddenKickPointScoreDividedDifference e target a fixed x y i =
        initialHiddenKickCompactifiedChordScore e target a fixed x y i :=
      (initialHiddenKickCompactifiedChordScore_eq_pointScoreDividedDifference e target a fixed x y
        (Nat.pos_of_ne_zero hn) hfrequency htarget i).symm
    _ = sourceAmplitudeHiddenResponseSectionPostcompose i
          (initialHiddenKickResidualWeightedCompactifiedChordSectionL2 e target fixed x y htarget)
          (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
            ((EuclideanSpace.equiv (Fin n) ℝ).symm (Real.sqrt (n : ℝ) • a))) +
          initialHiddenKickCompactifiedChordQuadraticRemainder e fixed x y i a :=
      initialHiddenKickCompactifiedChordScore_eq_sourceLinear_add_remainder
        hn e target a fixed x y i htarget
    _ = _ := by
      rw [initialHiddenKickCompactifiedChordQuadraticRemainder_eq_pointDividedDifference]

end

end MMNNTrain
