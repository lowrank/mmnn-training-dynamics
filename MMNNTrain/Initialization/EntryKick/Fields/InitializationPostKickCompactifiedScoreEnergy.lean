import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedChordScoreEnergySplice
import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedPostKickHiddenCurve

/-!
The exact compactified score-energy bridge for the literal first hidden kick.

The post-kick compactified hidden chord is its initialized chord plus the
learning-rate multiple of the exact compactified score vector.  This module
records that finite-dimensional identity and its norm consequences.  It makes
no shell, high-probability, or frozen-reference assertion.
-/

namespace MMNNTrain

noncomputable section

/-- The compactified divided-difference vector of a finite hidden curve. -/
noncomputable def hiddenCurveCompactifiedDividedDifferenceEuclideanVector {n r : ℕ}
    (fixed : FixedParameters n r) (trainable : TrainableParameters n r) (x y : ℝ) :
    EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 (hiddenCurveCompactifiedDividedDifference fixed trainable x y)

/-- Coordinate form of the compactified hidden-chord Euclidean vector. -/
theorem hiddenCurveCompactifiedDividedDifferenceEuclideanVector_apply {n r : ℕ}
    (fixed : FixedParameters n r) (trainable : TrainableParameters n r) (x y : ℝ)
    (i : Fin r) :
    hiddenCurveCompactifiedDividedDifferenceEuclideanVector fixed trainable x y i =
      hiddenCurveCompactifiedDividedDifference fixed trainable x y i := by
  rfl

/-- The literal post-first-kick compactified hidden chord equals its initialized chord plus
the exact compactified score displacement. -/
theorem initializationPostFirstKickHiddenCurveCompactifiedDividedDifferenceEuclideanVector_eq
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) {target : ℝ → ℝ}
    (htarget : Continuous target) (hn : n ≠ 0) (expansion x y : ℝ)
    (hfrequency : ∀ j, |(decodeInitialization z).1.innerFrequency j| ≤ 1) :
    hiddenCurveCompactifiedDividedDifferenceEuclideanVector (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target)
          (etaKick n r expansion)) x y =
      hiddenCurveCompactifiedDividedDifferenceEuclideanVector (decodeInitialization z).1
          (decodeInitialization z).2 x y +
        (-Real.sqrt (r : ℝ) * expansion) •
          initialHiddenKickCompactifiedChordScoreEuclideanVector
            (nonAmplitudeEnvironmentTuple n r z) target
              (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y := by
  ext i
  change hiddenCurveCompactifiedDividedDifference (decodeInitialization z).1
      (simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target)
        (etaKick n r expansion)) x y i =
    hiddenCurveCompactifiedDividedDifference (decodeInitialization z).1
        (decodeInitialization z).2 x y i +
      (-Real.sqrt (r : ℝ) * expansion) *
        initialHiddenKickCompactifiedChordScore (nonAmplitudeEnvironmentTuple n r z) target
          (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y i
  exact initializationPostFirstKickHiddenCoordinateCompactifiedDividedDifference_eq_score
    z htarget hn expansion x y hfrequency i

/-- Subtracting the initialized compactified chord isolates exactly the score displacement. -/
theorem initializationPostFirstKickHiddenCurveCompactifiedDividedDifferenceEuclideanVector_sub_eq
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) {target : ℝ → ℝ}
    (htarget : Continuous target) (hn : n ≠ 0) (expansion x y : ℝ)
    (hfrequency : ∀ j, |(decodeInitialization z).1.innerFrequency j| ≤ 1) :
    hiddenCurveCompactifiedDividedDifferenceEuclideanVector (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target)
          (etaKick n r expansion)) x y -
      hiddenCurveCompactifiedDividedDifferenceEuclideanVector (decodeInitialization z).1
        (decodeInitialization z).2 x y =
        (-Real.sqrt (r : ℝ) * expansion) •
          initialHiddenKickCompactifiedChordScoreEuclideanVector
            (nonAmplitudeEnvironmentTuple n r z) target
              (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y := by
  rw [initializationPostFirstKickHiddenCurveCompactifiedDividedDifferenceEuclideanVector_eq
    z htarget hn expansion x y hfrequency]
  abel

/-- The norm of the literal compactified hidden-chord displacement is exactly the score norm
times the first-kick scale. -/
theorem norm_initializationPostFirstKickHiddenCurveCompactifiedDividedDifferenceEuclideanVector_sub_eq
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) {target : ℝ → ℝ}
    (htarget : Continuous target) (hn : n ≠ 0) (expansion x y : ℝ)
    (hfrequency : ∀ j, |(decodeInitialization z).1.innerFrequency j| ≤ 1) :
    ‖hiddenCurveCompactifiedDividedDifferenceEuclideanVector (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target)
          (etaKick n r expansion)) x y -
      hiddenCurveCompactifiedDividedDifferenceEuclideanVector (decodeInitialization z).1
        (decodeInitialization z).2 x y‖ =
      Real.sqrt (r : ℝ) * |expansion| *
        ‖initialHiddenKickCompactifiedChordScoreEuclideanVector
          (nonAmplitudeEnvironmentTuple n r z) target
            (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y‖ := by
  rw [initializationPostFirstKickHiddenCurveCompactifiedDividedDifferenceEuclideanVector_sub_eq
    z htarget hn expansion x y hfrequency, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg,
    abs_of_nonneg (Real.sqrt_nonneg _)]

/-- A compactified score lower bound transfers to a post-kick hidden-chord lower bound after
paying only the initialized compactified-chord norm. -/
theorem initializationPostFirstKickHiddenCurveCompactifiedDividedDifferenceEuclideanVector_ge_score_sub
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) {target : ℝ → ℝ}
    (htarget : Continuous target) (hn : n ≠ 0) (expansion x y : ℝ)
    (hfrequency : ∀ j, |(decodeInitialization z).1.innerFrequency j| ≤ 1) :
    Real.sqrt (r : ℝ) * |expansion| *
        ‖initialHiddenKickCompactifiedChordScoreEuclideanVector
          (nonAmplitudeEnvironmentTuple n r z) target
            (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y‖ -
      ‖hiddenCurveCompactifiedDividedDifferenceEuclideanVector (decodeInitialization z).1
        (decodeInitialization z).2 x y‖ ≤
      ‖hiddenCurveCompactifiedDividedDifferenceEuclideanVector (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target)
          (etaKick n r expansion)) x y‖ := by
  have htriangle := norm_sub_le
    (hiddenCurveCompactifiedDividedDifferenceEuclideanVector (decodeInitialization z).1
      (simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target)
        (etaKick n r expansion)) x y)
    (hiddenCurveCompactifiedDividedDifferenceEuclideanVector (decodeInitialization z).1
      (decodeInitialization z).2 x y)
  rw [norm_initializationPostFirstKickHiddenCurveCompactifiedDividedDifferenceEuclideanVector_sub_eq
    z htarget hn expansion x y hfrequency] at htriangle
  linarith

end

end MMNNTrain
