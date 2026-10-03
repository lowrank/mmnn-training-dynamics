import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedChordScoreEnergySplice

/-!
The exact compactified-score comparison between a frozen source block and the
full initialized amplitude.  This is the deterministic entry point for the
future actual-versus-frozen-high H10/C8 comparison: the difference is a
linear source response of the complement plus one explicit quadratic
remainder difference.  It introduces no probabilistic or regularity
assumption.
-/

namespace MMNNTrain

noncomputable section

/-- Adding a complementary amplitude block changes the exact compactified
first-kick score by its source-linear compactified response plus the literal
difference of the two quadratic remainders. -/
theorem initialHiddenKickCompactifiedChordScore_add_sub_eq_sourceLinear_add_remainderDifference
    {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (fixed : FixedParameters n r) (x y : ℝ) (i : Fin r)
    (aHigh aComplement : Fin n → ℝ) (htarget : Continuous target) :
    initialHiddenKickCompactifiedChordScore e target (aHigh + aComplement) fixed x y i -
        initialHiddenKickCompactifiedChordScore e target aHigh fixed x y i =
      sourceAmplitudeHiddenResponseSectionPostcompose i
        (initialHiddenKickResidualWeightedCompactifiedChordSectionL2 e target fixed x y htarget)
        (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
          ((EuclideanSpace.equiv (Fin n) ℝ).symm (Real.sqrt (n : ℝ) • aComplement))) +
        (initialHiddenKickCompactifiedChordQuadraticRemainder e fixed x y i
          (aHigh + aComplement) -
          initialHiddenKickCompactifiedChordQuadraticRemainder e fixed x y i aHigh) := by
  rw [initialHiddenKickCompactifiedChordScore_eq_sourceLinear_add_remainder
      hn e target (aHigh + aComplement) fixed x y i htarget,
    initialHiddenKickCompactifiedChordScore_eq_sourceLinear_add_remainder
      hn e target aHigh fixed x y i htarget,
    sourceAmplitudeResidualWeightedCompactifiedChordSection_standardized_apply_eq_linear_score
      hn e target (aHigh + aComplement) fixed x y i htarget,
    sourceAmplitudeResidualWeightedCompactifiedChordSection_standardized_apply_eq_linear_score
      hn e target aHigh fixed x y i htarget,
    sourceAmplitudeResidualWeightedCompactifiedChordSection_standardized_apply_eq_linear_score
      hn e target aComplement fixed x y i htarget]
  have hlinear :
      (∑ l, (aHigh + aComplement) l *
          initialHiddenKickScoreLinearCoefficient e target
            (innerKernelCompactifiedChord fixed x y) i l) =
        (∑ l, aHigh l * initialHiddenKickScoreLinearCoefficient e target
          (innerKernelCompactifiedChord fixed x y) i l) +
          ∑ l, aComplement l * initialHiddenKickScoreLinearCoefficient e target
            (innerKernelCompactifiedChord fixed x y) i l := by
    calc
      (∑ l, (aHigh + aComplement) l * initialHiddenKickScoreLinearCoefficient e target
          (innerKernelCompactifiedChord fixed x y) i l) =
          ∑ l, (aHigh l * initialHiddenKickScoreLinearCoefficient e target
            (innerKernelCompactifiedChord fixed x y) i l +
            aComplement l * initialHiddenKickScoreLinearCoefficient e target
              (innerKernelCompactifiedChord fixed x y) i l) := by
        apply Finset.sum_congr rfl
        intro l _
        rw [Pi.add_apply, add_mul]
      _ = _ := Finset.sum_add_distrib
  rw [hlinear]
  ring

/-- Euclidean-row form of the compactified frozen-block comparison.  The
vector identity is obtained coordinatewise, so it retains the literal
quadratic remainder difference needed by any subsequent Sobolev estimate. -/
theorem initialHiddenKickCompactifiedChordScoreEuclideanVector_add_sub_eq_sourceLinear_add
    {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (fixed : FixedParameters n r) (x y : ℝ) (aHigh aComplement : Fin n → ℝ)
    (htarget : Continuous target) :
    initialHiddenKickCompactifiedChordScoreEuclideanVector e target (aHigh + aComplement)
        fixed x y -
        initialHiddenKickCompactifiedChordScoreEuclideanVector e target aHigh fixed x y =
      initialHiddenKickCompactifiedChordSourceLinearEuclideanVector e target aComplement fixed x y
          htarget +
        (initialHiddenKickCompactifiedChordQuadraticRemainderEuclideanVector e fixed x y
          (aHigh + aComplement) -
          initialHiddenKickCompactifiedChordQuadraticRemainderEuclideanVector e fixed x y
            aHigh) := by
  ext i
  change initialHiddenKickCompactifiedChordScore e target (aHigh + aComplement) fixed x y i -
      initialHiddenKickCompactifiedChordScore e target aHigh fixed x y i =
    sourceAmplitudeHiddenResponseSectionPostcompose i
      (initialHiddenKickResidualWeightedCompactifiedChordSectionL2 e target fixed x y htarget)
      (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
        ((EuclideanSpace.equiv (Fin n) ℝ).symm (Real.sqrt (n : ℝ) • aComplement))) +
      (initialHiddenKickCompactifiedChordQuadraticRemainder e fixed x y i (aHigh + aComplement) -
        initialHiddenKickCompactifiedChordQuadraticRemainder e fixed x y i aHigh)
  exact initialHiddenKickCompactifiedChordScore_add_sub_eq_sourceLinear_add_remainderDifference
    hn e target fixed x y i aHigh aComplement htarget

end

end MMNNTrain
