import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedScoreComplementBridge

/-!
Complement-sensitive control of the nonlinear compactified score remainder.

The usual compactified quadratic-remainder bound controls a full amplitude
block.  For the actual-versus-frozen-high comparison one instead needs a
bound which vanishes with the complementary amplitude.  Expanding the degree
two remainder into its three mixed terms gives exactly that deterministic
estimate.
-/

namespace MMNNTrain

noncomputable section

/-- The bilinear compactified score contribution of two amplitude blocks. -/
def initialHiddenKickCompactifiedChordQuadraticBilinear {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (fixed : FixedParameters n r) (x y : ℝ)
    (i : Fin r) (a b : Fin n → ℝ) : ℝ :=
  ∑ k, ∑ l, a k * b l *
    initialHiddenKickScoreQuadraticCoefficient e (innerKernelCompactifiedChord fixed x y) i k l

/-- The quadratic remainder difference has its exact three-term bilinear expansion. -/
theorem initialHiddenKickCompactifiedChordQuadraticRemainder_add_sub_eq_bilinear
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (fixed : FixedParameters n r)
    (x y : ℝ) (i : Fin r) (a b : Fin n → ℝ) :
    initialHiddenKickCompactifiedChordQuadraticRemainder e fixed x y i (a + b) -
        initialHiddenKickCompactifiedChordQuadraticRemainder e fixed x y i a =
      initialHiddenKickCompactifiedChordQuadraticBilinear e fixed x y i a b +
        initialHiddenKickCompactifiedChordQuadraticBilinear e fixed x y i b a +
        initialHiddenKickCompactifiedChordQuadraticBilinear e fixed x y i b b := by
  unfold initialHiddenKickCompactifiedChordQuadraticRemainder
    initialHiddenKickQuadraticRemainder initialHiddenKickCompactifiedChordQuadraticBilinear
  have hsum :
      (∑ k, ∑ l, (a + b) k * (a + b) l *
        initialHiddenKickScoreQuadraticCoefficient
          e (innerKernelCompactifiedChord fixed x y) i k l) =
        ∑ k, ∑ l, (
          a k * a l * initialHiddenKickScoreQuadraticCoefficient
              e (innerKernelCompactifiedChord fixed x y) i k l +
            a k * b l * initialHiddenKickScoreQuadraticCoefficient
              e (innerKernelCompactifiedChord fixed x y) i k l +
            b k * a l * initialHiddenKickScoreQuadraticCoefficient
              e (innerKernelCompactifiedChord fixed x y) i k l +
            b k * b l * initialHiddenKickScoreQuadraticCoefficient
              e (innerKernelCompactifiedChord fixed x y) i k l) := by
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    simp only [Pi.add_apply]
    ring
  rw [hsum]
  simp_rw [Finset.sum_add_distrib]
  abel

/-- A compactified bilinear term is bounded by the unweighted first-block
`ell¹` norm times the outer-weighted second-block `ell¹` norm. -/
theorem abs_initialHiddenKickCompactifiedChordQuadraticBilinear_le
    {n r : ℕ} (hn : 0 < n) (e : NonAmplitudeEnvironment n r)
    (fixed : FixedParameters n r) (x y : ℝ)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1) (i : Fin r)
    (a b : Fin n → ℝ) :
    |initialHiddenKickCompactifiedChordQuadraticBilinear e fixed x y i a b| ≤
      (∑ k, |a k|) * ∑ l, |b l| * |initialOuterWeightFromEnvironment e l i| := by
  have hterm (k l : Fin n) :
      |a k| * |b l| *
          |initialHiddenKickScoreQuadraticCoefficient
            e (innerKernelCompactifiedChord fixed x y) i k l| ≤
        |a k| * |b l| * |initialOuterWeightFromEnvironment e l i| := by
    exact mul_le_mul_of_nonneg_left
      (abs_initialHiddenKickScoreQuadraticCoefficient_innerKernelCompactifiedChord_le
        hn e fixed x y hfrequency i k l)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hfactor :
      (∑ k, ∑ l, |a k| * |b l| * |initialOuterWeightFromEnvironment e l i|) =
        (∑ k, |a k|) * ∑ l, |b l| * |initialOuterWeightFromEnvironment e l i| := by
    calc
      (∑ k, ∑ l, |a k| * |b l| * |initialOuterWeightFromEnvironment e l i|) =
          ∑ k, |a k| * ∑ l, |b l| * |initialOuterWeightFromEnvironment e l i| := by
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro l _
        ring
      _ = (∑ k, |a k|) * ∑ l, |b l| * |initialOuterWeightFromEnvironment e l i| := by
        rw [Finset.sum_mul]
  unfold initialHiddenKickCompactifiedChordQuadraticBilinear
  calc
    |∑ k, ∑ l, a k * b l *
        initialHiddenKickScoreQuadraticCoefficient e
          (innerKernelCompactifiedChord fixed x y) i k l| ≤
        ∑ k, |∑ l, a k * b l *
          initialHiddenKickScoreQuadraticCoefficient e
            (innerKernelCompactifiedChord fixed x y) i k l| :=
      Finset.abs_sum_le_sum_abs _ Finset.univ
    _ ≤ ∑ k, ∑ l, |a k * b l *
        initialHiddenKickScoreQuadraticCoefficient e
          (innerKernelCompactifiedChord fixed x y) i k l| := by
      apply Finset.sum_le_sum
      intro k _
      exact Finset.abs_sum_le_sum_abs _ Finset.univ
    _ = ∑ k, ∑ l, |a k| * |b l| *
        |initialHiddenKickScoreQuadraticCoefficient
          e (innerKernelCompactifiedChord fixed x y) i k l| := by
      simp only [abs_mul]
    _ ≤ ∑ k, ∑ l, |a k| * |b l| * |initialOuterWeightFromEnvironment e l i| := by
      apply Finset.sum_le_sum
      intro k _
      apply Finset.sum_le_sum
      intro l _
      exact hterm k l
    _ = _ := hfactor

/-- The nonlinear compactified score difference is small whenever the
complementary amplitude is small, with all three degree-two mixed terms
displayed explicitly. -/
theorem abs_initialHiddenKickCompactifiedChordQuadraticRemainder_add_sub_le
    {n r : ℕ} (hn : 0 < n) (e : NonAmplitudeEnvironment n r)
    (fixed : FixedParameters n r) (x y : ℝ)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1) (i : Fin r)
    (a b : Fin n → ℝ) :
    |initialHiddenKickCompactifiedChordQuadraticRemainder e fixed x y i (a + b) -
        initialHiddenKickCompactifiedChordQuadraticRemainder e fixed x y i a| ≤
      (∑ k, |a k|) * ∑ l, |b l| * |initialOuterWeightFromEnvironment e l i| +
        (∑ k, |b k|) * ∑ l, |a l| * |initialOuterWeightFromEnvironment e l i| +
          (∑ k, |b k|) * ∑ l, |b l| * |initialOuterWeightFromEnvironment e l i| := by
  rw [initialHiddenKickCompactifiedChordQuadraticRemainder_add_sub_eq_bilinear]
  have hab := abs_initialHiddenKickCompactifiedChordQuadraticBilinear_le
    hn e fixed x y hfrequency i a b
  have hba := abs_initialHiddenKickCompactifiedChordQuadraticBilinear_le
    hn e fixed x y hfrequency i b a
  have hbb := abs_initialHiddenKickCompactifiedChordQuadraticBilinear_le
    hn e fixed x y hfrequency i b b
  calc
    |initialHiddenKickCompactifiedChordQuadraticBilinear e fixed x y i a b +
        initialHiddenKickCompactifiedChordQuadraticBilinear e fixed x y i b a +
        initialHiddenKickCompactifiedChordQuadraticBilinear e fixed x y i b b| ≤
        |initialHiddenKickCompactifiedChordQuadraticBilinear e fixed x y i a b| +
          |initialHiddenKickCompactifiedChordQuadraticBilinear e fixed x y i b a| +
            |initialHiddenKickCompactifiedChordQuadraticBilinear e fixed x y i b b| := by
      calc
        |initialHiddenKickCompactifiedChordQuadraticBilinear e fixed x y i a b +
            initialHiddenKickCompactifiedChordQuadraticBilinear e fixed x y i b a +
            initialHiddenKickCompactifiedChordQuadraticBilinear e fixed x y i b b| ≤
            |initialHiddenKickCompactifiedChordQuadraticBilinear e fixed x y i a b +
              initialHiddenKickCompactifiedChordQuadraticBilinear e fixed x y i b a| +
              |initialHiddenKickCompactifiedChordQuadraticBilinear e fixed x y i b b| :=
          abs_add_le _ _
        _ ≤ _ := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ _ := by linarith

end

end MMNNTrain
