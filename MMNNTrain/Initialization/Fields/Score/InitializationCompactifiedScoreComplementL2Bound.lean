import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedQuadraticRemainderDifferenceBound
import MMNNTrain.Initialization.EntryKick.Fields.InitializationFirstKickScoreComplementDifference

/-!
The `L²` part of the actual-versus-frozen compactified score comparison.

The compactified kernel has norm at most one on the unit-frequency event.
Consequently the source-linear complement is controlled directly by the
existing source-field `L²` tail.  The genuinely nonlinear complement remains
separate and is retained as its explicit finite `ell¹` error.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- A residual-weighted compactified source section is no larger in `L²` than
the amplitude-free residual itself. -/
theorem norm_initialHiddenKickResidualWeightedCompactifiedChordSectionL2_le_offset
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (fixed : FixedParameters n r) (x y : ℝ) (htarget : Continuous target)
    (hn : 0 < n) (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1) :
    ‖initialHiddenKickResidualWeightedCompactifiedChordSectionL2 e target fixed x y htarget‖ ≤
      ‖initialResidualOffsetL2 e target htarget‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [
    initialHiddenKickResidualWeightedCompactifiedChordSectionL2_coeFn_ae
      e target fixed x y htarget,
    initialResidualOffsetL2_coeFn_ae e target htarget] with z hsection hoffset
  rw [hsection, hoffset]
  simpa only [Real.norm_eq_abs, abs_mul] using
    mul_le_of_le_one_right (abs_nonneg _)
      (abs_innerKernelCompactifiedChord_le_one fixed hn hfrequency x y z)

/-- The compactified source-linear response of a field is controlled by its
source norm and the amplitude-free residual norm. -/
theorem abs_sourceAmplitudeHiddenResponseSectionPostcompose_compactified_le
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (fixed : FixedParameters n r) (x y : ℝ) (htarget : Continuous target)
    (hn : 0 < n) (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (i : Fin r) (f : InitialAmplitudeL2HilbertField r) (D E : ℝ)
    (hD : ‖initialResidualOffsetL2 e target htarget‖ ≤ D) (hE : ‖f‖ ≤ E) :
    |sourceAmplitudeHiddenResponseSectionPostcompose i
        (initialHiddenKickResidualWeightedCompactifiedChordSectionL2 e target fixed x y htarget)
        f| ≤ D * E := by
  have hD0 : 0 ≤ D := (norm_nonneg _).trans hD
  have hsection :
      ‖initialHiddenKickResidualWeightedCompactifiedChordSectionL2 e target fixed x y htarget‖ ≤
        D :=
    (norm_initialHiddenKickResidualWeightedCompactifiedChordSectionL2_le_offset
      e target fixed x y htarget hn hfrequency).trans hD
  rw [sourceAmplitudeHiddenResponseSectionPostcompose_apply]
  calc
    |inner ℝ (initialHiddenKickResidualWeightedCompactifiedChordSectionL2
        e target fixed x y htarget) (f (some i))| ≤
        ‖initialHiddenKickResidualWeightedCompactifiedChordSectionL2
          e target fixed x y htarget‖ * ‖f (some i)‖ :=
      abs_real_inner_le_norm _ _
    _ ≤ D * ‖f (some i)‖ :=
      mul_le_mul_of_nonneg_right hsection (norm_nonneg _)
    _ ≤ D * ‖f‖ :=
      mul_le_mul_of_nonneg_left (PiLp.norm_apply_le f (some i)) hD0
    _ ≤ D * E := mul_le_mul_of_nonneg_left hE hD0

/-- The exact compactified score difference is controlled by the source
`L²` complement tail plus its explicit quadratic `ell¹` remainder. -/
theorem abs_initialHiddenKickCompactifiedChordScore_add_sub_le_of_sourceL2_and_l1
    {n r : ℕ} (hn : 0 < n) (e : NonAmplitudeEnvironment n r)
    (target : ℝ → ℝ) (fixed : FixedParameters n r) (x y : ℝ)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1) (i : Fin r)
    (aHigh aComplement : Fin n → ℝ) (D E : ℝ) (htarget : Continuous target)
    (hD : ‖initialResidualOffsetL2 e target htarget‖ ≤ D)
    (hE : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
      ((EuclideanSpace.equiv (Fin n) ℝ).symm (Real.sqrt (n : ℝ) • aComplement))‖ ≤ E) :
    |initialHiddenKickCompactifiedChordScore e target (aHigh + aComplement) fixed x y i -
        initialHiddenKickCompactifiedChordScore e target aHigh fixed x y i| ≤
      D * E +
        (∑ k, |aHigh k|) * ∑ l, |aComplement l| *
          |initialOuterWeightFromEnvironment e l i| +
        (∑ k, |aComplement k|) * ∑ l, |aHigh l| *
          |initialOuterWeightFromEnvironment e l i| +
        (∑ k, |aComplement k|) * ∑ l, |aComplement l| *
          |initialOuterWeightFromEnvironment e l i| := by
  rw [initialHiddenKickCompactifiedChordScore_add_sub_eq_sourceLinear_add_remainderDifference
    (Nat.ne_of_gt hn) e target fixed x y i aHigh aComplement htarget]
  have hlinear := abs_sourceAmplitudeHiddenResponseSectionPostcompose_compactified_le
    e target fixed x y htarget hn hfrequency i
    (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
      ((EuclideanSpace.equiv (Fin n) ℝ).symm (Real.sqrt (n : ℝ) • aComplement))) D E hD hE
  have hquadratic := abs_initialHiddenKickCompactifiedChordQuadraticRemainder_add_sub_le
    hn e fixed x y hfrequency i aHigh aComplement
  calc
    |sourceAmplitudeHiddenResponseSectionPostcompose i
        (initialHiddenKickResidualWeightedCompactifiedChordSectionL2 e target fixed x y htarget)
        (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
          ((EuclideanSpace.equiv (Fin n) ℝ).symm (Real.sqrt (n : ℝ) • aComplement))) +
        (initialHiddenKickCompactifiedChordQuadraticRemainder e fixed x y i
          (aHigh + aComplement) -
          initialHiddenKickCompactifiedChordQuadraticRemainder e fixed x y i aHigh)| ≤
        |sourceAmplitudeHiddenResponseSectionPostcompose i
          (initialHiddenKickResidualWeightedCompactifiedChordSectionL2 e target fixed x y htarget)
          (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
            ((EuclideanSpace.equiv (Fin n) ℝ).symm (Real.sqrt (n : ℝ) • aComplement)))| +
          |initialHiddenKickCompactifiedChordQuadraticRemainder e fixed x y i
            (aHigh + aComplement) -
            initialHiddenKickCompactifiedChordQuadraticRemainder e fixed x y i aHigh| :=
      abs_add_le _ _
    _ ≤ _ := by
      simpa only [add_assoc] using add_le_add hlinear hquadratic

end

end MMNNTrain
