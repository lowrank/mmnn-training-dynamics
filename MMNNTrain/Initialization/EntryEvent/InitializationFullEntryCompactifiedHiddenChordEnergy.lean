import MMNNTrain.Initialization.EntryKick.Fields.InitializationFirstKickCompactifiedChordEnergyBridge
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryHiddenChordEnergy

/-!
Full-entry envelopes for the diagonal-aware compactified hidden chord.

The usual hidden-chord estimate controls only distinct source points.  The
compactified geometry used at first kick also contains the diagonal derivative.
This file proves the common row bound in both cases, then feeds it into the
exact compactified score-energy bridge.
-/

namespace MMNNTrain

noncomputable section

/-- A hidden coordinate's compactified chord is bounded by the `ell¹` size of
its trainable row when every inner frequency has absolute value at most one.
The diagonal branch uses the explicit derivative of the hidden coordinate. -/
theorem abs_hiddenCoordinateCompactifiedDividedDifference_le_weightSum
    {n r : ℕ} (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (i : Fin r) (x y : ℝ) (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1) :
    |hiddenCoordinateCompactifiedDividedDifference fixed trainable i x y| ≤
      ∑ j, |trainable.hiddenWeight i j| := by
  by_cases hxy : x = y
  · subst y
    rw [hiddenCoordinateCompactifiedDividedDifference, if_pos rfl,
      (hasDerivAt_hiddenCoordinate fixed trainable i x).deriv]
    calc
      |∑ j, trainable.hiddenWeight i j *
          (fixed.innerFrequency j *
            Real.cos (fixed.innerFrequency j * x + fixed.innerPhase j))| ≤
          ∑ j, |trainable.hiddenWeight i j *
            (fixed.innerFrequency j *
              Real.cos (fixed.innerFrequency j * x + fixed.innerPhase j))| :=
        Finset.abs_sum_le_sum_abs _ Finset.univ
      _ = ∑ j, |trainable.hiddenWeight i j| * |fixed.innerFrequency j| *
          |Real.cos (fixed.innerFrequency j * x + fixed.innerPhase j)| := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [abs_mul]
        ring
      _ ≤ ∑ j, |trainable.hiddenWeight i j| := by
        apply Finset.sum_le_sum
        intro j _
        calc
          |trainable.hiddenWeight i j| * |fixed.innerFrequency j| *
              |Real.cos (fixed.innerFrequency j * x + fixed.innerPhase j)| =
              |trainable.hiddenWeight i j| *
                (|fixed.innerFrequency j| *
                  |Real.cos (fixed.innerFrequency j * x + fixed.innerPhase j)|) := by
            ring
          _ ≤ |trainable.hiddenWeight i j| * (1 * 1) := by
            apply mul_le_mul_of_nonneg_left
            exact mul_le_mul (hfrequency j) (Real.abs_cos_le_one _)
              (abs_nonneg _) (by norm_num)
            exact abs_nonneg _
          _ = |trainable.hiddenWeight i j| := by ring
  · rw [hiddenCoordinateCompactifiedDividedDifference, if_neg hxy, abs_div]
    apply (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hxy))).2
    calc
      |hiddenCoordinate fixed trainable i x - hiddenCoordinate fixed trainable i y| ≤
          |x - y| * ∑ j, |trainable.hiddenWeight i j| :=
        abs_hiddenCoordinate_sub_le_weighted_sum_of_abs_innerFrequency_le_one
          fixed trainable i x y hfrequency
      _ = (∑ j, |trainable.hiddenWeight i j|) * |x - y| := by ring

/-- On full entry, every initialized compactified hidden chord has the common
row envelope `n H`, including the derivative chart on the diagonal. -/
theorem fullEntryEvent_sum_sq_decoded_hiddenCoordinateCompactifiedChord_le
    {n r : ℕ} (B A W H : ℝ) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H) (x y : ℝ) :
    ∑ i, (hiddenCoordinateCompactifiedDividedDifference (decodeInitialization z).1
      (decodeInitialization z).2 i x y) ^ 2 ≤ (r : ℝ) * ((n : ℝ) * H) ^ 2 := by
  have hfrequency : ∀ j, |(decodeInitialization z).1.innerFrequency j| ≤ 1 := by
    apply decodeInitialization_innerFrequency_abs_le_one_of_mem_allInnerFrequencyUnitEvent z
    exact basicEntryUniformSupportEvent_mem_allInnerFrequencyUnitEvent B A W z
      (fullEntryEvent_mem_basicEntryUniformSupportEvent B A W H z hz)
  have hcoordinate (i : Fin r) :
      |hiddenCoordinateCompactifiedDividedDifference (decodeInitialization z).1
        (decodeInitialization z).2 i x y| ≤ (n : ℝ) * H := by
    have hrow : ∑ j, |(decodeInitialization z).2.hiddenWeight i j| ≤
        ∑ _j : Fin n, H := by
      apply Finset.sum_le_sum
      intro j _
      exact le_of_lt ((fullEntryEvent_decoded_remainingTrainable_bounds B A W H z hz).2.2 i j)
    calc
      |hiddenCoordinateCompactifiedDividedDifference (decodeInitialization z).1
          (decodeInitialization z).2 i x y| ≤
          ∑ j, |(decodeInitialization z).2.hiddenWeight i j| :=
        abs_hiddenCoordinateCompactifiedDividedDifference_le_weightSum
          (decodeInitialization z).1 (decodeInitialization z).2 i x y hfrequency
      _ ≤ ∑ _j : Fin n, H := hrow
      _ = (n : ℝ) * H := by
        simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  calc
    ∑ i, (hiddenCoordinateCompactifiedDividedDifference (decodeInitialization z).1
        (decodeInitialization z).2 i x y) ^ 2 ≤
        ∑ _i : Fin r, ((n : ℝ) * H) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [← sq_abs]
      exact (sq_le_sq₀ (abs_nonneg _)
        ((abs_nonneg _).trans (hcoordinate i))).mpr (hcoordinate i)
    _ = (r : ℝ) * ((n : ℝ) * H) ^ 2 := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]

/-- Full entry turns a lower exact compactified-score energy into a lower
post-kick compactified hidden-chord energy with the explicit initialized-row
envelope. -/
theorem
    fullEntryEvent_compactifiedScoreEnergy_lower
    {n r : ℕ} (B A W H : ℝ) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H) {target : ℝ → ℝ}
    (htarget : Continuous target) (hn : n ≠ 0) (expansion x y q : ℝ)
    (hq : 0 ≤ q)
    (hscore : initialHiddenKickCompactifiedChordScoreEnergyAtLeast
      (nonAmplitudeEnvironmentTuple n r z) target
      (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y q)
    (hmargin : 0 ≤ Real.sqrt (r : ℝ) * |expansion| * Real.sqrt q -
      Real.sqrt ((r : ℝ) * ((n : ℝ) * H) ^ 2)) :
    (Real.sqrt (r : ℝ) * |expansion| * Real.sqrt q -
      Real.sqrt ((r : ℝ) * ((n : ℝ) * H) ^ 2)) ^ 2 ≤
      ∑ i, (hiddenCurveCompactifiedDividedDifference (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target)
          (etaKick n r expansion)) x y i) ^ 2 := by
  have hfrequency : ∀ j, |(decodeInitialization z).1.innerFrequency j| ≤ 1 := by
    apply decodeInitialization_innerFrequency_abs_le_one_of_mem_allInnerFrequencyUnitEvent z
    exact basicEntryUniformSupportEvent_mem_allInnerFrequencyUnitEvent B A W z
      (fullEntryEvent_mem_basicEntryUniformSupportEvent B A W H z hz)
  have hinitialEnergy :=
    fullEntryEvent_sum_sq_decoded_hiddenCoordinateCompactifiedChord_le B A W H z hz x y
  have hinitial :
      ‖hiddenCurveCompactifiedDividedDifferenceEuclideanVector (decodeInitialization z).1
        (decodeInitialization z).2 x y‖ ≤ Real.sqrt ((r : ℝ) * ((n : ℝ) * H) ^ 2) := by
    rw [norm_hiddenCurveCompactifiedDividedDifferenceEuclideanVector]
    exact Real.sqrt_le_sqrt hinitialEnergy
  exact
    initialHiddenKickCompactifiedChordScoreEnergyAtLeast_firstKick_hiddenChordEnergy_lower
      z htarget hn expansion x y q (Real.sqrt ((r : ℝ) * ((n : ℝ) * H) ^ 2)) hfrequency hq
      hinitial hscore hmargin

/-- Full entry turns an upper exact compactified-score energy into an upper
post-kick compactified hidden-chord energy with the same initialized-row
envelope. -/
theorem
    fullEntryEvent_compactifiedScoreEnergy_upper
    {n r : ℕ} (B A W H : ℝ) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H) {target : ℝ → ℝ}
    (htarget : Continuous target) (hn : n ≠ 0) (expansion x y q : ℝ)
    (hscore : initialHiddenKickCompactifiedChordScoreEnergyAtMost
      (nonAmplitudeEnvironmentTuple n r z) target
      (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y q) :
    ∑ i, (hiddenCurveCompactifiedDividedDifference (decodeInitialization z).1
      (simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target)
        (etaKick n r expansion)) x y i) ^ 2 ≤
      (Real.sqrt ((r : ℝ) * ((n : ℝ) * H) ^ 2) +
        Real.sqrt (r : ℝ) * |expansion| * Real.sqrt q) ^ 2 := by
  have hfrequency : ∀ j, |(decodeInitialization z).1.innerFrequency j| ≤ 1 := by
    apply decodeInitialization_innerFrequency_abs_le_one_of_mem_allInnerFrequencyUnitEvent z
    exact basicEntryUniformSupportEvent_mem_allInnerFrequencyUnitEvent B A W z
      (fullEntryEvent_mem_basicEntryUniformSupportEvent B A W H z hz)
  have hinitialEnergy :=
    fullEntryEvent_sum_sq_decoded_hiddenCoordinateCompactifiedChord_le B A W H z hz x y
  have hinitial :
      ‖hiddenCurveCompactifiedDividedDifferenceEuclideanVector (decodeInitialization z).1
        (decodeInitialization z).2 x y‖ ≤ Real.sqrt ((r : ℝ) * ((n : ℝ) * H) ^ 2) := by
    rw [norm_hiddenCurveCompactifiedDividedDifferenceEuclideanVector]
    exact Real.sqrt_le_sqrt hinitialEnergy
  let post := hiddenCurveCompactifiedDividedDifferenceEuclideanVector (decodeInitialization z).1
    (simultaneousStep (decodeInitialization z).2
      (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target)
      (etaKick n r expansion)) x y
  have hpost : ‖post‖ ≤
      Real.sqrt ((r : ℝ) * ((n : ℝ) * H) ^ 2) +
        Real.sqrt (r : ℝ) * |expansion| * Real.sqrt q := by
    simpa only [post] using
      initialHiddenKickCompactifiedChordScoreEnergyAtMost_firstKick_hiddenChordEnergy_upper
        z htarget hn expansion x y q (Real.sqrt ((r : ℝ) * ((n : ℝ) * H) ^ 2)) hfrequency
        hinitial hscore
  have hsum_nonneg : 0 ≤ ∑ i,
      (hiddenCurveCompactifiedDividedDifference (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target)
          (etaKick n r expansion)) x y i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hupper_nonneg : 0 ≤
      Real.sqrt ((r : ℝ) * ((n : ℝ) * H) ^ 2) +
        Real.sqrt (r : ℝ) * |expansion| * Real.sqrt q := by
    apply add_nonneg (Real.sqrt_nonneg _)
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) (Real.sqrt_nonneg _)
  calc
    ∑ i, (hiddenCurveCompactifiedDividedDifference (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target)
          (etaKick n r expansion)) x y i) ^ 2 = ‖post‖ ^ 2 := by
      rw [norm_hiddenCurveCompactifiedDividedDifferenceEuclideanVector]
      exact (Real.sq_sqrt hsum_nonneg).symm
    _ ≤ (Real.sqrt ((r : ℝ) * ((n : ℝ) * H) ^ 2) +
        Real.sqrt (r : ℝ) * |expansion| * Real.sqrt q) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg post) hupper_nonneg).mpr hpost

end

end MMNNTrain
