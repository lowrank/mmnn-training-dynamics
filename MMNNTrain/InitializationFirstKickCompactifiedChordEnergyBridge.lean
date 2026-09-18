import MMNNTrain.InitializationPostKickCompactifiedScoreEnergy

/-!
Deterministic compactified-chord energy transfer for the exact first hidden
kick.

The compactified score uses the genuine derivative on the diagonal and the
literal divided difference off it.  This file turns any lower energy estimate
for that score into the corresponding lower energy of the post-kick hidden
curve, after subtracting its initialized compactified chord.  No probability
or Gaussian assertion is made here.
-/

namespace MMNNTrain

noncomputable section

local notation "postKickCompactifiedChord_ge_score_sub" =>
  initializationPostFirstKickHiddenCurveCompactifiedDividedDifferenceEuclideanVector_ge_score_sub

local notation "postKickCompactifiedChord_eq_initial_add_score" =>
  initializationPostFirstKickHiddenCurveCompactifiedDividedDifferenceEuclideanVector_eq

/-- A compactified chord section has exact first-kick score energy at least
`q`.  Unlike an unnormalised chord difference, this is the score chart used
for the derivative branch and for uniform shell geometry. -/
def initialHiddenKickCompactifiedChordScoreEnergyAtLeast {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ) (a : Fin n → ℝ)
    (fixed : FixedParameters n r) (x y q : ℝ) : Prop :=
  q ≤ ∑ i, (initialHiddenKickCompactifiedChordScore e target a fixed x y i) ^ 2

/-- A compactified chord section has exact first-kick score energy at most
`q`.  Together with the lower predicate, this is the deterministic input for
two-sided compactified hidden-curve geometry. -/
def initialHiddenKickCompactifiedChordScoreEnergyAtMost {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ) (a : Fin n → ℝ)
    (fixed : FixedParameters n r) (x y q : ℝ) : Prop :=
  ∑ i, (initialHiddenKickCompactifiedChordScore e target a fixed x y i) ^ 2 ≤ q

/-- The Euclidean compactified hidden-chord vector has its literal finite-row
root energy. -/
theorem norm_hiddenCurveCompactifiedDividedDifferenceEuclideanVector {n r : ℕ}
    (fixed : FixedParameters n r) (trainable : TrainableParameters n r) (x y : ℝ) :
    ‖hiddenCurveCompactifiedDividedDifferenceEuclideanVector fixed trainable x y‖ =
      Real.sqrt (∑ i, (hiddenCurveCompactifiedDividedDifference fixed trainable x y i) ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp [hiddenCurveCompactifiedDividedDifferenceEuclideanVector, Real.norm_eq_abs, sq_abs]

/-- A lower compactified-score energy gives a lower post-kick compactified
hidden-chord norm after paying the initial compactified-chord norm. -/
theorem
    initialHiddenKickCompactifiedChordScoreEnergyAtLeast_firstKick_hiddenChordEnergy_sqrt_lower
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) {target : ℝ → ℝ}
    (htarget : Continuous target) (hn : n ≠ 0) (expansion x y q initialBound : ℝ)
    (hfrequency : ∀ j, |(decodeInitialization z).1.innerFrequency j| ≤ 1)
    (hq : 0 ≤ q)
    (hinitial :
      ‖hiddenCurveCompactifiedDividedDifferenceEuclideanVector (decodeInitialization z).1
        (decodeInitialization z).2 x y‖ ≤ initialBound)
    (hscore : initialHiddenKickCompactifiedChordScoreEnergyAtLeast
      (nonAmplitudeEnvironmentTuple n r z) target
      (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y q) :
    Real.sqrt (r : ℝ) * |expansion| * Real.sqrt q - initialBound ≤
      ‖hiddenCurveCompactifiedDividedDifferenceEuclideanVector (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target)
          (etaKick n r expansion)) x y‖ := by
  let score := initialHiddenKickCompactifiedChordScoreEuclideanVector
    (nonAmplitudeEnvironmentTuple n r z) target (initializationOutputAmplitudeVector n r z)
      (decodeInitialization z).1 x y
  let initial := hiddenCurveCompactifiedDividedDifferenceEuclideanVector (decodeInitialization z).1
    (decodeInitialization z).2 x y
  let post := hiddenCurveCompactifiedDividedDifferenceEuclideanVector (decodeInitialization z).1
    (simultaneousStep (decodeInitialization z).2
      (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target)
      (etaKick n r expansion)) x y
  have hscoreRoot : Real.sqrt q ≤ ‖score‖ := by
    rw [norm_initialHiddenKickCompactifiedChordScoreEuclideanVector]
    exact Real.sqrt_le_sqrt hscore
  have hscale : Real.sqrt (r : ℝ) * |expansion| * Real.sqrt q ≤
      Real.sqrt (r : ℝ) * |expansion| * ‖score‖ := by
    exact mul_le_mul_of_nonneg_left hscoreRoot
      (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
  have hpost : Real.sqrt (r : ℝ) * |expansion| * ‖score‖ - ‖initial‖ ≤ ‖post‖ := by
    simpa only [score, initial, post] using
      postKickCompactifiedChord_ge_score_sub z htarget hn expansion x y hfrequency
  have hinitial' : ‖initial‖ ≤ initialBound := by
    simpa only [initial] using hinitial
  linarith

/-- Under a nonnegative displayed margin, the compactified score lower bound
also yields the finite-row squared energy form used by shell certificates. -/
theorem
    initialHiddenKickCompactifiedChordScoreEnergyAtLeast_firstKick_hiddenChordEnergy_lower
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) {target : ℝ → ℝ}
    (htarget : Continuous target) (hn : n ≠ 0) (expansion x y q initialBound : ℝ)
    (hfrequency : ∀ j, |(decodeInitialization z).1.innerFrequency j| ≤ 1)
    (hq : 0 ≤ q)
    (hinitial :
      ‖hiddenCurveCompactifiedDividedDifferenceEuclideanVector (decodeInitialization z).1
        (decodeInitialization z).2 x y‖ ≤ initialBound)
    (hscore : initialHiddenKickCompactifiedChordScoreEnergyAtLeast
      (nonAmplitudeEnvironmentTuple n r z) target
      (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y q)
    (hmargin : 0 ≤ Real.sqrt (r : ℝ) * |expansion| * Real.sqrt q - initialBound) :
    (Real.sqrt (r : ℝ) * |expansion| * Real.sqrt q - initialBound) ^ 2 ≤
      ∑ i, (hiddenCurveCompactifiedDividedDifference (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target)
          (etaKick n r expansion)) x y i) ^ 2 := by
  have hroot :=
    initialHiddenKickCompactifiedChordScoreEnergyAtLeast_firstKick_hiddenChordEnergy_sqrt_lower
      z htarget hn expansion x y q initialBound hfrequency hq hinitial hscore
  let post := hiddenCurveCompactifiedDividedDifferenceEuclideanVector (decodeInitialization z).1
    (simultaneousStep (decodeInitialization z).2
      (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target)
      (etaKick n r expansion)) x y
  have hsum_nonneg : 0 ≤ ∑ i,
      (hiddenCurveCompactifiedDividedDifference (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target)
          (etaKick n r expansion)) x y i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq := (sq_le_sq₀ hmargin (norm_nonneg post)).mpr (by
    simpa only [post] using hroot)
  calc
    (Real.sqrt (r : ℝ) * |expansion| * Real.sqrt q - initialBound) ^ 2 ≤
        ‖post‖ ^ 2 := hsq
    _ = ∑ i, (hiddenCurveCompactifiedDividedDifference (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target)
          (etaKick n r expansion)) x y i) ^ 2 := by
      rw [norm_hiddenCurveCompactifiedDividedDifferenceEuclideanVector]
      exact Real.sq_sqrt hsum_nonneg

/-- An upper compactified-score energy bound gives the corresponding upper
post-kick compactified hidden-chord norm after adding the initialized chord. -/
theorem
    initialHiddenKickCompactifiedChordScoreEnergyAtMost_firstKick_hiddenChordEnergy_upper
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) {target : ℝ → ℝ}
    (htarget : Continuous target) (hn : n ≠ 0) (expansion x y q initialBound : ℝ)
    (hfrequency : ∀ j, |(decodeInitialization z).1.innerFrequency j| ≤ 1)
    (hinitial :
      ‖hiddenCurveCompactifiedDividedDifferenceEuclideanVector (decodeInitialization z).1
        (decodeInitialization z).2 x y‖ ≤ initialBound)
    (hscore : initialHiddenKickCompactifiedChordScoreEnergyAtMost
      (nonAmplitudeEnvironmentTuple n r z) target
      (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y q) :
    ‖hiddenCurveCompactifiedDividedDifferenceEuclideanVector (decodeInitialization z).1
      (simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target)
        (etaKick n r expansion)) x y‖ ≤
      initialBound + Real.sqrt (r : ℝ) * |expansion| * Real.sqrt q := by
  let score := initialHiddenKickCompactifiedChordScoreEuclideanVector
    (nonAmplitudeEnvironmentTuple n r z) target (initializationOutputAmplitudeVector n r z)
      (decodeInitialization z).1 x y
  let initial := hiddenCurveCompactifiedDividedDifferenceEuclideanVector (decodeInitialization z).1
    (decodeInitialization z).2 x y
  let post := hiddenCurveCompactifiedDividedDifferenceEuclideanVector (decodeInitialization z).1
    (simultaneousStep (decodeInitialization z).2
      (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target)
      (etaKick n r expansion)) x y
  have hscoreRoot : ‖score‖ ≤ Real.sqrt q := by
    rw [norm_initialHiddenKickCompactifiedChordScoreEuclideanVector]
    exact Real.sqrt_le_sqrt hscore
  have hpost : ‖post‖ ≤ ‖initial‖ + Real.sqrt (r : ℝ) * |expansion| * ‖score‖ := by
    rw [show post = initial + (-Real.sqrt (r : ℝ) * expansion) • score by
      simpa only [post, initial, score] using
        postKickCompactifiedChord_eq_initial_add_score z htarget hn expansion x y hfrequency]
    calc
      ‖initial + (-Real.sqrt (r : ℝ) * expansion) • score‖ ≤
          ‖initial‖ + ‖(-Real.sqrt (r : ℝ) * expansion) • score‖ := norm_add_le _ _
      _ = ‖initial‖ + Real.sqrt (r : ℝ) * |expansion| * ‖score‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_mul,
          abs_of_nonneg (Real.sqrt_nonneg _)]
        ring
  have hinitial' : ‖initial‖ ≤ initialBound := by
    simpa only [initial] using hinitial
  calc
    ‖post‖ ≤ ‖initial‖ + Real.sqrt (r : ℝ) * |expansion| * ‖score‖ := hpost
    _ ≤ initialBound + Real.sqrt (r : ℝ) * |expansion| * Real.sqrt q := by
      gcongr
      exact hscoreRoot

end

end MMNNTrain
