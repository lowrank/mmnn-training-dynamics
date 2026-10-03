import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedHiddenKickBridge

/-!
The diagonal-aware compactified chord of the literal hidden curve after the
first kick.

This is a deterministic algebraic bridge.  It identifies the full post-kick
compactified chord with its initialized chord plus the already-defined
physical displacement chord, including the derivative branch on the diagonal.
No shell, concentration, or approximation assumption is introduced here.
-/

namespace MMNNTrain

noncomputable section

/-- The literal compactified divided difference of one hidden coordinate:
the genuine derivative on the diagonal and the chord quotient off it. -/
def hiddenCoordinateCompactifiedDividedDifference {n r : ℕ} (fixed : FixedParameters n r)
    (trainable : TrainableParameters n r) (i : Fin r) (x y : ℝ) : ℝ :=
  if x = y then deriv (hiddenCoordinate fixed trainable i) x
  else (hiddenCoordinate fixed trainable i x - hiddenCoordinate fixed trainable i y) / (x - y)

/-- Every finite hidden coordinate has its explicit source derivative. -/
theorem hasDerivAt_hiddenCoordinate {n r : ℕ} (fixed : FixedParameters n r)
    (trainable : TrainableParameters n r) (i : Fin r) (x : ℝ) :
    HasDerivAt (hiddenCoordinate fixed trainable i)
      (∑ j, trainable.hiddenWeight i j *
        (fixed.innerFrequency j *
          Real.cos (fixed.innerFrequency j * x + fixed.innerPhase j))) x := by
  have hsum : HasDerivAt
      (fun u ↦ ∑ j, trainable.hiddenWeight i j * innerFeature fixed j u)
      (∑ j, trainable.hiddenWeight i j *
        (fixed.innerFrequency j *
          Real.cos (fixed.innerFrequency j * x + fixed.innerPhase j))) x := by
    exact HasDerivAt.fun_sum fun j _ ↦
      (hasDerivAt_innerFeature fixed j x).const_mul (trainable.hiddenWeight i j)
  change HasDerivAt
    (fun u ↦ trainable.hiddenBias i +
      ∑ j, trainable.hiddenWeight i j * innerFeature fixed j u) _ x
  exact hsum.const_add (trainable.hiddenBias i)

/-- The coordinatewise compactified divided difference of the finite hidden
curve. -/
def hiddenCurveCompactifiedDividedDifference {n r : ℕ} (fixed : FixedParameters n r)
    (trainable : TrainableParameters n r) (x y : ℝ) : Fin r → ℝ :=
  fun i ↦ hiddenCoordinateCompactifiedDividedDifference fixed trainable i x y

/-- The literal first-kick displacement is post-kick hidden coordinate minus
its initialized hidden coordinate. -/
theorem initialHiddenKickDisplacement_eq_post_sub_initial
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) (target : ℝ → ℝ)
    (expansion x : ℝ) (i : Fin r) :
    initialHiddenKickDisplacement z target expansion x i =
      hiddenCoordinate (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target)
            (etaKick n r expansion)) i x -
        hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x := by
  unfold initialHiddenKickDisplacement
  rw [initialHiddenCoordinateFromEnvironment_nonAmplitudeEnvironmentTuple]

/-- The literal post-first-kick compactified hidden-coordinate chord is the
initialized chord plus the physical compactified displacement chord. -/
theorem initializationPostFirstKickHiddenCoordinateCompactifiedDividedDifference_eq
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) (target : ℝ → ℝ)
    (expansion x y : ℝ) (i : Fin r) :
    hiddenCoordinateCompactifiedDividedDifference (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target)
          (etaKick n r expansion)) i x y =
      hiddenCoordinateCompactifiedDividedDifference (decodeInitialization z).1
        (decodeInitialization z).2 i x y +
        initialHiddenKickDisplacementDividedDifference z target expansion x y i := by
  by_cases hxy : x = y
  · subst y
    simp only [hiddenCoordinateCompactifiedDividedDifference, ↓reduceIte,
      initialHiddenKickDisplacementDividedDifference]
    let fixed : FixedParameters n r := (decodeInitialization z).1
    let initial : TrainableParameters n r := (decodeInitialization z).2
    let post : TrainableParameters n r := simultaneousStep initial
      (populationGradient fixed initial target) (etaKick n r expansion)
    let d : TrainableParameters n r → ℝ := fun trainable ↦
      ∑ j, trainable.hiddenWeight i j *
        (fixed.innerFrequency j * Real.cos (fixed.innerFrequency j * x + fixed.innerPhase j))
    change deriv (hiddenCoordinate fixed post i) x =
      deriv (hiddenCoordinate fixed initial i) x +
        deriv (fun u ↦ initialHiddenKickDisplacement z target expansion u i) x
    have hpost : HasDerivAt (hiddenCoordinate fixed post i) (d post) x := by
      simpa only [d] using hasDerivAt_hiddenCoordinate fixed post i x
    have hinitial : HasDerivAt (hiddenCoordinate fixed initial i) (d initial) x := by
      simpa only [d] using hasDerivAt_hiddenCoordinate fixed initial i x
    have hdisplacement : HasDerivAt
        (fun u ↦ initialHiddenKickDisplacement z target expansion u i) (d post - d initial) x := by
      rw [show (fun u ↦ initialHiddenKickDisplacement z target expansion u i) =
          fun u ↦ hiddenCoordinate fixed post i u - hiddenCoordinate fixed initial i u by
        funext u
        exact initialHiddenKickDisplacement_eq_post_sub_initial z target expansion u i]
      exact hpost.sub hinitial
    calc
      deriv (hiddenCoordinate fixed post i) x = d post := hpost.deriv
      _ = d initial + (d post - d initial) := by ring
      _ = deriv (hiddenCoordinate fixed initial i) x +
          deriv (fun u ↦ initialHiddenKickDisplacement z target expansion u i) x := by
        rw [hinitial.deriv, hdisplacement.deriv]
  · simp only [hiddenCoordinateCompactifiedDividedDifference,
      initialHiddenKickDisplacementDividedDifference, if_neg hxy,
      initialHiddenKickDisplacement_eq_post_sub_initial]
    ring

/-- Componentwise form of the full post-first-kick compactified hidden-curve
identity. -/
theorem initializationPostFirstKickHiddenCurveCompactifiedDividedDifference_eq
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) (target : ℝ → ℝ)
    (expansion x y : ℝ) :
    hiddenCurveCompactifiedDividedDifference (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target)
          (etaKick n r expansion)) x y =
      fun i ↦ hiddenCurveCompactifiedDividedDifference (decodeInitialization z).1
          (decodeInitialization z).2 x y i +
        initialHiddenKickDisplacementDividedDifference z target expansion x y i := by
  funext i
  exact initializationPostFirstKickHiddenCoordinateCompactifiedDividedDifference_eq
    z target expansion x y i

/-- With the existing compactified displacement bridge, the post-kick
compactified hidden-coordinate chord has the exact score-chart form. -/
theorem initializationPostFirstKickHiddenCoordinateCompactifiedDividedDifference_eq_score
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) {target : ℝ → ℝ}
    (htarget : Continuous target) (hn : n ≠ 0) (expansion x y : ℝ)
    (hfrequency : ∀ j, |(decodeInitialization z).1.innerFrequency j| ≤ 1) (i : Fin r) :
    hiddenCoordinateCompactifiedDividedDifference (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target)
          (etaKick n r expansion)) i x y =
      hiddenCoordinateCompactifiedDividedDifference (decodeInitialization z).1
        (decodeInitialization z).2 i x y +
        -Real.sqrt (r : ℝ) * expansion *
          initialHiddenKickCompactifiedChordScore (nonAmplitudeEnvironmentTuple n r z) target
            (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y i := by
  rw [initializationPostFirstKickHiddenCoordinateCompactifiedDividedDifference_eq,
    initialHiddenKickDisplacementDividedDifference_eq_compactifiedChordScore
      z htarget hn expansion x y hfrequency i]

end

end MMNNTrain
