import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedChordScore

/-!
The deterministic bridge from the compactified first-kick score chart to the
actual hidden-coordinate displacement.

The off-diagonal statement is a literal quotient of the physical first-kick
displacement.  On the diagonal, the quotient is defined by the derivative of
that displacement.  Its differentiability is obtained from the exact
pointwise first-kick identity and the already-proved dominated derivative of
the point score; no differentiation of a gradient-update expression is
postulated.
-/

namespace MMNNTrain

noncomputable section

/-- One actual hidden-coordinate displacement after the simultaneous first
kick, relative to its initialized value. -/
def initialHiddenKickDisplacement {n r : ℕ} (z : InitializationCoordinate n r → ℝ)
    (target : ℝ → ℝ) (expansion x : ℝ) (i : Fin r) : ℝ :=
  hiddenCoordinate (decodeInitialization z).1
      (simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target)
        (etaKick n r expansion)) i x -
    initialHiddenCoordinateFromEnvironment (nonAmplitudeEnvironmentTuple n r z) i x

/-- The physical compactified first-kick displacement: its literal divided
difference away from the diagonal, and its derivative on the diagonal. -/
def initialHiddenKickDisplacementDividedDifference {n r : ℕ}
    (z : InitializationCoordinate n r → ℝ) (target : ℝ → ℝ) (expansion x y : ℝ) (i : Fin r) :
    ℝ :=
  if x = y then deriv (fun u ↦ initialHiddenKickDisplacement z target expansion u i) x
  else (initialHiddenKickDisplacement z target expansion x i -
    initialHiddenKickDisplacement z target expansion y i) / (x - y)

/-- The pointwise physical first-kick displacement is exactly the scalar
multiple of the exact point score supplied by the prescribed kick rate. -/
theorem initialHiddenKickDisplacement_eq_pointScore
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) {target : ℝ → ℝ}
    (htarget : Continuous target) (hn : n ≠ 0) (expansion x : ℝ) (i : Fin r) :
    initialHiddenKickDisplacement z target expansion x i =
      -Real.sqrt (r : ℝ) * expansion *
        initialHiddenKickPointScore (nonAmplitudeEnvironmentTuple n r z) target
          (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x i := by
  unfold initialHiddenKickDisplacement
  exact initialHiddenCoordinate_populationGradientStep_etaKick_sub_eq_score z htarget hn expansion x i

/-- The diagonal physical displacement is differentiable under the same
unit-frequency hypothesis that makes the compactified point score
differentiable. -/
theorem hasDerivAt_initialHiddenKickDisplacement
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) {target : ℝ → ℝ}
    (htarget : Continuous target) (hn : n ≠ 0) (expansion x : ℝ)
    (hfrequency : ∀ j, |(decodeInitialization z).1.innerFrequency j| ≤ 1) (i : Fin r) :
    HasDerivAt (fun u ↦ initialHiddenKickDisplacement z target expansion u i)
      (-Real.sqrt (r : ℝ) * expansion *
        initialHiddenKickCompactifiedChordScore (nonAmplitudeEnvironmentTuple n r z) target
          (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x x i) x := by
  let c : ℝ := -Real.sqrt (r : ℝ) * expansion
  have hn' : 0 < n := Nat.pos_of_ne_zero hn
  have hscore : HasDerivAt
      (fun u ↦ initialHiddenKickPointScore (nonAmplitudeEnvironmentTuple n r z) target
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 u i)
      (initialHiddenKickCompactifiedChordScore (nonAmplitudeEnvironmentTuple n r z) target
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x x i) x := by
    rw [initialHiddenKickCompactifiedChordScore_eq_kernelDerivativeScore]
    exact hasDerivAt_initialHiddenKickPointScore (nonAmplitudeEnvironmentTuple n r z) target
      (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x hn' hfrequency htarget i
  rw [show (fun u ↦ initialHiddenKickDisplacement z target expansion u i) =
      fun u ↦ c * initialHiddenKickPointScore (nonAmplitudeEnvironmentTuple n r z) target
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 u i by
        funext u
        simpa only [c] using initialHiddenKickDisplacement_eq_pointScore z htarget hn expansion u i]
  simpa only [c] using hscore.const_mul c

/-- The exact compactified hidden-kick score is the scalar-normalized
divided difference of the actual hidden-coordinate first-kick displacement.
The diagonal uses the genuine derivative from
`hasDerivAt_initialHiddenKickDisplacement`. -/
theorem initialHiddenKickDisplacementDividedDifference_eq_compactifiedChordScore
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) {target : ℝ → ℝ}
    (htarget : Continuous target) (hn : n ≠ 0) (expansion x y : ℝ)
    (hfrequency : ∀ j, |(decodeInitialization z).1.innerFrequency j| ≤ 1) (i : Fin r) :
    initialHiddenKickDisplacementDividedDifference z target expansion x y i =
      -Real.sqrt (r : ℝ) * expansion *
        initialHiddenKickCompactifiedChordScore (nonAmplitudeEnvironmentTuple n r z) target
          (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y i := by
  by_cases hxy : x = y
  · subst y
    simp only [initialHiddenKickDisplacementDividedDifference, ↓reduceIte]
    exact (hasDerivAt_initialHiddenKickDisplacement z htarget hn expansion x hfrequency i).deriv
  · rw [initialHiddenKickDisplacementDividedDifference, ite_eq_right hxy,
      initialHiddenKickDisplacement_eq_pointScore z htarget hn expansion x i,
      initialHiddenKickDisplacement_eq_pointScore z htarget hn expansion y i,
      initialHiddenKickCompactifiedChordScore_eq_pointScore_quotient
        (nonAmplitudeEnvironmentTuple n r z) target (initializationOutputAmplitudeVector n r z)
        (decodeInitialization z).1 hxy htarget i]
    ring

end

end MMNNTrain
