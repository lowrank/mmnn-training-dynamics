import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationAmplitudeKickRate

/-!
The exact finite-dimensional score which drives the first hidden kick.

This is a deterministic interface only.  A future conditional Gaussian
anti-concentration argument must provide its lower bound uniformly over the
point and chord sections; the identities here transfer such a bound to the
actual simultaneous update without freezing the residual.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- One coordinate of the exact initialized hidden-kick score against a
source section.  Both the residual and the response retain their full
dependence on the initialized output-amplitude block. -/
def initialHiddenKickScore {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (target : ℝ → ℝ) (a : Fin n → ℝ) (v : ℝ → ℝ) (i : Fin r) : ℝ :=
  ∫ y,
    (initialResidualOffset e target y + initialOutputAmplitudeLinearMap e y a) *
      initialHiddenResponseLinearMap e i y a * v y
      ∂normalizedIntervalMeasure

/-- The exact point-section score appearing in the first hidden kick. -/
def initialHiddenKickPointScore {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (target : ℝ → ℝ) (a : Fin n → ℝ) (fixed : FixedParameters n r)
    (x : ℝ) (i : Fin r) : ℝ :=
  initialHiddenKickScore e target a (innerKernel fixed x) i

/-- The exact compactified-chord score, written as the difference of point
scores so no unproved differentiation-under-the-integral theorem is used. -/
def initialHiddenKickChordScore {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (target : ℝ → ℝ) (a : Fin n → ℝ) (fixed : FixedParameters n r)
    (x y : ℝ) (i : Fin r) : ℝ :=
  initialHiddenKickPointScore e target a fixed x i -
    initialHiddenKickPointScore e target a fixed y i

/-- At the designated first-step rate, the exact point score is precisely
the normalized hidden-coordinate displacement coefficient. -/
theorem initialHiddenCoordinate_populationGradientStep_etaKick_sub_eq_score
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) {target : ℝ → ℝ}
    (htarget : Continuous target) (hn : n ≠ 0) (expansion x : ℝ) (i : Fin r) :
    hiddenCoordinate (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target)
          (etaKick n r expansion)) i x -
      initialHiddenCoordinateFromEnvironment (nonAmplitudeEnvironmentTuple n r z) i x =
      -Real.sqrt (r : ℝ) * expansion *
        initialHiddenKickPointScore (nonAmplitudeEnvironmentTuple n r z) target
          (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x i := by
  rw [initialHiddenCoordinate_populationGradientStep_etaKick_eq_amplitudeFields
    z htarget hn expansion x i]
  simp only [initialHiddenKickPointScore, initialHiddenKickScore]
  ring

/-- Squared Euclidean energy of the actual point displacement at the first
kick.  This is the deterministic lower-bound handoff from the adaptive score
field to shell geometry. -/
theorem sum_sq_initialHiddenCoordinate_populationGradientStep_etaKick_sub_eq
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) {target : ℝ → ℝ}
    (htarget : Continuous target) (hn : n ≠ 0) (expansion x : ℝ) :
    (∑ i, (hiddenCoordinate (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target)
          (etaKick n r expansion)) i x -
      initialHiddenCoordinateFromEnvironment (nonAmplitudeEnvironmentTuple n r z) i x) ^ 2) =
      (r : ℝ) * expansion ^ 2 *
        ∑ i, (initialHiddenKickPointScore (nonAmplitudeEnvironmentTuple n r z) target
          (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x i) ^ 2 := by
  have hsqrt : Real.sqrt (r : ℝ) ^ 2 = (r : ℝ) :=
    Real.sq_sqrt (Nat.cast_nonneg r)
  calc
    (∑ i, (hiddenCoordinate (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target)
          (etaKick n r expansion)) i x -
      initialHiddenCoordinateFromEnvironment (nonAmplitudeEnvironmentTuple n r z) i x) ^ 2) =
        ∑ i, ((Real.sqrt (r : ℝ) * expansion) ^ 2 *
          (initialHiddenKickPointScore (nonAmplitudeEnvironmentTuple n r z) target
            (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x i) ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [initialHiddenCoordinate_populationGradientStep_etaKick_sub_eq_score
        z htarget hn expansion x i]
      ring
    _ = ∑ i, ((r : ℝ) * expansion ^ 2 *
          (initialHiddenKickPointScore (nonAmplitudeEnvironmentTuple n r z) target
            (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x i) ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_pow, hsqrt]
    _ = (r : ℝ) * expansion ^ 2 *
        ∑ i, (initialHiddenKickPointScore (nonAmplitudeEnvironmentTuple n r z) target
          (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x i) ^ 2 := by
      rw [Finset.mul_sum]

/-- The actual first-kick chord displacement is the difference of the two
point scores.  This avoids pretending that a compactified divided difference
has already been differentiated under the normalized integral. -/
theorem initialHiddenCoordinate_populationGradientStep_etaKick_chord_sub_eq_score
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) {target : ℝ → ℝ}
    (htarget : Continuous target) (hn : n ≠ 0) (expansion x y : ℝ) (i : Fin r) :
    (hiddenCoordinate (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target)
          (etaKick n r expansion)) i x -
      hiddenCoordinate (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target)
          (etaKick n r expansion)) i y) -
      (initialHiddenCoordinateFromEnvironment (nonAmplitudeEnvironmentTuple n r z) i x -
        initialHiddenCoordinateFromEnvironment (nonAmplitudeEnvironmentTuple n r z) i y) =
      -Real.sqrt (r : ℝ) * expansion *
        initialHiddenKickChordScore (nonAmplitudeEnvironmentTuple n r z) target
          (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y i := by
  calc
    (hiddenCoordinate (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target)
          (etaKick n r expansion)) i x -
      hiddenCoordinate (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target)
          (etaKick n r expansion)) i y) -
      (initialHiddenCoordinateFromEnvironment (nonAmplitudeEnvironmentTuple n r z) i x -
        initialHiddenCoordinateFromEnvironment (nonAmplitudeEnvironmentTuple n r z) i y) =
      (hiddenCoordinate (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target)
          (etaKick n r expansion)) i x -
        initialHiddenCoordinateFromEnvironment (nonAmplitudeEnvironmentTuple n r z) i x) -
      (hiddenCoordinate (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target)
          (etaKick n r expansion)) i y -
        initialHiddenCoordinateFromEnvironment (nonAmplitudeEnvironmentTuple n r z) i y) := by ring
    _ = -Real.sqrt (r : ℝ) * expansion *
        initialHiddenKickChordScore (nonAmplitudeEnvironmentTuple n r z) target
          (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y i := by
      rw [initialHiddenCoordinate_populationGradientStep_etaKick_sub_eq_score
        z htarget hn expansion x i,
        initialHiddenCoordinate_populationGradientStep_etaKick_sub_eq_score
          z htarget hn expansion y i]
      simp only [initialHiddenKickChordScore]
      ring

/-- Squared Euclidean energy of an actual first-kick chord displacement. -/
theorem sum_sq_initialHiddenCoordinate_populationGradientStep_etaKick_chord_sub_eq
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) {target : ℝ → ℝ}
    (htarget : Continuous target) (hn : n ≠ 0) (expansion x y : ℝ) :
    (∑ i, ((hiddenCoordinate (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target)
          (etaKick n r expansion)) i x -
      hiddenCoordinate (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target)
          (etaKick n r expansion)) i y) -
      (initialHiddenCoordinateFromEnvironment (nonAmplitudeEnvironmentTuple n r z) i x -
        initialHiddenCoordinateFromEnvironment (nonAmplitudeEnvironmentTuple n r z) i y)) ^ 2) =
      (r : ℝ) * expansion ^ 2 *
        ∑ i, (initialHiddenKickChordScore (nonAmplitudeEnvironmentTuple n r z) target
          (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y i) ^ 2 := by
  have hsqrt : Real.sqrt (r : ℝ) ^ 2 = (r : ℝ) :=
    Real.sq_sqrt (Nat.cast_nonneg r)
  calc
    (∑ i, ((hiddenCoordinate (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target)
          (etaKick n r expansion)) i x -
      hiddenCoordinate (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target)
          (etaKick n r expansion)) i y) -
      (initialHiddenCoordinateFromEnvironment (nonAmplitudeEnvironmentTuple n r z) i x -
        initialHiddenCoordinateFromEnvironment (nonAmplitudeEnvironmentTuple n r z) i y)) ^ 2) =
        ∑ i, ((Real.sqrt (r : ℝ) * expansion) ^ 2 *
          (initialHiddenKickChordScore (nonAmplitudeEnvironmentTuple n r z) target
            (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y i) ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [initialHiddenCoordinate_populationGradientStep_etaKick_chord_sub_eq_score
        z htarget hn expansion x y i]
      ring
    _ = ∑ i, ((r : ℝ) * expansion ^ 2 *
          (initialHiddenKickChordScore (nonAmplitudeEnvironmentTuple n r z) target
            (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y i) ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_pow, hsqrt]
    _ = (r : ℝ) * expansion ^ 2 *
        ∑ i, (initialHiddenKickChordScore (nonAmplitudeEnvironmentTuple n r z) target
          (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y i) ^ 2 := by
      rw [Finset.mul_sum]

end

end MMNNTrain
