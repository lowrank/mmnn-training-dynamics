import MMNNTrain.Initialization.EntryKick.Fields.InitializationFirstKickScoreEnergy

/-!
Deterministic transfer from a lower exact score-energy section to the radial
energy of the first hidden kick.

The predicates below are deliberately pointwise statements about the actual
quadratic score.  They carry no conditional-Gaussian, covariance, or
probability assertion.
-/

namespace MMNNTrain

noncomputable section

/-- A point section has exact hidden-kick score energy at least `q`. -/
def initialHiddenKickPointScoreEnergyAtLeast {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ) (a : Fin n → ℝ)
    (fixed : FixedParameters n r) (x q : ℝ) : Prop :=
  q ≤ ∑ i, (initialHiddenKickPointScore e target a fixed x i) ^ 2

/-- A compactified chord section has exact hidden-kick score energy at least
`q`. -/
def initialHiddenKickChordScoreEnergyAtLeast {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ) (a : Fin n → ℝ)
    (fixed : FixedParameters n r) (x y q : ℝ) : Prop :=
  q ≤ ∑ i, (initialHiddenKickChordScore e target a fixed x y i) ^ 2

/-- A lower exact point-score energy bound transfers to a lower squared
radial displacement bound for the simultaneous first hidden kick. -/
theorem initialHiddenKickPointScoreEnergyAtLeast_firstKick_displacementEnergy
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) {target : ℝ → ℝ}
    (htarget : Continuous target) (hn : n ≠ 0) (expansion x q : ℝ)
    (hscore : initialHiddenKickPointScoreEnergyAtLeast
      (nonAmplitudeEnvironmentTuple n r z) target
      (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x q) :
    (r : ℝ) * expansion ^ 2 * q ≤
      ∑ i, (hiddenCoordinate (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target)
            (etaKick n r expansion)) i x -
        initialHiddenCoordinateFromEnvironment (nonAmplitudeEnvironmentTuple n r z) i x) ^ 2 := by
  rw [sum_sq_initialHiddenCoordinate_populationGradientStep_etaKick_sub_eq
    z htarget hn expansion x]
  exact mul_le_mul_of_nonneg_left hscore
    (mul_nonneg (Nat.cast_nonneg r) (sq_nonneg expansion))

/-- The same lower-shell handoff holds for the exact chord score, without any
differentiation-under-the-integral assertion. -/
theorem initialHiddenKickChordScoreEnergyAtLeast_firstKick_displacementEnergy
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) {target : ℝ → ℝ}
    (htarget : Continuous target) (hn : n ≠ 0) (expansion x y q : ℝ)
    (hscore : initialHiddenKickChordScoreEnergyAtLeast
      (nonAmplitudeEnvironmentTuple n r z) target
      (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y q) :
    (r : ℝ) * expansion ^ 2 * q ≤
      ∑ i, ((hiddenCoordinate (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target)
            (etaKick n r expansion)) i x -
        hiddenCoordinate (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target)
            (etaKick n r expansion)) i y) -
        (initialHiddenCoordinateFromEnvironment (nonAmplitudeEnvironmentTuple n r z) i x -
          initialHiddenCoordinateFromEnvironment (nonAmplitudeEnvironmentTuple n r z) i y)) ^ 2 := by
  rw [sum_sq_initialHiddenCoordinate_populationGradientStep_etaKick_chord_sub_eq
    z htarget hn expansion x y]
  exact mul_le_mul_of_nonneg_left hscore
    (mul_nonneg (Nat.cast_nonneg r) (sq_nonneg expansion))

end

end MMNNTrain
