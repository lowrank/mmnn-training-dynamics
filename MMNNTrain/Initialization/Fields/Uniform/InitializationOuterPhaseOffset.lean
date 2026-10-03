import MMNNTrain.Initialization.Covariance.InitializationOuterBiasConditionalPhaseCorrelation

/-!
The part of an initialized outer phase which is independent of one selected
outer-bias coordinate.  This is a raw finite-product identity: it applies at
initialization only and does not make an adaptive conditioning claim.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The initialized outer phase for row `k`, with its own outer-bias coordinate
removed.  It is a function of the tuple of every other raw initialization
coordinate. -/
def initializationOuterPhaseOffset {n r : ℕ} (k : Fin n) (x : ℝ) :
    ((Finset.univ.erase (.outerBias k : InitializationCoordinate n r)) → ℝ) → ℝ :=
  fun u =>
    ∑ i, u ⟨.outerWeight k i, by simp⟩ *
      (u ⟨.hiddenBias i, by simp⟩ +
        ∑ j, u ⟨.hiddenWeight i j, by simp⟩ *
          Real.sin (u ⟨.innerFrequency j, by simp⟩ * x +
            u ⟨.innerPhase j, by simp⟩))

/-- The raw outer-phase offset is measurable in the remaining-coordinate
tuple. -/
theorem measurable_initializationOuterPhaseOffset {n r : ℕ} (k : Fin n) (x : ℝ) :
    Measurable (initializationOuterPhaseOffset (n := n) (r := r) k x) := by
  unfold initializationOuterPhaseOffset
  fun_prop

/-- An initialized outer feature is a sine of its phase offset plus its own
raw full-period outer-bias coordinate. -/
theorem initialization_outerFeature_eq_sin_outerPhaseOffset_add_outerBias
    {n r : ℕ} (k : Fin n) (x : ℝ) (z : InitializationCoordinate n r → ℝ) :
    outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k x =
      Real.sin
        (initializationOuterPhaseOffset k x
            (initializationOtherCoordinateTuple (.outerBias k) z) +
          z (.outerBias k)) := by
  unfold outerFeature outerPhase hiddenCurve hiddenCoordinate
    initializationOuterPhaseOffset initializationOtherCoordinateTuple
  congr 1
  simp only [decodeInitialization_outerBias, decodeInitialization_outerWeight,
    decodeInitialization_hiddenBias, decodeInitialization_hiddenWeight,
    decodeInitialization_innerFrequency, decodeInitialization_innerPhase,
    innerFeature]
  simp only [mul_add]
  rw [add_comm]

/-- Exact raw-initialization phase averaging for two evaluations in one outer
row.  The only conditioning used here is on the other *initial* coordinates. -/
theorem initialization_outerFeature_sameRow_correlation
    {n r : ℕ} (k : Fin n) (x y : ℝ) :
    (∫ z, outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k x *
      outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k y
      ∂(initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))) =
      ∫ z, Real.cos
        (initializationOuterPhaseOffset k x
            (initializationOtherCoordinateTuple (.outerBias k) z) -
          initializationOuterPhaseOffset k y
            (initializationOtherCoordinateTuple (.outerBias k) z)) / 2
        ∂(initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)) := by
  simp_rw [initialization_outerFeature_eq_sin_outerPhaseOffset_add_outerBias]
  exact initialization_outerBias_conditional_sin_correlation k
    (initializationOuterPhaseOffset k x) (initializationOuterPhaseOffset k y)
    (measurable_initializationOuterPhaseOffset k x)
    (measurable_initializationOuterPhaseOffset k y)

end

end MMNNTrain
