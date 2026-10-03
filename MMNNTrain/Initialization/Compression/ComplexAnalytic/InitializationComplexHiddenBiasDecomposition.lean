import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexHiddenFixedPointTail

/-!
Deterministic reinsertion of the initialized hidden bias into a centred
complex hidden coordinate.  This is a purely algebraic bridge for combining
centred complex disk envelopes with a separately controlled hidden bias.
-/

namespace MMNNTrain

noncomputable section

/-- For decoded initialized parameters, the full complex hidden coordinate is
the centred complex coordinate plus its real hidden bias. -/
theorem complexHiddenCoordinate_decoded_eq_initializationCentered_add_hiddenBias
    {n r : ℕ} (fixed : FixedParameters n r) (i : Fin r) (ζ : ℂ)
    (z : InitializationCoordinate n r → ℝ) :
    complexHiddenCoordinate fixed (decodeInitialization z).2 i ζ =
      initializationCenteredComplexHiddenCoordinate fixed i ζ z +
        (decodeInitialization z).2.hiddenBias i := by
  unfold initializationCenteredComplexHiddenCoordinate
  ring

/-- The corresponding deterministic norm bound separates a centred complex
hidden-coordinate envelope from the absolute hidden-bias contribution. -/
theorem norm_complexHiddenCoordinate_decoded_le_initializationCentered_add_abs_hiddenBias
    {n r : ℕ} (fixed : FixedParameters n r) (i : Fin r) (ζ : ℂ)
    (z : InitializationCoordinate n r → ℝ) :
    ‖complexHiddenCoordinate fixed (decodeInitialization z).2 i ζ‖ ≤
      ‖initializationCenteredComplexHiddenCoordinate fixed i ζ z‖ +
        |(decodeInitialization z).2.hiddenBias i| := by
  rw [complexHiddenCoordinate_decoded_eq_initializationCentered_add_hiddenBias]
  simpa only [Complex.norm_real, Real.norm_eq_abs] using
    (norm_add_le
      (initializationCenteredComplexHiddenCoordinate fixed i ζ z)
      ((decodeInitialization z).2.hiddenBias i : ℂ))

end

end MMNNTrain
