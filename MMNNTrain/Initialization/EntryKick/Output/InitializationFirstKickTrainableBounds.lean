import MMNNTrain.Initialization.EntryKick.Output.InitializationFirstKickHiddenParameterMovement
import MMNNTrain.Initialization.EntryKick.Output.InitializationFirstKickOutputBounds

/-!
Post-kick coordinate envelopes for every trainable block at a full-entry
initialization point.  They are only deterministic upper bounds.
-/

namespace MMNNTrain

noncomputable section

/-- A full-entry population-gradient kick keeps every hidden bias within its
entry threshold plus the explicit hidden-coordinate movement envelope. -/
theorem fullEntryEvent_abs_populationGradientStep_hiddenBias_le
    {n r : ℕ} (B A W H eta : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) (i : Fin r) :
    |(simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
        eta).hiddenBias i| ≤
      H + |eta| * ((n : ℝ) * A * W) *
        (B + (n : ℝ) * A + target.coefficientSum) := by
  have hremaining := fullEntryEvent_decoded_remainingTrainable_bounds B A W H z hz
  have hmovement := fullEntryEvent_abs_hiddenBias_populationGradientStep_sub_le
    B A W H hB hA hW z hz target eta i
  calc
    |(simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
        eta).hiddenBias i| =
        |((simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
          eta).hiddenBias i - (decodeInitialization z).2.hiddenBias i) +
          (decodeInitialization z).2.hiddenBias i| := by
          congr 1
          ring
    _ ≤ |(simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
        eta).hiddenBias i - (decodeInitialization z).2.hiddenBias i| +
        |(decodeInitialization z).2.hiddenBias i| := abs_add_le _ _
    _ ≤ |eta| * ((n : ℝ) * A * W) *
        (B + (n : ℝ) * A + target.coefficientSum) + H :=
      add_le_add hmovement (le_of_lt (hremaining.2.1 i))
    _ = H + |eta| * ((n : ℝ) * A * W) *
        (B + (n : ℝ) * A + target.coefficientSum) := by ring

/-- A full-entry population-gradient kick keeps every hidden weight within
its entry threshold plus the same hidden-coordinate movement envelope. -/
theorem fullEntryEvent_abs_populationGradientStep_hiddenWeight_le
    {n r : ℕ} (B A W H eta : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) (i : Fin r) (j : Fin n) :
    |(simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
        eta).hiddenWeight i j| ≤
      H + |eta| * ((n : ℝ) * A * W) *
        (B + (n : ℝ) * A + target.coefficientSum) := by
  have hremaining := fullEntryEvent_decoded_remainingTrainable_bounds B A W H z hz
  have hmovement := fullEntryEvent_abs_hiddenWeight_populationGradientStep_sub_le
    B A W H hB hA hW z hz target eta i j
  calc
    |(simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
        eta).hiddenWeight i j| =
        |((simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
          eta).hiddenWeight i j - (decodeInitialization z).2.hiddenWeight i j) +
          (decodeInitialization z).2.hiddenWeight i j| := by
          congr 1
          ring
    _ ≤ |(simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
        eta).hiddenWeight i j - (decodeInitialization z).2.hiddenWeight i j| +
        |(decodeInitialization z).2.hiddenWeight i j| := abs_add_le _ _
    _ ≤ |eta| * ((n : ℝ) * A * W) *
        (B + (n : ℝ) * A + target.coefficientSum) + H :=
      add_le_add hmovement (le_of_lt (hremaining.2.2 i j))
    _ = H + |eta| * ((n : ℝ) * A * W) *
        (B + (n : ℝ) * A + target.coefficientSum) := by ring

/-- The four trainable blocks of a full-entry sample have the corresponding
post-kick coordinate envelopes in one reusable package. -/
theorem fullEntryEvent_populationGradientStep_trainable_coordinate_bounds
    {n r : ℕ} (B A W H eta : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) :
    |(simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
        eta).outputBias| ≤ B + |eta| * (B + (n : ℝ) * A + target.coefficientSum) ∧
      (∀ k, |(simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
        eta).outputAmplitude k| ≤ A + |eta| *
          (B + (n : ℝ) * A + target.coefficientSum)) ∧
      (∀ i, |(simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
        eta).hiddenBias i| ≤ H + |eta| * ((n : ℝ) * A * W) *
          (B + (n : ℝ) * A + target.coefficientSum)) ∧
      ∀ i j, |(simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
        eta).hiddenWeight i j| ≤ H + |eta| * ((n : ℝ) * A * W) *
          (B + (n : ℝ) * A + target.coefficientSum) := by
  refine ⟨fullEntryEvent_abs_populationGradientStep_outputBias_le
    B A W H eta hB hA z hz target, ?_, ?_, ?_⟩
  · intro k
    exact fullEntryEvent_abs_populationGradientStep_outputAmplitude_le
      B A W H eta hB hA z hz target k
  · intro i
    exact fullEntryEvent_abs_populationGradientStep_hiddenBias_le
      B A W H eta hB hA hW z hz target i
  · intro i j
    exact fullEntryEvent_abs_populationGradientStep_hiddenWeight_le
      B A W H eta hB hA hW z hz target i j

end

end MMNNTrain
