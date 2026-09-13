import MMNNTrain.HiddenCurveLipschitz
import MMNNTrain.InitializationFirstKickTrainableBounds
import MMNNTrain.InitializationFullEntryChord

/-!
Deterministic source-chord control immediately after the first exact
population-gradient kick.  This supplies only the upper-chord side of the
entry-shell bookkeeping; the shell's lower geometry remains probabilistic.
-/

namespace MMNNTrain

noncomputable section

/-- On the full initialization entry event, each post-kick hidden coordinate
has the source-chord envelope obtained by inserting its first-kick parameter
bound into the existing unit-frequency chord estimate. -/
theorem fullEntryEvent_abs_populationGradientStep_hiddenCoordinate_sub_le
    {n r : ℕ} (B A W H eta : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) (i : Fin r) (x y : ℝ) :
    |hiddenCoordinate (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
          eta) i x -
      hiddenCoordinate (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
          eta) i y| ≤
      (n : ℝ) *
        (H + |eta| * ((n : ℝ) * A * W) *
          (B + (n : ℝ) * A + target.coefficientSum)) * |x - y| := by
  let updated := simultaneousStep (decodeInitialization z).2
    (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval) eta
  let envelope : ℝ := H + |eta| * ((n : ℝ) * A * W) *
    (B + (n : ℝ) * A + target.coefficientSum)
  have hfrequency : ∀ j, |(decodeInitialization z).1.innerFrequency j| ≤ 1 := by
    apply decodeInitialization_innerFrequency_abs_le_one_of_mem_allInnerFrequencyUnitEvent z
    exact basicEntryUniformSupportEvent_mem_allInnerFrequencyUnitEvent B A W z
      (fullEntryEvent_mem_basicEntryUniformSupportEvent B A W H z hz)
  have hweight (j : Fin n) : |updated.hiddenWeight i j| ≤ envelope := by
    simpa only [updated, envelope] using
      fullEntryEvent_abs_populationGradientStep_hiddenWeight_le
        B A W H eta hB hA hW z hz target i j
  have hsum : ∑ j, |updated.hiddenWeight i j| ≤ ∑ _j : Fin n, envelope := by
    exact Finset.sum_le_sum fun j _ => hweight j
  calc
    |hiddenCoordinate (decodeInitialization z).1 updated i x -
        hiddenCoordinate (decodeInitialization z).1 updated i y| ≤
        |x - y| * ∑ j, |updated.hiddenWeight i j| :=
      abs_hiddenCoordinate_sub_le_weighted_sum_of_abs_innerFrequency_le_one
        (decodeInitialization z).1 updated i x y hfrequency
    _ ≤ |x - y| * ∑ _j : Fin n, envelope :=
      mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    _ = (n : ℝ) * envelope * |x - y| := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
      ring

end

end MMNNTrain
