import MMNNTrain.Model.Calculus.HiddenCurveLipschitz
import MMNNTrain.Initialization.EntryEvent.InitializationBasicEntryUniformChord
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryEvent
import MMNNTrain.Initialization.EntryKick.Fields.InitializationFirstKickHiddenChordEnergyBridge

/-!
Deterministic initialized hidden-chord energy on the full finite entry event.

This is only the old-curve upper input for the first-kick shell triangle
inequality; it has no lower-chord or probabilistic content.
-/

namespace MMNNTrain

noncomputable section

/-- The full finite entry event bounds the squared Euclidean energy of every
initialized hidden-coordinate chord by the coordinatewise hidden-weight
envelope. -/
theorem fullEntryEvent_sum_sq_decoded_hiddenCoordinate_sub_le
    {n r : ℕ} (B A W H : ℝ) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H) (x y : ℝ) :
    (∑ i, (hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x -
      hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i y) ^ 2) ≤
      (r : ℝ) * ((n : ℝ) * H * |x - y|) ^ 2 := by
  have hfrequency : ∀ j, |(decodeInitialization z).1.innerFrequency j| ≤ 1 := by
    apply decodeInitialization_innerFrequency_abs_le_one_of_mem_allInnerFrequencyUnitEvent z
    exact basicEntryUniformSupportEvent_mem_allInnerFrequencyUnitEvent B A W z
      (fullEntryEvent_mem_basicEntryUniformSupportEvent B A W H z hz)
  have hchord (i : Fin r) :
      |hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x -
        hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i y| ≤
        (n : ℝ) * H * |x - y| := by
    have hweight (j : Fin n) : |(decodeInitialization z).2.hiddenWeight i j| ≤ H :=
      le_of_lt ((fullEntryEvent_decoded_remainingTrainable_bounds B A W H z hz).2.2 i j)
    calc
      |hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x -
          hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i y| ≤
          |x - y| * ∑ j, |(decodeInitialization z).2.hiddenWeight i j| :=
        abs_hiddenCoordinate_sub_le_weighted_sum_of_abs_innerFrequency_le_one
          (decodeInitialization z).1 (decodeInitialization z).2 i x y hfrequency
      _ ≤ |x - y| * ∑ _j : Fin n, H :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hweight j) (abs_nonneg _)
      _ = (n : ℝ) * H * |x - y| := by
        simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
        ring
  calc
    ∑ i, (hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x -
        hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i y) ^ 2 ≤
        ∑ _i : Fin r, ((n : ℝ) * H * |x - y|) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [← sq_abs]
      exact (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans (hchord i))).mpr (hchord i)
    _ = (r : ℝ) * ((n : ℝ) * H * |x - y|) ^ 2 := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]

/-- On the full entry event, a score-energy lower section whose first kick
dominates the initialized chord envelope gives the corresponding post-kick
hidden-chord energy lower bound.  The lower score and dominance margin remain
explicit assumptions. -/
theorem fullEntryEvent_initialHiddenKickChordScoreEnergyAtLeast_firstKick_hiddenChordEnergy_lower
    {n r : ℕ} (B A W H : ℝ) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H) {target : ℝ → ℝ}
    (htarget : Continuous target) (hn : n ≠ 0) (expansion x y q : ℝ)
    (hq : 0 ≤ q)
    (hscore : initialHiddenKickChordScoreEnergyAtLeast
      (nonAmplitudeEnvironmentTuple n r z) target
      (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y q)
    (hmargin : 0 ≤ Real.sqrt ((r : ℝ) * expansion ^ 2 * q) -
      Real.sqrt ((r : ℝ) * ((n : ℝ) * H * |x - y|) ^ 2)) :
    (Real.sqrt ((r : ℝ) * expansion ^ 2 * q) -
      Real.sqrt ((r : ℝ) * ((n : ℝ) * H * |x - y|) ^ 2)) ^ 2 ≤
      ∑ i, (hiddenCoordinate (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target)
          (etaKick n r expansion)) i x -
        hiddenCoordinate (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target)
            (etaKick n r expansion)) i y) ^ 2 := by
  exact initialHiddenKickChordScoreEnergyAtLeast_firstKick_hiddenChordEnergy_lower
    z htarget hn expansion x y q
    ((r : ℝ) * ((n : ℝ) * H * |x - y|) ^ 2) hq
    (fullEntryEvent_sum_sq_decoded_hiddenCoordinate_sub_le B A W H z hz x y) hscore hmargin

end

end MMNNTrain
