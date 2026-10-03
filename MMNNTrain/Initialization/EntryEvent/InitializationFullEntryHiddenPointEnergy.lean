import MMNNTrain.Initialization.EntryKick.Output.InitializationFirstKickHiddenPointEnergyBridge
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryEvent
import MMNNTrain.Model.Operators.InnerKernel

/-!
Deterministic initialized hidden-point energy on the full finite entry event.

This supplies the old-point envelope for the first-kick cross-separation
triangle inequality, without a lower-score or probability assertion.
-/

namespace MMNNTrain

noncomputable section

/-- The full finite entry event bounds the squared Euclidean norm of the
initialized hidden-coordinate vector at every source point. -/
theorem fullEntryEvent_sum_sq_decoded_hiddenCoordinate_le
    {n r : ℕ} (B A W H : ℝ) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H) (x : ℝ) :
    (∑ i, (hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x) ^ 2) ≤
      (r : ℝ) * (((n : ℝ) + 1) * H) ^ 2 := by
  have hpoint (i : Fin r) :
      |hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x| ≤
        ((n : ℝ) + 1) * H := by
    have hbias : |(decodeInitialization z).2.hiddenBias i| ≤ H :=
      le_of_lt ((fullEntryEvent_decoded_remainingTrainable_bounds B A W H z hz).2.1 i)
    have hH : 0 ≤ H := (abs_nonneg _).trans hbias
    have hweight (j : Fin n) : |(decodeInitialization z).2.hiddenWeight i j| ≤ H :=
      le_of_lt ((fullEntryEvent_decoded_remainingTrainable_bounds B A W H z hz).2.2 i j)
    calc
      |hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x| ≤
          |(decodeInitialization z).2.hiddenBias i| +
            ∑ j, |(decodeInitialization z).2.hiddenWeight i j| *
              |innerFeature (decodeInitialization z).1 j x| := by
        unfold hiddenCoordinate
        calc
          |(decodeInitialization z).2.hiddenBias i +
              ∑ j, (decodeInitialization z).2.hiddenWeight i j *
                innerFeature (decodeInitialization z).1 j x| ≤
              |(decodeInitialization z).2.hiddenBias i| +
                |∑ j, (decodeInitialization z).2.hiddenWeight i j *
                  innerFeature (decodeInitialization z).1 j x| :=
            abs_add_le _ _
          _ ≤ |(decodeInitialization z).2.hiddenBias i| +
              ∑ j, |(decodeInitialization z).2.hiddenWeight i j *
                innerFeature (decodeInitialization z).1 j x| :=
            add_le_add (le_refl _) (Finset.abs_sum_le_sum_abs _ Finset.univ)
          _ = |(decodeInitialization z).2.hiddenBias i| +
              ∑ j, |(decodeInitialization z).2.hiddenWeight i j| *
                |innerFeature (decodeInitialization z).1 j x| := by
            simp only [abs_mul]
      _ ≤ H + ∑ _j : Fin n, H * 1 := by
        apply add_le_add hbias
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul (hweight j)
          (abs_innerFeature_le_one (decodeInitialization z).1 j x)
          (abs_nonneg _) hH
      _ = ((n : ℝ) + 1) * H := by
        simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
        ring
  calc
    ∑ i, (hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x) ^ 2 ≤
        ∑ _i : Fin r, (((n : ℝ) + 1) * H) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [← sq_abs]
      exact (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans (hpoint i))).mpr (hpoint i)
    _ = (r : ℝ) * (((n : ℝ) + 1) * H) ^ 2 := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]

/-- On the full entry event, a point score-energy lower section whose first
kick dominates the initialized point envelope gives the post-kick hidden-point
energy lower bound.  The score lower bound and dominance margin are explicit
assumptions. -/
theorem fullEntryEvent_initialHiddenKickPointScoreEnergyAtLeast_firstKick_hiddenPointEnergy_lower
    {n r : ℕ} (B A W H : ℝ) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H) {target : ℝ → ℝ}
    (htarget : Continuous target) (hn : n ≠ 0) (expansion x q : ℝ)
    (hq : 0 ≤ q)
    (hscore : initialHiddenKickPointScoreEnergyAtLeast
      (nonAmplitudeEnvironmentTuple n r z) target
      (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x q)
    (hmargin : 0 ≤ Real.sqrt ((r : ℝ) * expansion ^ 2 * q) -
      Real.sqrt ((r : ℝ) * (((n : ℝ) + 1) * H) ^ 2)) :
    (Real.sqrt ((r : ℝ) * expansion ^ 2 * q) -
      Real.sqrt ((r : ℝ) * (((n : ℝ) + 1) * H) ^ 2)) ^ 2 ≤
      ∑ i, (hiddenCoordinate (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target)
          (etaKick n r expansion)) i x) ^ 2 := by
  exact initialHiddenKickPointScoreEnergyAtLeast_firstKick_hiddenPointEnergy_lower
    z htarget hn expansion x q ((r : ℝ) * (((n : ℝ) + 1) * H) ^ 2) hq
    (fullEntryEvent_sum_sq_decoded_hiddenCoordinate_le B A W H z hz x) hscore hmargin

end

end MMNNTrain
