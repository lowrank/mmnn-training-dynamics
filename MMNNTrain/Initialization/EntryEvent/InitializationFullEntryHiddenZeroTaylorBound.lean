import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryEvent
import MMNNTrain.Initialization.Compression.Taylor.InitializationSourceTaylorPolynomial

/-!
The existing full-entry coordinate event supplies the missing zeroth Taylor
coefficient bound for an initialized hidden coordinate.  This is a
deterministic entry-event estimate only.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- On the full entry event, the zeroth source-rescaled hidden Taylor
derivative is bounded by the hidden-bias threshold plus one threshold for
each hidden weight. -/
theorem fullEntryEvent_hidden_zeroTaylorDerivative_norm_le
    {n r : ℕ} (B A W H : ℝ)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H) (i : Fin r) :
    ‖iteratedDerivWithin 0
      (sourceTaylorRescaled (hiddenCoordinate (decodeInitialization z).1
        (decodeInitialization z).2 i)) (Icc 0 1) 0‖ ≤
      ((n : ℝ) + 1) * H := by
  obtain ⟨_, hbias, hweight⟩ :=
    fullEntryEvent_decoded_remainingTrainable_bounds B A W H z hz
  simp only [iteratedDerivWithin_zero, sourceTaylorRescaled, hiddenCoordinate,
    innerFeature, Real.norm_eq_abs]
  calc
    |(decodeInitialization z).2.hiddenBias i +
        ∑ j, (decodeInitialization z).2.hiddenWeight i j *
          Real.sin ((decodeInitialization z).1.innerFrequency j * (2 * 0 - 1) +
            (decodeInitialization z).1.innerPhase j)| ≤
        |(decodeInitialization z).2.hiddenBias i| +
          ∑ j, |(decodeInitialization z).2.hiddenWeight i j *
            Real.sin ((decodeInitialization z).1.innerFrequency j * (2 * 0 - 1) +
              (decodeInitialization z).1.innerPhase j)| := by
      calc
        _ ≤ |(decodeInitialization z).2.hiddenBias i| +
            |∑ j, (decodeInitialization z).2.hiddenWeight i j *
              Real.sin ((decodeInitialization z).1.innerFrequency j * (2 * 0 - 1) +
                (decodeInitialization z).1.innerPhase j)| := abs_add_le _ _
        _ ≤ _ := by gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ H + ∑ _j : Fin n, H := by
      gcongr
      · exact (hbias i).le
      ·
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _)
          (Real.abs_sin_le_one _)).trans (hweight i j).le
    _ = ((n : ℝ) + 1) * H := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring

end

end MMNNTrain
