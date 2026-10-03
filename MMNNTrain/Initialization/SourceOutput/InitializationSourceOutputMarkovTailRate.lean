import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryTailRate
import MMNNTrain.Initialization.SourceOutput.InitializationSourceOutputConditionalTail

/-!
An inverse-logarithmic calibration of the source-output Markov tail.

This deliberately spends a fixed logarithmic power in the radius.  It is
weaker than a Gaussian concentration estimate, but it closes the probability
ledger without any spectral diagonalization.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- A radius whose elementary quadratic Markov tail dominates the prescribed
inverse-logarithmic failure tolerance. -/
noncomputable def sourceOutputMarkovRadius (n : ℕ) (D : ℝ) : ℝ :=
  (Real.log (n : ℝ)) ^ (D + 1)

/-- At logarithmic base greater than one, the elementary source-output
radius is positive. -/
theorem sourceOutputMarkovRadius_pos {n : ℕ} {D : ℝ}
    (hlog : 1 < Real.log (n : ℝ)) :
    0 < sourceOutputMarkovRadius n D := by
  unfold sourceOutputMarkovRadius
  exact Real.rpow_pos_of_pos (zero_lt_one.trans hlog) _

/-- The squared Markov radius is the corresponding real power. -/
theorem sourceOutputMarkovRadius_sq {n : ℕ} (D : ℝ)
    (hlog : 0 < Real.log (n : ℝ)) :
    sourceOutputMarkovRadius n D ^ 2 =
      (Real.log (n : ℝ)) ^ (2 * (D + 1)) := by
  unfold sourceOutputMarkovRadius
  rw [← Real.rpow_natCast, ← Real.rpow_mul hlog.le]
  congr 1
  ring

/-- The conditional source-output Markov tail is already below the
manuscript's inverse-logarithmic tolerance once the displayed radius is
used. -/
theorem measureReal_initializationSourceInitialAmplitudeOutputL2NormTailEvent_le_logarithmic
    (n r : ℕ) (D : ℝ) (hD : 0 ≤ D) (hn : n ≠ 0)
    (hlog : 1 < Real.log (n : ℝ))
    (hsourceMeasurable : Measurable
      (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
        sourceInitialAmplitudeOutputL2Norm ex.1 ex.2)) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (initializationSourceInitialAmplitudeOutputL2NormTailEvent n r
        (sourceOutputMarkovRadius n D)) ≤ logarithmicTailTolerance n D := by
  let u : ℝ := Real.log (n : ℝ)
  let radius : ℝ := sourceOutputMarkovRadius n D
  have hu : 1 < u := hlog
  have hu_pos : 0 < u := zero_lt_one.trans hu
  have hradius : 0 < radius := by
    simpa only [radius, u] using sourceOutputMarkovRadius_pos hlog
  have hradiusSq : radius ^ 2 = u ^ (2 * (D + 1)) := by
    simpa only [radius, u] using sourceOutputMarkovRadius_sq D hu_pos
  have hexponent : D ≤ 2 * (D + 1) := by linarith
  have hpower : u ^ D ≤ radius ^ 2 := by
    rw [hradiusSq]
    exact Real.rpow_le_rpow_of_exponent_le hu.le hexponent
  have hinv : 1 / radius ^ 2 ≤ 1 / (u ^ D) :=
    one_div_le_one_div_of_le (Real.rpow_pos_of_pos hu_pos D) hpower
  have htail := measureReal_initializationSourceInitialAmplitudeOutputL2NormTailEvent_le
    n r hn hsourceMeasurable hradius
  calc
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        (initializationSourceInitialAmplitudeOutputL2NormTailEvent n r radius) ≤
        (1 / 3 : ℝ) / radius ^ 2 := htail
    _ ≤ 1 / radius ^ 2 := by
      exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg radius)
    _ ≤ 1 / (u ^ D) := hinv
    _ = u ^ (-D) := by
      rw [Real.rpow_neg hu_pos.le]
      simp [one_div]
    _ = logarithmicTailTolerance n D := by rfl

end

end MMNNTrain
