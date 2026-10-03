import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenRowL2Modulus

/-!
The frequency-side `ℓ²` estimate for the hidden-row derivative modulus.

Together with a stochastic bound for the squared hidden-row energy, this
keeps the source-mesh modulus at its natural `sqrt n * 2^(m + 1)` scale on
the unit-frequency event.  No probability estimate is asserted here.
-/

namespace MMNNTrain

noncomputable section

/-- On unit frequency support, the deterministic frequency factor in the
hidden derivative row modulus is bounded by `sqrt (n * 4^(m + 1))`. -/
theorem hiddenDerivativeRowModulus_le_l2_frequencyUnit
    {n r : ℕ} (m : ℕ) (fixed : FixedParameters n r)
    (trainable : TrainableParameters n r) (i : Fin r)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1) :
    (∑ j, |trainable.hiddenWeight i j| *
      |2 * fixed.innerFrequency j| ^ (m + 1)) ≤
      √(∑ j, |trainable.hiddenWeight i j| ^ 2) *
        √((n : ℝ) * 4 ^ (m + 1)) := by
  calc
    (∑ j, |trainable.hiddenWeight i j| *
        |2 * fixed.innerFrequency j| ^ (m + 1)) ≤
        √(∑ j, |trainable.hiddenWeight i j| ^ 2) *
          √(∑ j, (|2 * fixed.innerFrequency j| ^ (m + 1)) ^ 2) :=
      hiddenDerivativeRowModulus_le_l2 m fixed trainable i
    _ ≤ √(∑ j, |trainable.hiddenWeight i j| ^ 2) *
          √((n : ℝ) * 4 ^ (m + 1)) := by
      gcongr
      calc
        (∑ j, (|2 * fixed.innerFrequency j| ^ (m + 1)) ^ 2) ≤
            ∑ _j : Fin n, (4 : ℝ) ^ (m + 1) := by
          apply Finset.sum_le_sum
          intro j _
          have hbase : |2 * fixed.innerFrequency j| ^ 2 ≤ (4 : ℝ) := by
            rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
            nlinarith [abs_nonneg (fixed.innerFrequency j), hfrequency j]
          calc
            (|2 * fixed.innerFrequency j| ^ (m + 1)) ^ 2 =
                (|2 * fixed.innerFrequency j| ^ 2) ^ (m + 1) := by
              rw [← pow_mul, ← pow_mul]
              congr 1
              omega
            _ ≤ (4 : ℝ) ^ (m + 1) :=
              pow_le_pow_left₀ (sq_nonneg _) hbase _
        _ = (n : ℝ) * 4 ^ (m + 1) := by simp

end

end MMNNTrain
