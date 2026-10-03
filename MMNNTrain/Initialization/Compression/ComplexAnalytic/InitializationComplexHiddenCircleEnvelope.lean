import MMNNTrain.Model.MathematicalAdapters.ComplexSineEnvelope

/-!
Deterministic complex-circle envelopes for one initialized hidden coordinate.

The bounds expose exactly the imaginary phase cost of every inner sine.
They contain no parameter event, probability estimate, or outer-composition
claim.
-/

namespace MMNNTrain

open scoped BigOperators

noncomputable section

/-- A complex hidden coordinate is controlled by its bias and the individual
complex-sine imaginary-phase costs. -/
theorem norm_complexHiddenCoordinate_le_imaginary_phase
    {n r : ℕ} (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (i : Fin r) (z : ℂ) :
    ‖complexHiddenCoordinate fixed trainable i z‖ ≤
      |trainable.hiddenBias i| +
        ∑ j, |trainable.hiddenWeight i j| *
          Real.exp |((fixed.innerFrequency j : ℂ) * z + fixed.innerPhase j).im| := by
  change ‖(trainable.hiddenBias i : ℂ) +
      ∑ j, (trainable.hiddenWeight i j : ℂ) *
        Complex.sin ((fixed.innerFrequency j : ℂ) * z + fixed.innerPhase j)‖ ≤ _
  have hsum := norm_sum_mul_complex_sin_le (Finset.univ : Finset (Fin n))
    (fun j => (trainable.hiddenWeight i j : ℂ))
    (fun j => (fixed.innerFrequency j : ℂ) * z + fixed.innerPhase j)
  calc
    ‖(trainable.hiddenBias i : ℂ) +
        ∑ j, (trainable.hiddenWeight i j : ℂ) *
          Complex.sin ((fixed.innerFrequency j : ℂ) * z + fixed.innerPhase j)‖ ≤
        ‖(trainable.hiddenBias i : ℂ)‖ + ‖∑ j,
          (trainable.hiddenWeight i j : ℂ) *
            Complex.sin ((fixed.innerFrequency j : ℂ) * z + fixed.innerPhase j)‖ :=
      norm_add_le _ _
    _ ≤ ‖(trainable.hiddenBias i : ℂ)‖ +
        ∑ j, ‖(trainable.hiddenWeight i j : ℂ)‖ *
          Real.exp |((fixed.innerFrequency j : ℂ) * z + fixed.innerPhase j).im| := by
      exact add_le_add le_rfl hsum
    _ = _ := by simp

/-- The preceding envelope written with the real inner imaginary phase
`innerFrequency * Im z`. -/
theorem norm_complexHiddenCoordinate_le_frequency_im
    {n r : ℕ} (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (i : Fin r) (z : ℂ) :
    ‖complexHiddenCoordinate fixed trainable i z‖ ≤
      |trainable.hiddenBias i| +
        ∑ j, |trainable.hiddenWeight i j| *
          Real.exp |fixed.innerFrequency j * z.im| := by
  simpa [Complex.mul_im] using
    (norm_complexHiddenCoordinate_le_imaginary_phase fixed trainable i z)

/-- On a complex disk of radius `R`, a uniform frequency bound gives one
finite hidden-coordinate circle envelope. -/
theorem norm_complexHiddenCoordinate_le_of_norm_le
    {n r : ℕ} (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (i : Fin r) {R Ω : ℝ} (hΩ : 0 ≤ Ω) (z : ℂ)
    (hz : ‖z‖ ≤ R) (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ Ω) :
    ‖complexHiddenCoordinate fixed trainable i z‖ ≤
      |trainable.hiddenBias i| +
        (∑ j, |trainable.hiddenWeight i j|) * Real.exp (Ω * R) := by
  calc
    ‖complexHiddenCoordinate fixed trainable i z‖ ≤
        |trainable.hiddenBias i| +
          ∑ j, |trainable.hiddenWeight i j| *
            Real.exp |fixed.innerFrequency j * z.im| :=
      norm_complexHiddenCoordinate_le_frequency_im fixed trainable i z
    _ ≤ |trainable.hiddenBias i| +
          ∑ j, |trainable.hiddenWeight i j| * Real.exp (Ω * R) := by
      gcongr with j
      calc
        |fixed.innerFrequency j * z.im| = |fixed.innerFrequency j| * |z.im| := abs_mul _ _
        _ ≤ Ω * R := mul_le_mul (hfrequency j)
          (le_trans (Complex.abs_im_le_norm z) hz) (abs_nonneg _) hΩ
    _ = _ := by rw [Finset.sum_mul]

/-- The source-rescaled hidden extension has the corresponding radius bound.
The factor `2` is exactly the imaginary stretch of `z ↦ 2z - 1`. -/
theorem norm_sourceTaylorRescaledComplexHiddenCoordinate_le_of_norm_le
    {n r : ℕ} (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (i : Fin r) {R Ω : ℝ} (hΩ : 0 ≤ Ω) (z : ℂ)
    (hz : ‖z‖ ≤ R) (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ Ω) :
    ‖sourceTaylorRescaledComplexHiddenCoordinate fixed trainable i z‖ ≤
      |trainable.hiddenBias i| +
        (∑ j, |trainable.hiddenWeight i j|) * Real.exp ((2 * Ω) * R) := by
  unfold sourceTaylorRescaledComplexHiddenCoordinate
  calc
    ‖complexHiddenCoordinate fixed trainable i (2 * z - 1)‖ ≤
        |trainable.hiddenBias i| +
          ∑ j, |trainable.hiddenWeight i j| *
            Real.exp |fixed.innerFrequency j * (2 * z - 1).im| :=
      norm_complexHiddenCoordinate_le_frequency_im fixed trainable i (2 * z - 1)
    _ = |trainable.hiddenBias i| +
          ∑ j, |trainable.hiddenWeight i j| *
            Real.exp |fixed.innerFrequency j * (2 * z.im)| := by
      congr 3
      funext j
      congr 2
      simp [Complex.mul_im]
    _ ≤ |trainable.hiddenBias i| +
          ∑ j, |trainable.hiddenWeight i j| * Real.exp ((2 * Ω) * R) := by
      gcongr with j
      calc
        |fixed.innerFrequency j * (2 * z.im)| =
            (2 * |fixed.innerFrequency j|) * |z.im| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
              ring
        _ ≤ (2 * Ω) * R := by
          apply mul_le_mul
          · nlinarith [hfrequency j]
          · exact le_trans (Complex.abs_im_le_norm z) hz
          · positivity
          · positivity
    _ = _ := by rw [Finset.sum_mul]

end

end MMNNTrain
