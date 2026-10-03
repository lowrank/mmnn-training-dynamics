import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationAmplitudeEuclideanDomain
import MMNNTrain.Initialization.EntryEvent.InitializationAllOutputAmplitudeTails

/-!
Deterministic norm bookkeeping for the standardized output-amplitude vector.

Coordinatewise physical bounds `|A₀,k| ≤ A` imply the Euclidean source-coordinate
bound `‖√n A₀‖₂ ≤ n A`.  This holds also at zero width and carries no
probabilistic assertion.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- A coordinatewise physical-amplitude envelope gives the corresponding
Euclidean bound after the source's `√n` standardization. -/
theorem norm_euclidean_standardizedOutputAmplitude_le
    {n : ℕ} (a : Fin n → ℝ) {A : ℝ} (hA : 0 ≤ A) (ha : ∀ k, |a k| ≤ A) :
    ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (Real.sqrt (n : ℝ) • a)‖ ≤ (n : ℝ) * A := by
  have hcoordinate (k : Fin n) :
      |((EuclideanSpace.equiv (Fin n) ℝ).symm (Real.sqrt (n : ℝ) • a) k)| ≤
        Real.sqrt (n : ℝ) * A := by
    change |Real.sqrt (n : ℝ) * a k| ≤ Real.sqrt (n : ℝ) * A
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (ha k) (Real.sqrt_nonneg _)
  have hsq :
      ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (Real.sqrt (n : ℝ) • a)‖ ^ 2 ≤
        (n : ℝ) * (Real.sqrt (n : ℝ) * A) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      ∑ k, ((EuclideanSpace.equiv (Fin n) ℝ).symm (Real.sqrt (n : ℝ) • a) k) ^ 2 ≤
          ∑ _ : Fin n, (Real.sqrt (n : ℝ) * A) ^ 2 := by
        apply Finset.sum_le_sum
        intro k _
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hcoordinate k) 2
      _ = (n : ℝ) * (Real.sqrt (n : ℝ) * A) ^ 2 := by simp [mul_comm]
  have hsqrt_sq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hright : 0 ≤ (n : ℝ) * A :=
    mul_nonneg (by positivity) hA
  apply (sq_le_sq₀ (norm_nonneg _) hright).mp
  calc
    ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (Real.sqrt (n : ℝ) • a)‖ ^ 2 ≤
        (n : ℝ) * (Real.sqrt (n : ℝ) * A) ^ 2 := hsq
    _ = (Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) * A)) ^ 2 := by
      nth_rewrite 1 [← hsqrt_sq]
      ring
    _ = ((n : ℝ) * A) ^ 2 := by
      congr 1
      calc
        Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) * A) =
            Real.sqrt (n : ℝ) ^ 2 * A := by ring
        _ = (n : ℝ) * A := by rw [hsqrt_sq]

/-- The initialized standardized amplitude vector obeys the same deterministic
bound under a physical coordinatewise envelope. -/
theorem norm_initializationStandardizedOutputAmplitudeEuclideanVector_le
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) {A : ℝ} (hA : 0 ≤ A)
    (ha : ∀ k, |z (.outputAmplitude k)| ≤ A) :
    ‖initializationStandardizedOutputAmplitudeEuclideanVector n r z‖ ≤ (n : ℝ) * A := by
  simpa [initializationStandardizedOutputAmplitudeEuclideanVector,
    initializationStandardizedOutputAmplitudeVector,
    initialAmplitudeStandardizationContinuousLinearMap, initializationOutputAmplitudeVector]
    using norm_euclidean_standardizedOutputAmplitude_le
      (initializationOutputAmplitudeVector n r z) hA (by
        intro k
        simpa [initializationOutputAmplitudeVector] using ha k)

/-- Outside the existing all-output-amplitude tail event, the standardized
Euclidean source coordinate has the deterministic norm bound. -/
theorem norm_standardizedAmplitudeEuclidean_le_of_not_mem_allOutputTail
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) {A : ℝ} (hA : 0 ≤ A)
    (hz : z ∉ allOutputAmplitudeAbsTailEvent n r A) :
    ‖initializationStandardizedOutputAmplitudeEuclideanVector n r z‖ ≤ (n : ℝ) * A := by
  apply norm_initializationStandardizedOutputAmplitudeEuclideanVector_le z hA
  intro k
  apply le_of_lt
  apply lt_of_not_ge
  intro hk
  apply hz
  exact (mem_allOutputAmplitudeAbsTailEvent_iff n r A z).2 ⟨k, hk⟩

end

end MMNNTrain
