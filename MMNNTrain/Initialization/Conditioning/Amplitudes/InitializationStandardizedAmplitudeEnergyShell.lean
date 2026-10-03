import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationAmplitudeEuclideanDomain
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationStandardizedOutputAmplitudeTails

/-!
Euclidean energy shells for the standardized output-amplitude block.

The existing coordinatewise Gaussian tail is converted directly to the
amplitude-norm shell required by the projected-high residual bridge.  No new
concentration inequality is introduced.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The Euclidean upper-energy shell for the standardized output-amplitude
vector at an entrywise threshold `B`. -/
def initializationStandardizedOutputAmplitudeEnergyShellEvent (n r : ℕ) (B : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  {z | ‖initializationStandardizedOutputAmplitudeEuclideanVector n r z‖ ≤
    Real.sqrt (n : ℝ) * B}

/-- Outside the simultaneous coordinate tail, the standardized Euclidean
amplitude lies in the natural `√n B` energy shell. -/
theorem norm_initializationStandardizedOutputAmplitudeEuclideanVector_le_sqrt_mul_of_not_mem_allTail
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hz : z ∉ initializationAllStandardizedOutputAmplitudeAbsTailEvent n r B) :
    ‖initializationStandardizedOutputAmplitudeEuclideanVector n r z‖ ≤
      Real.sqrt (n : ℝ) * B := by
  have hcoordinate (k : Fin n) :
      |initializationStandardizedOutputAmplitudeEuclideanVector n r z k| ≤ B := by
    change |initializationStandardizedOutputAmplitudeVector n r z k| ≤ B
    exact abs_standardizedOutputAmplitude_le_of_not_mem_allTail n r z hz k
  have hsq : ‖initializationStandardizedOutputAmplitudeEuclideanVector n r z‖ ^ 2 ≤
      (n : ℝ) * B ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      ∑ k, (initializationStandardizedOutputAmplitudeEuclideanVector n r z k) ^ 2 ≤
          ∑ _ : Fin n, B ^ 2 := by
        apply Finset.sum_le_sum
        intro k _
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hcoordinate k) 2
      _ = (n : ℝ) * B ^ 2 := by simp
  have hright : 0 ≤ Real.sqrt (n : ℝ) * B :=
    mul_nonneg (Real.sqrt_nonneg _) hB
  apply (sq_le_sq₀ (norm_nonneg _) hright).mp
  calc
    ‖initializationStandardizedOutputAmplitudeEuclideanVector n r z‖ ^ 2 ≤
        (n : ℝ) * B ^ 2 := hsq
    _ = (Real.sqrt (n : ℝ) * B) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]

/-- The complement of the coordinatewise standardized-amplitude tail is
contained in the Euclidean energy shell. -/
theorem compl_initializationAllStandardizedOutputAmplitudeAbsTailEvent_subset_energyShell
    (n r : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    (initializationAllStandardizedOutputAmplitudeAbsTailEvent n r B)ᶜ ⊆
      initializationStandardizedOutputAmplitudeEnergyShellEvent n r B := by
  intro z hz
  exact norm_initializationStandardizedOutputAmplitudeEuclideanVector_le_sqrt_mul_of_not_mem_allTail
    z hB hz

/-- Failure of the Euclidean standardized-amplitude energy shell is contained
in the existing finite coordinatewise Gaussian tail. -/
theorem compl_initializationStandardizedOutputAmplitudeEnergyShellEvent_subset_allTail
    (n r : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    (initializationStandardizedOutputAmplitudeEnergyShellEvent n r B)ᶜ ⊆
      initializationAllStandardizedOutputAmplitudeAbsTailEvent n r B := by
  simpa using Set.compl_subset_compl.mpr
    (compl_initializationAllStandardizedOutputAmplitudeAbsTailEvent_subset_energyShell n r hB)

/-- The standardized Euclidean energy-shell failure has the existing finite
Gaussian coordinate-union bound. -/
theorem initialization_standardizedOutputAmplitudeEnergyShell_compl_measure_le
    (n r : ℕ) (hn : n ≠ 0) {B : ℝ} (hB : 0 ≤ B) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      (initializationStandardizedOutputAmplitudeEnergyShellEvent n r B)ᶜ ≤
      ∑ _k : Fin n, 2 * Real.exp (-B ^ 2 / (2 * (1 / 3 : ℝ))) := by
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationStandardizedOutputAmplitudeEnergyShellEvent n r B)ᶜ ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationAllStandardizedOutputAmplitudeAbsTailEvent n r B) :=
      measureReal_mono
        (compl_initializationStandardizedOutputAmplitudeEnergyShellEvent_subset_allTail n r hB)
    _ ≤ ∑ _k : Fin n, 2 * Real.exp (-B ^ 2 / (2 * (1 / 3 : ℝ))) :=
      initialization_allStandardizedOutputAmplitude_absTail_measure_le n r hn hB

end

end MMNNTrain
