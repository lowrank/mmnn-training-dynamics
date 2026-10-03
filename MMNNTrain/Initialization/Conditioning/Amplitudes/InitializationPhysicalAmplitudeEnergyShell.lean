import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationStandardizedAmplitudeEnergyShell
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationPhysicalOutputAmplitudeEnergyTail

/-!
# Physical amplitude energy from the standardized initialization shell

The standardized amplitude is `√n` times the physical amplitude.  Thus the
existing Euclidean shell gives the dimension-free physical energy cap needed
by the initialized matrix-field off-net modulus.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- On the standardized amplitude shell, the initialized physical amplitude
has squared Euclidean energy at most the square of the scalar shell radius. -/
theorem initializationOutputAmplitude_energy_le_of_standardizedEnergyShell
    {n r : ℕ} (hn : n ≠ 0) {B : ℝ} (hB : 0 ≤ B)
    (sample : InitializationCoordinate n r → ℝ)
    (hshell : sample ∈ initializationStandardizedOutputAmplitudeEnergyShellEvent n r B) :
    (∑ k, initializationOutputAmplitudeVector n r sample k ^ 2) ≤ B ^ 2 := by
  have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hshell' : ‖initializationStandardizedOutputAmplitudeEuclideanVector n r sample‖ ≤
      Real.sqrt (n : ℝ) * B := hshell
  have hright : 0 ≤ Real.sqrt (n : ℝ) * B :=
    mul_nonneg (Real.sqrt_nonneg _) hB
  have hsq := (sq_le_sq₀ (norm_nonneg _) hright).mpr hshell'
  rw [EuclideanSpace.real_norm_sq_eq] at hsq
  have hcoord (k : Fin n) :
      initializationStandardizedOutputAmplitudeEuclideanVector n r sample k =
        Real.sqrt (n : ℝ) * initializationOutputAmplitudeVector n r sample k := by
    rfl
  simp_rw [hcoord, mul_pow, Real.sq_sqrt hnpos.le] at hsq
  rw [← Finset.mul_sum] at hsq
  exact (mul_le_mul_iff_of_pos_left hnpos).mp hsq

/-- Conversely, a physical output-amplitude energy cap gives the equivalent
standardized Euclidean shell. This is the shell form of the manuscript's
physical `‖A₀‖` event. -/
theorem mem_initializationStandardizedOutputAmplitudeEnergyShellEvent_of_outputAmplitude_energy_le
    {n r : ℕ} (hn : n ≠ 0) {B : ℝ} (hB : 0 ≤ B)
    (sample : InitializationCoordinate n r → ℝ)
    (henergy : (∑ k, initializationOutputAmplitudeVector n r sample k ^ 2) ≤
      B ^ 2) :
    sample ∈ initializationStandardizedOutputAmplitudeEnergyShellEvent n r B := by
  have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hright : 0 ≤ Real.sqrt (n : ℝ) * B :=
    mul_nonneg (Real.sqrt_nonneg _) hB
  apply (sq_le_sq₀ (norm_nonneg _) hright).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    (∑ k, initializationStandardizedOutputAmplitudeEuclideanVector n r sample k ^ 2) =
        (n : ℝ) * ∑ k, initializationOutputAmplitudeVector n r sample k ^ 2 :=
      initialization_standardizedOutputAmplitude_sq_sum_eq_width_mul_physical sample
    _ ≤ (n : ℝ) * B ^ 2 :=
      mul_le_mul_of_nonneg_left henergy (Nat.cast_nonneg n)
    _ = (Real.sqrt (n : ℝ) * B) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]

/-- The unit physical-energy event is contained in the complement of the
standardized shell only through its complement; equivalently, shell failure
forces physical energy above one. -/
theorem compl_initializationStandardizedOutputAmplitudeEnergyShellEvent_one_subset_physicalEnergyTail
    {n r : ℕ} (hn : n ≠ 0) :
    (initializationStandardizedOutputAmplitudeEnergyShellEvent n r 1)ᶜ ⊆
      {sample | (1 : ℝ) ≤
        ∑ k, initializationOutputAmplitudeVector n r sample k ^ 2} := by
  intro sample hnot
  have henergy : ¬ (∑ k, initializationOutputAmplitudeVector n r sample k ^ 2 ≤
      (1 : ℝ)) := by
    intro henergy
    exact hnot (mem_initializationStandardizedOutputAmplitudeEnergyShellEvent_of_outputAmplitude_energy_le
      hn (by norm_num) sample (by simpa using henergy))
  have hstrict : (1 : ℝ) <
      ∑ k, initializationOutputAmplitudeVector n r sample k ^ 2 :=
    lt_of_not_ge henergy
  exact hstrict.le

/-- The manuscript-scale unit physical-energy event pays the existing
exponential amplitude tail. -/
theorem initialization_standardizedOutputAmplitudeEnergyShell_one_compl_measureReal_le_exp_neg_width_div_four
    (n r : ℕ) (hn : n ≠ 0) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        (initializationStandardizedOutputAmplitudeEnergyShellEvent n r 1)ᶜ ≤
      Real.exp (-(n : ℝ) / 4) := by
  exact (measureReal_mono
    (compl_initializationStandardizedOutputAmplitudeEnergyShellEvent_one_subset_physicalEnergyTail hn)).trans
      (initialization_outputAmplitude_sq_sum_one_le_exp_neg_width_div_four n r hn)

#print axioms initializationOutputAmplitude_energy_le_of_standardizedEnergyShell
#print axioms initialization_standardizedOutputAmplitudeEnergyShell_one_compl_measureReal_le_exp_neg_width_div_four

end

end MMNNTrain
