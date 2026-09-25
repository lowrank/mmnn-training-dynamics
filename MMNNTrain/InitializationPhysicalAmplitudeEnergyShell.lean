import MMNNTrain.InitializationStandardizedAmplitudeEnergyShell

/-!
# Physical amplitude energy from the standardized initialization shell

The standardized amplitude is `√n` times the physical amplitude.  Thus the
existing Euclidean shell gives the dimension-free physical energy cap needed
by the initialized matrix-field off-net modulus.
-/

namespace MMNNTrain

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

#print axioms initializationOutputAmplitude_energy_le_of_standardizedEnergyShell

end

end MMNNTrain
