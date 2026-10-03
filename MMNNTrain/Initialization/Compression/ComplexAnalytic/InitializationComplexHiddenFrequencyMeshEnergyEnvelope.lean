import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexHiddenFrequencyMeshEnvelope

/-!
The complex hidden-coordinate disk mesh envelope with its row modulus
discharged by a squared hidden-row-energy cap.
-/

namespace MMNNTrain

noncomputable section

/-- A hidden-row squared-energy cap turns the frequency-disk mesh transfer
into an explicit `sqrt τ * sqrt n` envelope. -/
theorem norm_initializationCenteredComplexHiddenCoordinate_le_of_frequency_mesh_energy
    {n r : ℕ} (fixed : FixedParameters n r) (i : Fin r)
    (R Ω : ℝ) (sites : Finset ℂ) (nodeBound δ : ℝ)
    {z : InitializationCoordinate n r → ℝ} {τ : ℝ}
    (hΩ : 0 ≤ Ω) (hδ : 0 ≤ δ)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ Ω)
    (hsites : ∀ ξ ∈ sites, ‖ξ‖ ≤ R)
    (hmesh : ∀ ζ : ℂ, ‖ζ‖ ≤ R → ∃ ξ ∈ sites, ‖ζ - ξ‖ ≤ δ)
    (hnode : ∀ ξ ∈ sites,
      ‖initializationCenteredComplexHiddenCoordinate fixed i ξ z‖ ≤ nodeBound)
    (henergy : ∑ j, |(decodeInitialization z).2.hiddenWeight i j| ^ 2 ≤ τ)
    {ζ : ℂ} (hζ : ‖ζ‖ ≤ R) :
    ‖initializationCenteredComplexHiddenCoordinate fixed i ζ z‖ ≤
      nodeBound +
        (√τ * √(n : ℝ) * (Ω * Real.exp (Ω * R))) * δ := by
  let C : ℝ := Ω * Real.exp (Ω * R)
  have hC : 0 ≤ C := mul_nonneg hΩ (Real.exp_pos _).le
  have hrow : ∑ j, |(decodeInitialization z).2.hiddenWeight i j| * C ≤
      √τ * √(n : ℝ) * C := by
    calc
      ∑ j, |(decodeInitialization z).2.hiddenWeight i j| * C ≤
          √(∑ j, |(decodeInitialization z).2.hiddenWeight i j| ^ 2) *
            √(∑ _j : Fin n, C ^ 2) := by
        simpa using Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ)
          (fun j => |(decodeInitialization z).2.hiddenWeight i j|)
          (fun _j => C)
      _ ≤ √τ * √(∑ _j : Fin n, C ^ 2) := by
        gcongr
      _ = √τ * √(n : ℝ) * C := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq_eq_abs,
          abs_of_nonneg hC]
        ring
  calc
    ‖initializationCenteredComplexHiddenCoordinate fixed i ζ z‖ ≤
        nodeBound +
          (∑ j, |(decodeInitialization z).2.hiddenWeight i j| * C) * δ := by
      simpa only [C] using
        norm_initializationCenteredComplexHiddenCoordinate_le_of_frequency_mesh
          fixed i R Ω sites nodeBound δ hΩ hδ hfrequency hsites hmesh hnode hζ
    _ ≤ nodeBound + (√τ * √(n : ℝ) * C) * δ := by
      gcongr
    _ = nodeBound +
        (√τ * √(n : ℝ) * (Ω * Real.exp (Ω * R))) * δ := by rfl

end

end MMNNTrain
