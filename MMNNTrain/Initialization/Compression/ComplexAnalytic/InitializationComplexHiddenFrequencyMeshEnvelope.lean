import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexHiddenMeshEnvelope
import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexInnerFeatureModulus

/-!
The complex hidden-coordinate mesh transfer with the inner sine modulus
specialized to a bounded frequency disk.
-/

namespace MMNNTrain

noncomputable section

/-- On the disk centred at zero, unit data at a finite mesh transfer to a
centred complex hidden-coordinate envelope with the explicit inner constant
`Ω * exp (Ω * R)`. -/
theorem norm_initializationCenteredComplexHiddenCoordinate_le_of_frequency_mesh
    {n r : ℕ} (fixed : FixedParameters n r) (i : Fin r)
    (R Ω : ℝ) (sites : Finset ℂ) (nodeBound δ : ℝ)
    {z : InitializationCoordinate n r → ℝ}
    (hΩ : 0 ≤ Ω) (_hδ : 0 ≤ δ)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ Ω)
    (hsites : ∀ ξ ∈ sites, ‖ξ‖ ≤ R)
    (hmesh : ∀ ζ : ℂ, ‖ζ‖ ≤ R → ∃ ξ ∈ sites, ‖ζ - ξ‖ ≤ δ)
    (hnode : ∀ ξ ∈ sites,
      ‖initializationCenteredComplexHiddenCoordinate fixed i ξ z‖ ≤ nodeBound)
    {ζ : ℂ} (hζ : ‖ζ‖ ≤ R) :
    ‖initializationCenteredComplexHiddenCoordinate fixed i ζ z‖ ≤
      nodeBound +
        (∑ j, |(decodeInitialization z).2.hiddenWeight i j| *
          (Ω * Real.exp (Ω * R))) * δ := by
  let L : Fin n → ℝ := fun _ => Ω * Real.exp (Ω * R)
  obtain ⟨ξ, hξsites, hξdist⟩ := hmesh ζ hζ
  have hinner : ∀ j,
      ‖complexInnerFeature fixed j ζ - complexInnerFeature fixed j ξ‖ ≤
        L j * ‖ζ - ξ‖ := by
    intro j
    exact norm_complexInnerFeature_sub_le_of_norm_le_of_abs_innerFrequency_le
      fixed j ζ ξ hΩ hζ (hsites ξ hξsites) (hfrequency j)
  have hmodulus :=
    norm_initializationCenteredComplexHiddenCoordinate_sub_le_of_inner_modulus
      fixed i ζ ξ z L hinner
  have hrow_nonneg : 0 ≤ ∑ j,
      |(decodeInitialization z).2.hiddenWeight i j| * L j :=
    Finset.sum_nonneg fun j _ =>
      mul_nonneg (abs_nonneg _) (mul_nonneg hΩ (Real.exp_pos _).le)
  calc
    ‖initializationCenteredComplexHiddenCoordinate fixed i ζ z‖ =
        ‖initializationCenteredComplexHiddenCoordinate fixed i ξ z +
          (initializationCenteredComplexHiddenCoordinate fixed i ζ z -
            initializationCenteredComplexHiddenCoordinate fixed i ξ z)‖ := by
      congr 1
      ring
    _ ≤ ‖initializationCenteredComplexHiddenCoordinate fixed i ξ z‖ +
        ‖initializationCenteredComplexHiddenCoordinate fixed i ζ z -
          initializationCenteredComplexHiddenCoordinate fixed i ξ z‖ :=
      norm_add_le _ _
    _ ≤ nodeBound +
        (∑ j, |(decodeInitialization z).2.hiddenWeight i j| * L j) * ‖ζ - ξ‖ :=
      add_le_add (hnode ξ hξsites) hmodulus
    _ ≤ nodeBound +
        (∑ j, |(decodeInitialization z).2.hiddenWeight i j| * L j) * δ := by
      gcongr
    _ = nodeBound +
        (∑ j, |(decodeInitialization z).2.hiddenWeight i j| *
          (Ω * Real.exp (Ω * R))) * δ := by rfl

end

end MMNNTrain
