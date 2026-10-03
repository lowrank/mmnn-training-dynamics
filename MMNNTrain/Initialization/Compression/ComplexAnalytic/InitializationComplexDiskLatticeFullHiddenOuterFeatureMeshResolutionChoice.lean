import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolution

/-!
A deterministic ceiling choice for the radius-seven full-hidden outer-feature
lattice mesh.  This only discharges the scalar interpolation inequality; it
does not make a probability, cardinality, width-rate, or degree claim.
-/

namespace MMNNTrain

noncomputable section

/-- The least-integer-plus-one mesh choice which makes the radius-seven
interpolation numerator no larger than `D`. -/
def initializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolutionChoice
    (n r : ℕ) (energyBound W D : ℝ) : ℕ :=
  Nat.ceil
    (((r : ℝ) * W * √energyBound * √(n : ℝ) * Real.exp 7 * 14) / D) + 1

/-- The deterministic ceiling mesh choice is nonzero. -/
theorem initializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolutionChoice_pos
    (n r : ℕ) (energyBound W D : ℝ) :
    0 < initializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolutionChoice
      n r energyBound W D := by
  unfold initializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolutionChoice
  omega

/-- With a nonnegative outer-weight scale and positive tolerance, the ceiling
mesh choice supplies the radius-seven interpolation certificate. -/
theorem initializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolution_of_choice
    (n r : ℕ) (energyBound W D : ℝ)
    (hW : 0 ≤ W) (hD : 0 < D) :
    InitializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolution
      n r
      (initializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolutionChoice
        n r energyBound W D)
      energyBound W D := by
  refine ⟨hD.le, ?_⟩
  let A : ℝ :=
    (r : ℝ) * W * √energyBound * √(n : ℝ) * Real.exp 7 * 14
  have hA : 0 ≤ A := by
    dsimp only [A]
    positivity
  have hselection : A / D ≤
      (initializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolutionChoice
        n r energyBound W D : ℝ) := by
    calc
      A / D ≤ (Nat.ceil (A / D) : ℝ) := Nat.le_ceil _
      _ ≤ (Nat.ceil (A / D) + 1 : ℕ) := by norm_num
      _ = (initializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolutionChoice
          n r energyBound W D : ℝ) := by
        simp only [initializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolutionChoice, A]
  have hA_le : A ≤
      (initializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolutionChoice
        n r energyBound W D : ℝ) * D :=
    (div_le_iff₀ hD).mp hselection
  have hchoice_pos : 0 <
      (initializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolutionChoice
        n r energyBound W D : ℝ) := by
    exact_mod_cast
      initializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolutionChoice_pos
        n r energyBound W D
  calc
    (r : ℝ) * W * √energyBound * √(n : ℝ) * Real.exp 7 *
        (14 /
          (initializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolutionChoice
            n r energyBound W D : ℝ)) =
        A /
          (initializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolutionChoice
            n r energyBound W D : ℝ) := by
      dsimp only [A]
      ring
    _ ≤ D := (div_le_iff₀ hchoice_pos).mpr (by simpa [mul_comm] using hA_le)

end

end MMNNTrain
