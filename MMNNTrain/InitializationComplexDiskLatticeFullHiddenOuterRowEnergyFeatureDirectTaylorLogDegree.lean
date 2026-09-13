import MMNNTrain.InitializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureDirectTaylorExplicitTail
import MMNNTrain.InitializationExplicitTailLogDegree

/-!
An explicit fixed-parameter logarithmic degree for the row-energy Cauchy
tail.  It selects only the scalar geometric-times-polynomial certificate;
it makes no width, mesh-cardinality, probability, or ridge claim.
-/

namespace MMNNTrain

noncomputable section

/-- The scalar logarithmic degree for the explicit row-energy Cauchy tail. -/
noncomputable def initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureDirectTaylorLogDegree
    (n r N : ℕ) (energyBound ε σ tolerance : ℝ) : ℕ :=
  invTwoPowElevenLogDegree
    (√(11 : ℝ) *
      initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchyAmplitude
        n r N energyBound ε σ *
      √(1 + (r : ℝ) * σ)) tolerance

/-- At nonnegative row-energy threshold, the named scalar logarithmic degree
satisfies the explicit row-energy direct-Taylor degree certificate. -/
theorem initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureDirectTaylorExplicitTailDegreeCertificate_of_logDegree
    (n r N : ℕ) (energyBound ε σ tolerance : ℝ)
    (hσ : 0 ≤ σ) (htolerance : 0 < tolerance) :
    InitializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureDirectTaylorExplicitTailDegreeCertificate
      n r N energyBound ε σ
      (initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureDirectTaylorLogDegree
        n r N energyBound ε σ tolerance)
      tolerance := by
  let C : ℝ := √(11 : ℝ) *
    initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchyAmplitude
      n r N energyBound ε σ *
    √(1 + (r : ℝ) * σ)
  have hC : 0 < C := by
    dsimp only [C,
      initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchyAmplitude]
    apply mul_pos
    · exact mul_pos (Real.sqrt_pos.2 (by norm_num)) (Real.exp_pos _)
    · apply Real.sqrt_pos.2
      have hrs : 0 ≤ (r : ℝ) * σ :=
        mul_nonneg (Nat.cast_nonneg r) hσ
      linarith
  refine ⟨ten_le_invTwoPowElevenLogDegree C tolerance, ?_⟩
  change ((2 : ℝ)⁻¹) ^
      (initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureDirectTaylorLogDegree
        n r N energyBound ε σ tolerance + 1) *
      (√(11 : ℝ) *
        initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchyAmplitude
          n r N energyBound ε σ *
        (initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureDirectTaylorLogDegree
          n r N energyBound ε σ tolerance + 1 : ℝ) ^ 11 *
        √(1 + (r : ℝ) * σ)) ≤ tolerance
  calc
    ((2 : ℝ)⁻¹) ^
        (initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureDirectTaylorLogDegree
          n r N energyBound ε σ tolerance + 1) *
        (√(11 : ℝ) *
          initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchyAmplitude
            n r N energyBound ε σ *
          (initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureDirectTaylorLogDegree
            n r N energyBound ε σ tolerance + 1 : ℝ) ^ 11 *
          √(1 + (r : ℝ) * σ)) =
        ((2 : ℝ)⁻¹) ^
          (initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureDirectTaylorLogDegree
            n r N energyBound ε σ tolerance + 1) *
          (C *
            (initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureDirectTaylorLogDegree
              n r N energyBound ε σ tolerance + 1 : ℝ) ^ 11) := by
          dsimp only [C]
          ring
    _ ≤ tolerance := by
      simpa only [initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureDirectTaylorLogDegree]
        using invTwo_pow_succ_mul_pow_eleven_mul_le_of_logDegree C tolerance hC htolerance

end

end MMNNTrain
