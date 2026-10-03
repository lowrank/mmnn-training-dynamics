import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolvedDegreeCertificate
import MMNNTrain.Initialization.Schedules.InitializationExplicitTailLogDegree

/-!
The explicit scalar logarithmic degree selected for the radius-seven,
mesh-resolved Cauchy certificate.  This only instantiates the deterministic
tail factor; it makes no width, mesh-cardinality, or probability-rate claim.
-/

namespace MMNNTrain

noncomputable section

/-- The scalar logarithmic degree for the mesh-resolved outer-feature Cauchy
envelope. -/
noncomputable def initializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolvedLogDegree
    (_n r _N : ℕ) (_energyBound meshError W D tolerance : ℝ) : ℕ :=
  invTwoPowElevenLogDegree
    (√(11 : ℝ) * Real.exp (Real.pi + meshError + D) *
      √(1 + (r : ℝ) * W ^ 2)) tolerance

/-- Every positive tolerance has a mesh-resolved direct-Taylor degree given
by the explicit scalar logarithmic schedule.  The mesh resolution and all
probability conditions remain independent hypotheses of the consumer theorem. -/
theorem initializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolvedDegreeCertificate_of_logDegree
    (n r N : ℕ) (energyBound meshError W D tolerance : ℝ)
    (htolerance : 0 < tolerance) :
    InitializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolvedDegreeCertificate
      n r N energyBound meshError W D
      (initializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolvedLogDegree
        n r N energyBound meshError W D tolerance)
      tolerance := by
  let C : ℝ := √(11 : ℝ) * Real.exp (Real.pi + meshError + D) *
    √(1 + (r : ℝ) * W ^ 2)
  have hC : 0 < C := by
    dsimp only [C]
    apply mul_pos
    · exact mul_pos (Real.sqrt_pos.2 (by norm_num)) (Real.exp_pos _)
    · apply Real.sqrt_pos.2
      positivity
  refine ⟨?_, ?_⟩
  · exact ten_le_invTwoPowElevenLogDegree C tolerance
  · change ((2 : ℝ)⁻¹) ^
        (initializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolvedLogDegree
          n r N energyBound meshError W D tolerance + 1) *
        (√(11 : ℝ) * Real.exp (Real.pi + meshError + D) *
          (initializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolvedLogDegree
            n r N energyBound meshError W D tolerance + 1 : ℝ) ^ 11 *
          √(1 + (r : ℝ) * W ^ 2)) ≤ tolerance
    calc
      ((2 : ℝ)⁻¹) ^
          (initializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolvedLogDegree
            n r N energyBound meshError W D tolerance + 1) *
          (√(11 : ℝ) * Real.exp (Real.pi + meshError + D) *
            (initializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolvedLogDegree
              n r N energyBound meshError W D tolerance + 1 : ℝ) ^ 11 *
            √(1 + (r : ℝ) * W ^ 2)) =
          ((2 : ℝ)⁻¹) ^
            (initializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolvedLogDegree
              n r N energyBound meshError W D tolerance + 1) *
            (C * (initializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolvedLogDegree
              n r N energyBound meshError W D tolerance + 1 : ℝ) ^ 11) := by
        dsimp only [C]
        ring
      _ ≤ tolerance := by
        simpa only [initializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolvedLogDegree]
          using invTwo_pow_succ_mul_pow_eleven_mul_le_of_logDegree C tolerance hC htolerance

end

end MMNNTrain
