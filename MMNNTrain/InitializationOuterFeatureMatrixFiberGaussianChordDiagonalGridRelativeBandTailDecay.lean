import MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordDiagonalGridCenteredDecay
import MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandRadiusEnvelopeGrid

/-!
The two summands of the grid-relative Gaussian-chord reference tail have one
compatible diagonal decay.
-/

namespace MMNNTrain

open Filter Topology

noncomputable section

/-- The literal compactified-grid multiple of the two-term relative-band
reference-tail charge tends to zero when width, rank, and energy cutoff are
chosen on the same diagonal and the profile tolerance is `9 rho t`. -/
theorem tendsto_diagonalMesh_gridSquared_mul_relativeBandReferenceTailRankCharge_zero
    {a delta rho : ℝ} (ha : 0 < a) (hdelta : 0 < delta) (hdelta_lt_one : delta < 1)
    (hrho : 0 < rho) :
    Tendsto (fun t : ℕ ↦
      ((initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
        t t (t : ℝ) a + 1 : ℕ) : ℝ) ^ 2 *
        initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
          t t delta (9 * rho * (t : ℝ))) atTop (𝓝 0) := by
  have hrank := tendsto_diagonalMesh_gridSquared_mul_relativeBandRankCharge_zero
    ha hdelta hdelta_lt_one
  have hprofile := tendsto_diagonalMesh_gridSquared_mul_profileHoeffdingCharge_zero ha hrho
  simpa only [initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge,
    mul_add, add_zero] using hrank.add hprofile

namespace RealTrigPolynomial

/-- The relative-band reference charge and the simultaneous centered
two-target charge have one common grid-compatible diagonal decay. -/
theorem tendsto_diagonalMesh_gridSquared_mul_relativeBandAndCenteredCharge_zero
    (target : RealTrigPolynomial) {a delta rho epsilon : ℝ} (ha : 0 < a)
    (hdelta : 0 < delta) (hdelta_lt_one : delta < 1) (hrho : 0 < rho)
    (hepsilon : 0 < epsilon) :
    Tendsto (fun t : ℕ ↦
      ((initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
        t t (t : ℝ) a + 1 : ℕ) : ℝ) ^ 2 *
        (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
          t t delta (9 * rho * (t : ℝ)) +
        8 * Real.exp (-epsilon ^ 2 /
          (2 * (target.centeredTargetL2BasisRepresentativeEnvelope ^ 4 / (t : ℝ))))))
      atTop (𝓝 0) := by
  have hreference :=
    tendsto_diagonalMesh_gridSquared_mul_relativeBandReferenceTailRankCharge_zero
      ha hdelta hdelta_lt_one hrho
  have hcentered :=
    tendsto_diagonalMesh_gridSquared_mul_targetBasisCenteredCharge_zero target ha hepsilon
  simpa only [mul_add, add_zero] using hreference.add hcentered

/-- The full diagonal failure ledger consisting of the compactified
relative-band charge, the centered target-test charge, and the all-row energy
charge tends to zero. -/
theorem tendsto_diagonalGaussianChord_jointFailureCharge_zero
    (target : RealTrigPolynomial) {a delta rho epsilon : ℝ} (ha : 0 < a)
    (hdelta : 0 < delta) (hdelta_lt_one : delta < 1) (hrho : 0 < rho)
    (hepsilon : 0 < epsilon) :
    Tendsto (fun t : ℕ ↦
      (((initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
          t t (t : ℝ) a + 1 : ℕ) : ℝ) ^ 2 *
          (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
            t t delta (9 * rho * (t : ℝ)) +
          8 * Real.exp (-epsilon ^ 2 /
            (2 * (target.centeredTargetL2BasisRepresentativeEnvelope ^ 4 / (t : ℝ))))) +
        2 * (t : ℝ) * (t : ℝ) * Real.exp (-(3 * (t : ℝ) / 2)))) atTop (𝓝 0) := by
  simpa only [add_zero] using
    (tendsto_diagonalMesh_gridSquared_mul_relativeBandAndCenteredCharge_zero
      target ha hdelta hdelta_lt_one hrho hepsilon).add
      tendsto_diagonalGaussianChord_energyCharge_zero

/-- The complete diagonal mesh/reference failure ledger satisfies every fixed
inverse-logarithmic budget. -/
theorem eventually_diagonalGaussianChord_jointFailureCharge_lt_logarithmicTailTolerance
    (target : RealTrigPolynomial) {a delta rho epsilon D K : ℝ} (ha : 0 < a)
    (hdelta : 0 < delta) (hdelta_lt_one : delta < 1) (hrho : 0 < rho)
    (hepsilon : 0 < epsilon) (hK : 0 ≤ K) (hD : 0 ≤ D) :
    ∀ᶠ t : ℕ in atTop,
      K * (((initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
          t t (t : ℝ) a + 1 : ℕ) : ℝ) ^ 2 *
          (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
            t t delta (9 * rho * (t : ℝ)) +
          8 * Real.exp (-epsilon ^ 2 /
            (2 * (target.centeredTargetL2BasisRepresentativeEnvelope ^ 4 / (t : ℝ))))) +
        2 * (t : ℝ) * (t : ℝ) * Real.exp (-(3 * (t : ℝ) / 2))) <
        logarithmicTailTolerance t D := by
  obtain ⟨cRank, hcRank, hRankCharge⟩ :=
    exists_pos_uniformFixedBlockGaussianChordRelativeBandUniversalCharge_exp_bound
      delta hdelta hdelta_lt_one
  let C := target.centeredTargetL2BasisRepresentativeEnvelope
  have hC : 0 < C := by
    dsimp only [C]
    exact target.centeredTargetL2BasisRepresentativeEnvelope_pos
  let cProfile : ℝ := 81 * rho ^ 2 / 8
  have hcProfile : 0 < cProfile := by
    dsimp only [cProfile]
    positivity
  let cCentered : ℝ := epsilon ^ 2 / (2 * C ^ 4)
  have hcCentered : 0 < cCentered := by
    dsimp only [cCentered]
    positivity
  have hRankRate :=
    eventually_diagonalMesh_gridSquared_mul_exp_neg_mul_lt_logarithmicTailTolerance
      ha (show 0 ≤ 8 * K by positivity) hcRank hD
  have hProfileRate :=
    eventually_diagonalMesh_gridSquared_mul_exp_neg_mul_lt_logarithmicTailTolerance
      ha (show 0 ≤ 8 * K by positivity) hcProfile hD
  have hCenteredRate :=
    eventually_diagonalMesh_gridSquared_mul_exp_neg_mul_lt_logarithmicTailTolerance
      ha (show 0 ≤ 32 * K by positivity) hcCentered hD
  have hEnergyRate := eventually_natCast_pow_mul_exp_neg_mul_lt_logarithmicTailTolerance
    (8 * K) (3 / 2) D 2 (by positivity) (by norm_num) hD
  filter_upwards [eventually_gt_atTop 1, hRankRate, hProfileRate, hCenteredRate, hEnergyRate]
    with t ht hRankRate hProfileRate hCenteredRate hEnergyRate
  have htReal : (t : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (lt_trans (by norm_num) ht))
  have hsum : (∑ _j ∈ (Finset.univ : Finset (Fin t)),
      boundedIntervalSubgaussianVariance 0 4) = (4 : NNReal) * (t : NNReal) := by
    norm_num [boundedIntervalSubgaussianVariance, Finset.sum_const, nsmul_eq_mul]
    ring
  have hProfileExponent : -(9 * rho * (t : ℝ)) ^ 2 /
      (2 * (↑(∑ _j ∈ (Finset.univ : Finset (Fin t)),
        boundedIntervalSubgaussianVariance 0 4) : ℝ)) = -(cProfile * (t : ℝ)) := by
    rw [show -(9 * rho * (t : ℝ)) ^ 2 /
        (2 * (↑(∑ _j ∈ (Finset.univ : Finset (Fin t)),
          boundedIntervalSubgaussianVariance 0 4) : ℝ)) =
        -((9 * rho * (t : ℝ)) ^ 2 /
          (2 * (↑(∑ _j ∈ (Finset.univ : Finset (Fin t)),
            boundedIntervalSubgaussianVariance 0 4) : ℝ))) by ring]
    rw [hsum]
    dsimp only [cProfile]
    push_cast
    field_simp
    ring
  have hCpow : C ^ 4 ≠ 0 := pow_ne_zero _ hC.ne'
  have hCenteredExponent :
      -epsilon ^ 2 / (2 * (C ^ 4 / (t : ℝ))) = -(cCentered * (t : ℝ)) := by
    dsimp only [cCentered]
    field_simp
  let G : ℝ :=
    ((initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
      t t (t : ℝ) a + 1 : ℕ) : ℝ) ^ 2
  have hG : 0 ≤ G := by
    dsimp only [G]
    exact sq_nonneg _
  have hRankTerm :
      4 * (K * (G * uniformFixedBlockGaussianChordRelativeBandUniversalCharge t delta)) <
        logarithmicTailTolerance t D := by
    calc
      4 * (K * (G * uniformFixedBlockGaussianChordRelativeBandUniversalCharge t delta)) =
          G * (4 * K * uniformFixedBlockGaussianChordRelativeBandUniversalCharge t delta) := by ring
      _ ≤ G * (4 * K * (2 * Real.exp (-(cRank * (t : ℝ))))) := by
        gcongr
        exact hRankCharge t
      _ = G * ((8 * K) * Real.exp (-(cRank * (t : ℝ)))) := by ring
      _ < logarithmicTailTolerance t D := by
        simpa only [G] using hRankRate
  have hProfileTerm :
      4 * (K * (G * (2 * Real.exp (-(9 * rho * (t : ℝ)) ^ 2 /
        (2 * ∑ _j ∈ (Finset.univ : Finset (Fin t)),
          boundedIntervalSubgaussianVariance 0 4))))) < logarithmicTailTolerance t D := by
    calc
      4 * (K * (G * (2 * Real.exp (-(9 * rho * (t : ℝ)) ^ 2 /
          (2 * ∑ _j ∈ (Finset.univ : Finset (Fin t)),
            boundedIntervalSubgaussianVariance 0 4))))) =
          G * ((8 * K) * Real.exp (-(9 * rho * (t : ℝ)) ^ 2 /
            (2 * ∑ _j ∈ (Finset.univ : Finset (Fin t)),
              boundedIntervalSubgaussianVariance 0 4))) := by ring
      _ < logarithmicTailTolerance t D := by
        simpa only [G, hProfileExponent] using hProfileRate
  have hCenteredTerm :
      4 * (K * (G * (8 * Real.exp (-epsilon ^ 2 /
        (2 * (target.centeredTargetL2BasisRepresentativeEnvelope ^ 4 / (t : ℝ))))))) <
        logarithmicTailTolerance t D := by
    calc
      4 * (K * (G * (8 * Real.exp (-epsilon ^ 2 /
          (2 * (target.centeredTargetL2BasisRepresentativeEnvelope ^ 4 / (t : ℝ))))))) =
          G * ((32 * K) * Real.exp (-epsilon ^ 2 /
            (2 * (target.centeredTargetL2BasisRepresentativeEnvelope ^ 4 / (t : ℝ))))) := by ring
      _ < logarithmicTailTolerance t D := by
        simpa only [G, C, hCenteredExponent] using hCenteredRate
  have hEnergyTerm :
      4 * (K * (2 * (t : ℝ) * (t : ℝ) * Real.exp (-(3 * (t : ℝ) / 2)))) <
        logarithmicTailTolerance t D := by
    calc
      4 * (K * (2 * (t : ℝ) * (t : ℝ) * Real.exp (-(3 * (t : ℝ) / 2)))) =
          (8 * K) * ((t : ℝ) ^ 2 * Real.exp (-((3 / 2) * (t : ℝ)))) := by ring
      _ < logarithmicTailTolerance t D := by
        convert hEnergyRate using 1 <;> ring
  change K * (G *
      (uniformFixedBlockGaussianChordRelativeBandUniversalCharge t delta +
        2 * Real.exp (-(9 * rho * (t : ℝ)) ^ 2 /
          (2 * ∑ _j ∈ (Finset.univ : Finset (Fin t)),
            boundedIntervalSubgaussianVariance 0 4)) +
        8 * Real.exp (-epsilon ^ 2 /
          (2 * (C ^ 4 / (t : ℝ))))) +
      2 * (t : ℝ) * (t : ℝ) * Real.exp (-(3 * (t : ℝ) / 2))) <
        logarithmicTailTolerance t D
  nlinarith

/-- A single large diagonal parameter makes the complete displayed failure
ledger smaller than any prescribed positive budget. -/
theorem exists_diagonalGaussianChord_jointFailureCharge_lt
    (target : RealTrigPolynomial) {a delta rho epsilon q : ℝ} (ha : 0 < a)
    (hdelta : 0 < delta) (hdelta_lt_one : delta < 1) (hrho : 0 < rho)
    (hepsilon : 0 < epsilon) (hq : 0 < q) :
    ∃ t : ℕ, 5 ≤ t ∧
      (((initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
          t t (t : ℝ) a + 1 : ℕ) : ℝ) ^ 2 *
          (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
            t t delta (9 * rho * (t : ℝ)) +
          8 * Real.exp (-epsilon ^ 2 /
            (2 * (target.centeredTargetL2BasisRepresentativeEnvelope ^ 4 / (t : ℝ))))) +
        2 * (t : ℝ) * (t : ℝ) * Real.exp (-(3 * (t : ℝ) / 2))) < q := by
  obtain ⟨t, ht, htail⟩ := ((eventually_ge_atTop 5).and
    ((tendsto_diagonalGaussianChord_jointFailureCharge_zero target ha hdelta hdelta_lt_one
      hrho hepsilon).eventually (Iio_mem_nhds hq))).exists
  exact ⟨t, ht, htail⟩

end RealTrigPolynomial

end

end MMNNTrain
