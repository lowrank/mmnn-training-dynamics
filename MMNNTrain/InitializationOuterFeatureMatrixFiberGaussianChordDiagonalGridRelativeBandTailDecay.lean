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
