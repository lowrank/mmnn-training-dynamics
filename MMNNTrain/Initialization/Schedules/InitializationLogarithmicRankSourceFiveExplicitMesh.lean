import MMNNTrain.Initialization.Schedules.InitializationLogarithmicRankMeshCardinality
import MMNNTrain.Initialization.Schedules.InitializationLogarithmicRankSourceFiveData

/-!
The source five-row profile slack and the explicit width-cutoff compactified
mesh have a common deterministic budget at the manuscript logarithmic rank.
-/

namespace MMNNTrain

open Filter Topology

noncomputable section

/-- The explicit width-cutoff mesh excess is eventually smaller than a fixed
normalized source determinant budget. -/
theorem eventually_sourceFive_widthCutoffMeshExcess_lt_normalizedDetFloor
    {R d : ℝ} (hR : 0 < R) (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop,
      initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
        n (logarithmicHiddenRank R n)
        (initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
          n (logarithmicHiddenRank R n) (n : ℝ) (d / 100000))
        (n : ℝ) < d / 100000 := by
  let a : ℝ := d / 100000
  have ha : 0 < a := by
    dsimp only [a]
    positivity
  have hrank : ∀ᶠ n : ℕ in atTop, 1 ≤ logarithmicHiddenRank R n :=
    (tendsto_logarithmicHiddenRank_atTop hR).eventually (eventually_ge_atTop 1)
  have henergy : ∀ᶠ n : ℕ in atTop,
      2 * (logarithmicHiddenRank R n : ℝ) * (n : ℝ) *
        Real.exp (-(3 * (n : ℝ) / 2)) < a / 2 :=
    (tendsto_logarithmicHiddenRank_widthEnergyCharge_zero R).eventually
      (Iio_mem_nhds (half_pos ha))
  filter_upwards [eventually_gt_atTop 0, hrank, henergy] with n hn hrank henergy
  have hnPos : 0 < n := hn
  have hrPos : 0 < logarithmicHiddenRank R n :=
    lt_of_lt_of_le Nat.zero_lt_one hrank
  exact initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess_lt_of_choice
    hnPos hrPos (Nat.cast_nonneg _) ha (by simpa only [a] using henergy)

/-- A supplied normalized source floor and half-radius profile slack retain
their parameters after adjoining the explicit width-cutoff mesh excess. -/
theorem eventually_sourceFiveRelativeBandExplicitMeshData_logarithmicRank_of_data
    {R d delta rho : ℝ} (hR : 0 < R) (hd : 0 < d)
    (hdata : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ 5 * d ≤
          (initializationOuterFeatureMatrixFiberFivePopulationReference
            n (logarithmicHiddenRank R n)).det ∧
        2 / (9 * (logarithmicHiddenRank R n : ℝ) + 2) ≤ delta ∧
        (n : ℝ) * 4 *
            initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
              n delta (9 * rho * (n : ℝ)) <
          relativeBandReferenceEntryRadius n ((n : ℝ) ^ 5 * d) / 2) :
    ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ 5 * d ≤
          (initializationOuterFeatureMatrixFiberFivePopulationReference
            n (logarithmicHiddenRank R n)).det ∧
        2 / (9 * (logarithmicHiddenRank R n : ℝ) + 2) ≤ delta ∧
        (n : ℝ) * 4 *
            (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
              n delta (9 * rho * (n : ℝ)) +
            initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
              n (logarithmicHiddenRank R n)
              (initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
                n (logarithmicHiddenRank R n) (n : ℝ) (d / 100000))
              (n : ℝ)) <
          relativeBandReferenceEntryRadius n ((n : ℝ) ^ 5 * d) := by
  filter_upwards [eventually_ge_atTop 1, hdata,
    eventually_sourceFive_widthCutoffMeshExcess_lt_normalizedDetFloor hR hd]
    with n hn hdata hmesh
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  have hnNe : (n : ℝ) ≠ 0 := hnReal.ne'
  have hentry : relativeBandReferenceEntryRadius n ((n : ℝ) ^ 5 * d) =
      (n : ℝ) * d / 6250 := by
    unfold relativeBandReferenceEntryRadius relativeBandReferenceQuadraticMargin
    field_simp [hnNe]
    ring
  have hprofile : (n : ℝ) * 4 *
      initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
        n delta (9 * rho * (n : ℝ)) < (n : ℝ) * d / 12500 := by
    rw [hentry] at hdata
    nlinarith [hdata.2.2]
  have hmeshScaled : (n : ℝ) * 4 *
      initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
        n (logarithmicHiddenRank R n)
        (initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
          n (logarithmicHiddenRank R n) (n : ℝ) (d / 100000))
        (n : ℝ) < (n : ℝ) * d / 25000 := by
    calc
      (n : ℝ) * 4 *
          initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
            n (logarithmicHiddenRank R n)
            (initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
              n (logarithmicHiddenRank R n) (n : ℝ) (d / 100000))
            (n : ℝ) < (n : ℝ) * 4 * (d / 100000) := by gcongr
      _ = (n : ℝ) * d / 25000 := by ring
  refine ⟨hdata.1, hdata.2.1, ?_⟩
  rw [hentry]
  calc
    (n : ℝ) * 4 *
        (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
            n delta (9 * rho * (n : ℝ)) +
          initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
            n (logarithmicHiddenRank R n)
            (initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
              n (logarithmicHiddenRank R n) (n : ℝ) (d / 100000))
            (n : ℝ)) =
        (n : ℝ) * 4 *
            initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
              n delta (9 * rho * (n : ℝ)) +
          (n : ℝ) * 4 *
            initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
              n (logarithmicHiddenRank R n)
              (initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
                n (logarithmicHiddenRank R n) (n : ℝ) (d / 100000))
              (n : ℝ) := by ring
    _ < (n : ℝ) * d / 12500 + (n : ℝ) * d / 25000 :=
      add_lt_add hprofile hmeshScaled
    _ < (n : ℝ) * d / 6250 := by nlinarith [mul_pos hnReal hd]

/-- The literal source population floor, rank-admissible profile parameters,
and explicit width-cutoff mesh budget coexist eventually at logarithmic rank. -/
theorem exists_eventually_sourceFiveRelativeBandExplicitMeshData_logarithmicRank
    {R : ℝ} (hR : 0 < R) :
    ∃ d delta rho : ℝ, 0 < d ∧ 0 < delta ∧ delta < 1 ∧ 0 < rho ∧
      ∀ᶠ n : ℕ in atTop,
        (n : ℝ) ^ 5 * d ≤
          (initializationOuterFeatureMatrixFiberFivePopulationReference
            n (logarithmicHiddenRank R n)).det ∧
        2 / (9 * (logarithmicHiddenRank R n : ℝ) + 2) ≤ delta ∧
        (n : ℝ) * 4 *
            (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
              n delta (9 * rho * (n : ℝ)) +
            initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
              n (logarithmicHiddenRank R n)
              (initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
                n (logarithmicHiddenRank R n) (n : ℝ) (d / 100000))
              (n : ℝ)) <
          relativeBandReferenceEntryRadius n ((n : ℝ) ^ 5 * d) := by
  obtain ⟨d, delta, rho, hd, hdelta, hdelta_lt_one, hrho, hdata⟩ :=
    exists_sourceFiveRelativeBandData_logarithmicRank hR
  refine ⟨d, delta, rho, hd, hdelta, hdelta_lt_one, hrho, ?_⟩
  exact eventually_sourceFiveRelativeBandExplicitMeshData_logarithmicRank_of_data hR hd hdata

end

end MMNNTrain
