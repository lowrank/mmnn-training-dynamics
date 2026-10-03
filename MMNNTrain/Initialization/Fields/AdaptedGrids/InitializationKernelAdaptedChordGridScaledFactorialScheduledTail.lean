import MMNNTrain.Initialization.Fields.AdaptedGrids.InitializationKernelAdaptedChordGridFixedResolution
import MMNNTrain.Initialization.Fields.AdaptedGrids.InitializationKernelAdaptedChordGridRankBoundedDegree
import MMNNTrain.Initialization.Fields.AdaptedGrids.InitializationKernelAdaptedChordGridScaledFactorialChargeReal
import MMNNTrain.Initialization.Fields.AdaptedGrids.InitializationKernelAdaptedChordGridGaussianQuantileAdmissibility

/-!
# Scheduled adapted determinant grid tail

The fixed reference determinant floor, explicit mesh-and-degree budget,
shared Gaussian quantiles, and calibrated extended-real failure charge are
assembled into one grid-event probability estimate.
-/

namespace MMNNTrain

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- At logarithmic hidden rank, the actual-section adapted determinant grid
event fails with an arbitrarily prescribed inverse-logarithmic probability.
The finite Taylor degree may depend on width, while the endpoint and source
grids and relative-band profile parameters are fixed. -/
theorem exists_eventually_scaledFactorialAdaptedChordGridDetEvent_tail_logarithmicRank_quarterRank
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∃ d : ℝ, ∃ N : ℕ, ∃ delta rho : ℝ,
      0 < d ∧ 0 < N ∧ 1600 / (N : ℝ) ≤ (d / (2 * 3 ^ 5)) / 2 ∧
      0 < delta ∧ delta < 1 ∧ 0 < rho ∧
      ∀ᶠ n : ℕ in atTop,
        ∃ M : ℕ,
          let r := logarithmicHiddenRank R n
          M = r / 4 ∧
          2 * (M + 3) < r ∧
          ((initializationProbabilitySpace n r :
              Measure (InitializationCoordinate n r → ℝ)).map
            (nonAmplitudeEnvironmentTuple n r))
            (frozenHiddenTaylorConditionalCosineKernelAdaptedChordGridDetEvent
              n r M N (d / (2 * 3 ^ 5)))ᶜ <
            ENNReal.ofReal (logarithmicTailTolerance n D) := by
  have hRpos : 0 < R := lt_of_lt_of_le (by norm_num) hR
  obtain ⟨d, N, hd, hN, hgridResolution, hdet⟩ :=
    exists_eventually_fixedAdaptedChordGridReferenceMargin_logarithmicRank hRpos
  let a : ℝ := min 1 (d / 10000000000)
  have ha : 0 < a := by
    dsimp only [a]
    exact lt_min (by norm_num) (by positivity)
  let sourceMesh := scaledFactorialAdaptedDetSourceMeshChoice a
  have hsourceMesh : 0 < sourceMesh := scaledFactorialAdaptedDetSourceMeshChoice_pos a
  let T : ℕ → ℝ := fun n ↦
    fullEntryGaussianTrainableThreshold n (logarithmicHiddenRank R n)
      (logarithmicTailTolerance n (D + 1))
  let O : ℕ → ℝ := fun n ↦
    fullEntryGaussianOuterThreshold n (logarithmicHiddenRank R n)
      (logarithmicTailTolerance n (D + 1))
  let L : ℕ → ℝ := fun n ↦
    factorialCauchyAllOrderCalibrationAmplitude (logarithmicHiddenRank R n)
      (logarithmicTailTolerance n (D + 1) / 8)
  obtain ⟨delta, rho, hdelta, hdeltaOne, hrho, hbudget⟩ :=
    exists_eventually_scaledFactorialAdaptedDetBudget_logarithmicRank_quarterRank
      hR hD hd
  have hadmissible := eventually_sharedGaussianQuantiles_adaptedGrid_admissible
    hRpos (show 0 < D + 1 by linarith)
  have hrate := eventually_scaledFactorialAdaptedChordGridNodeFailureCharge_fixedGrid_lt
    N sourceMesh hR ha hdelta hdeltaOne hrho
      (show 0 < a / 2 by positivity) (show 0 < a / 2 by positivity)
      (show 0 < a / 2 by positivity) hD
  refine ⟨d, N, delta, rho, hd, hN, hgridResolution,
    hdelta, hdeltaOne, hrho, ?_⟩
  filter_upwards [hdet, hbudget, hadmissible, hrate] with n hdet hbudget had hrate
  rcases hbudget with ⟨hdeltaRank, M, hM, hwidth, hsmall, hbudget⟩
  rcases had with ⟨hn, hrank, hq, hqOne, hT, hO, hcenter⟩
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 1)
  let kernelMesh :=
    initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
      n r (n : ℝ) a
  have hkernelMesh : 0 < kernelMesh :=
    initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice_pos
      n r (n : ℝ) a
  have htail :
      ((initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r))
        (frozenHiddenTaylorConditionalCosineKernelAdaptedChordGridDetEvent
          n r M N (d / (2 * 3 ^ 5)))ᶜ ≤
        ((N + 1) ^ 2 : ℕ) *
          scaledFactorialAdaptedChordGridNodeFailureCharge
            n r sourceMesh kernelMesh (T n) (T n) (O n) (T n)
            q delta (9 * rho * (n : ℝ)) (n : ℝ) (a / 2) (a / 2) (a / 2) := by
    apply measure_map_scaledFactorialAdaptedChordGridDetEvent_compl_le
      (k := ⟨0, hn⟩) (hn := Nat.ne_of_gt hn) (hr := Nat.ne_of_gt hrank)
      hN hkernelMesh (T n) (T n) (O n) (T n)
      delta (9 * rho * (n : ℝ)) (n : ℝ) (a / 2) (a / 2) (a / 2) d
      hq hqOne hsourceMesh (by positivity) (by positivity) (by positivity)
      hT hT hO hT hdelta.le hdeltaOne hdeltaRank
      (by positivity) (by positivity) hcenter
    · simpa only [L, T] using hsmall
    · exact hdet
    · simpa only [a, T, L, sourceMesh, kernelMesh, r, q] using hbudget
  refine ⟨M, ?_, ?_⟩
  · simpa only [r] using hM
  constructor
  · simpa only [r] using hwidth
  · exact htail.trans_lt (by simpa only [T, O, r, q, sourceMesh, kernelMesh] using hrate)

/-- The scheduled adapted grid tail with the original width-only interface. -/
theorem exists_eventually_scaledFactorialAdaptedChordGridDetEvent_tail_logarithmicRank_with_width
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∃ d : ℝ, ∃ N : ℕ, ∃ delta rho : ℝ,
      0 < d ∧ 0 < N ∧ 1600 / (N : ℝ) ≤ (d / (2 * 3 ^ 5)) / 2 ∧
      0 < delta ∧ delta < 1 ∧ 0 < rho ∧
      ∀ᶠ n : ℕ in atTop,
        ∃ M : ℕ,
          let r := logarithmicHiddenRank R n
          2 * (M + 3) < r ∧
          ((initializationProbabilitySpace n r :
              Measure (InitializationCoordinate n r → ℝ)).map
            (nonAmplitudeEnvironmentTuple n r))
            (frozenHiddenTaylorConditionalCosineKernelAdaptedChordGridDetEvent
              n r M N (d / (2 * 3 ^ 5)))ᶜ <
            ENNReal.ofReal (logarithmicTailTolerance n D) := by
  obtain ⟨d, N, delta, rho, hd, hN, hmesh, hdelta, hdeltaOne, hrho, htail⟩ :=
    exists_eventually_scaledFactorialAdaptedChordGridDetEvent_tail_logarithmicRank_quarterRank
      hR hD
  refine ⟨d, N, delta, rho, hd, hN, hmesh, hdelta, hdeltaOne, hrho, ?_⟩
  filter_upwards [htail] with n hn
  obtain ⟨M, _hM, hwidth, hprobability⟩ := hn
  exact ⟨M, hwidth, hprobability⟩

/-- At logarithmic hidden rank, the actual-section adapted determinant grid
event fails with an arbitrarily prescribed inverse-logarithmic probability.
The finite Taylor degree may depend on width, while the endpoint and source
grids and relative-band profile parameters are fixed. -/
theorem exists_eventually_scaledFactorialAdaptedChordGridDetEvent_tail_logarithmicRank
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∃ d : ℝ, ∃ N : ℕ, ∃ delta rho : ℝ,
      0 < d ∧ 0 < N ∧ 1600 / (N : ℝ) ≤ (d / (2 * 3 ^ 5)) / 2 ∧
      0 < delta ∧ delta < 1 ∧ 0 < rho ∧
      ∀ᶠ n : ℕ in atTop,
        ∃ M : ℕ,
          let r := logarithmicHiddenRank R n
          ((initializationProbabilitySpace n r :
              Measure (InitializationCoordinate n r → ℝ)).map
            (nonAmplitudeEnvironmentTuple n r))
            (frozenHiddenTaylorConditionalCosineKernelAdaptedChordGridDetEvent
              n r M N (d / (2 * 3 ^ 5)))ᶜ <
            ENNReal.ofReal (logarithmicTailTolerance n D) := by
  obtain ⟨d, N, delta, rho, hd, hN, hgridResolution, hdelta, hdeltaOne, hrho,
      htail⟩ :=
    exists_eventually_scaledFactorialAdaptedChordGridDetEvent_tail_logarithmicRank_with_width
      hR hD
  refine ⟨d, N, delta, rho, hd, hN, hgridResolution, hdelta, hdeltaOne, hrho, ?_⟩
  filter_upwards [htail] with n htail
  obtain ⟨M, _hwidth, hprobability⟩ := htail
  exact ⟨M, hprobability⟩

#print axioms exists_eventually_scaledFactorialAdaptedChordGridDetEvent_tail_logarithmicRank_quarterRank

end

end MMNNTrain
