import MMNNTrain.Initialization.Fields.AdaptedGrids.InitializationKernelAdaptedChordGridScaledFactorialHoeffdingRate
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryGaussianBudgetNonneg
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryGaussianBudgetLogarithmicRank
import MMNNTrain.Initialization.Schedules.InitializationLogarithmicRankMeshCardinality
import MMNNTrain.Initialization.Fields.AdaptedGrids.InitializationKernelAdaptedChordGridCosineRate

/-!
# Real form of the calibrated adapted determinant charge

All summands in the calibrated node ledger are nonnegative. We can therefore
assemble its `ENNReal.ofReal` pieces into one real scalar expression before
applying the existing asymptotic rate theorems.
-/

namespace MMNNTrain

open Filter
open scoped ENNReal

noncomputable section

/-- Scalar form of the calibrated actual-section adapted determinant
failure charge at one endpoint-grid node. -/
def scaledFactorialAdaptedChordGridNodeFailureChargeReal
    (n r sourceMesh kernelMesh : ℕ)
    (B A W H q delta eta tau sectionEpsilon cosineEpsilon sineEpsilon : ℝ) : ℝ :=
  scaledFactorialAdaptedChordGridHoeffdingCharge
      n sourceMesh sectionEpsilon sineEpsilon +
    (fullEntryGaussianFailureBudget n r B A W H + q / 8) +
    (((kernelMesh + 1 : ℕ) : ℝ) ^ 2 *
        initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
          n r delta eta +
      2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2))) +
    20 / ((n : ℝ) * cosineEpsilon ^ 2)

/-- The exact `ENNReal` node charge is the `ofReal` of its nonnegative scalar
form. This avoids repeated extended-real bookkeeping in the rate proof. -/
theorem scaledFactorialAdaptedChordGridNodeFailureCharge_eq_ofReal
    {n r sourceMesh kernelMesh : ℕ}
    (B A W H q delta eta tau sectionEpsilon cosineEpsilon sineEpsilon : ℝ)
    (hq : 0 ≤ q) (hn : 0 < n) (hcosine : 0 < cosineEpsilon) :
    scaledFactorialAdaptedChordGridNodeFailureCharge
        n r sourceMesh kernelMesh B A W H q delta eta tau
          sectionEpsilon cosineEpsilon sineEpsilon =
      ENNReal.ofReal (scaledFactorialAdaptedChordGridNodeFailureChargeReal
        n r sourceMesh kernelMesh B A W H q delta eta tau
          sectionEpsilon cosineEpsilon sineEpsilon) := by
  let source : ℝ := (((sourceMesh + 1 : ℕ) : ℝ) *
    (2 * Real.exp (-((n : ℝ) * sectionEpsilon) ^ 2 /
      (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
        boundedIntervalSubgaussianVariance (-1) 1))))
  let sine : ℝ := ∑ _ij : Fin 5 × Fin 5,
    4 * Real.exp (-(2 * sineEpsilon) ^ 2 /
      (2 * ∑ _k : Fin n,
        boundedIntervalSubgaussianVariance 0 ((n : ℝ)⁻¹ * (2 * 1) ^ 2)))
  let full : ℝ := fullEntryGaussianFailureBudget n r B A W H + q / 8
  let reference : ℝ :=
    (((kernelMesh + 1 : ℕ) : ℝ) ^ 2 *
        initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
          n r delta eta +
      2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2)))
  let cosine : ℝ := 20 / ((n : ℝ) * cosineEpsilon ^ 2)
  have hsource : 0 ≤ source := by dsimp only [source]; positivity
  have hsine : 0 ≤ sine := by
    dsimp only [sine]
    exact Finset.sum_nonneg fun _ _ ↦ by positivity
  have hfull : 0 ≤ full := by
    dsimp only [full]
    exact add_nonneg (fullEntryGaussianFailureBudget_nonneg n r B A W H) (by positivity)
  have hrel : 0 ≤
      initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
        n r delta eta := by
    unfold initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
    exact add_nonneg (uniformFixedBlockGaussianChordRelativeBandUniversalCharge_nonneg r delta)
      (by positivity)
  have hreference : 0 ≤ reference := by dsimp only [reference]; positivity
  have hcosine : 0 ≤ cosine := by dsimp only [cosine]; positivity
  change ENNReal.ofReal source +
      ((ENNReal.ofReal full + ENNReal.ofReal reference + ENNReal.ofReal cosine) +
        ENNReal.ofReal sine) = _
  rw [← ENNReal.ofReal_add hfull hreference,
    ← ENNReal.ofReal_add (add_nonneg hfull hreference) hcosine,
    ← ENNReal.ofReal_add
      (add_nonneg (add_nonneg hfull hreference) hcosine) hsine,
    ← ENNReal.ofReal_add hsource
      (add_nonneg (add_nonneg (add_nonneg hfull hreference) hcosine) hsine)]
  congr 1
  dsimp only [scaledFactorialAdaptedChordGridNodeFailureChargeReal,
    scaledFactorialAdaptedChordGridHoeffdingCharge, source, sine, full, reference, cosine]
  ring

/-- At fixed endpoint resolution, the complete calibrated node ledger,
including its logarithmic-rank reference mesh, is negligible at any chosen
inverse-logarithmic rate. -/
theorem eventually_scaledFactorialAdaptedChordGridNodeFailureChargeReal_fixedGrid_lt
    (N sourceMesh : ℕ) {R a delta rho sectionEpsilon cosineEpsilon sineEpsilon D : ℝ}
    (hR : 2 ≤ R) (ha : 0 < a)
    (hdelta : 0 < delta) (hdelta_lt_one : delta < 1) (hrho : 0 < rho)
    (hsection : 0 < sectionEpsilon) (hcosine : 0 < cosineEpsilon)
    (hsine : 0 < sineEpsilon) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      (((N + 1) ^ 2 : ℕ) : ℝ) *
        scaledFactorialAdaptedChordGridNodeFailureChargeReal n
          (logarithmicHiddenRank R n) sourceMesh
          (initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
            n (logarithmicHiddenRank R n) (n : ℝ) a)
          (fullEntryGaussianTrainableThreshold n (logarithmicHiddenRank R n)
            (logarithmicTailTolerance n (D + 1)))
          (fullEntryGaussianTrainableThreshold n (logarithmicHiddenRank R n)
            (logarithmicTailTolerance n (D + 1)))
          (fullEntryGaussianOuterThreshold n (logarithmicHiddenRank R n)
            (logarithmicTailTolerance n (D + 1)))
          (fullEntryGaussianTrainableThreshold n (logarithmicHiddenRank R n)
            (logarithmicTailTolerance n (D + 1)))
          (logarithmicTailTolerance n (D + 1)) delta (9 * rho * (n : ℝ))
          (n : ℝ) sectionEpsilon cosineEpsilon sineEpsilon <
        logarithmicTailTolerance n D := by
  let G : ℝ := (((N + 1) ^ 2 : ℕ) : ℝ)
  have hG : 0 < G := by dsimp [G]; positivity
  have hRpos : 0 < R := lt_of_lt_of_le (by norm_num) hR
  have hDpos : 0 < D + 1 := by linarith
  have hDnonneg : 0 ≤ D + 1 := hDpos.le
  have hfull := eventually_fullEntryGaussianFailureBudget_sharedQuantile_logarithmicRank_le
    hRpos hDpos
  have href :=
    eventually_four_mul_logarithmicRankMesh_gridSquared_mul_relativeBandReferenceCharge_lt
      hR ha hdelta hdelta_lt_one hrho hDnonneg
  have henergy := eventually_logarithmicHiddenRank_widthEnergyCharge_lt_logarithmicTailTolerance
    R (D + 1) hDnonneg
  have hlocal := eventually_fixedAdaptedChordGrid_HoeffdingCharge_lt_logarithmicTailTolerance
    N sourceMesh hsection hsine hDnonneg
  have hcos := eventually_fixedAdaptedChordGrid_cosineImageCharge_lt_logarithmicTailTolerance
    N hcosine (D + 1)
  have hscale := eventually_const_mul_logarithmicTailTolerance_succ_lt
    (4 * G + 3) D (by positivity)
  filter_upwards [hfull, href, henergy, hlocal, hcos, hscale,
    eventually_gt_atTop 1] with n hfull href henergy hlocal hcos hscale hn
  let q := logarithmicTailTolerance n (D + 1)
  let r := logarithmicHiddenRank R n
  let k := initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
    n r (n : ℝ) a
  let localCharge := scaledFactorialAdaptedChordGridHoeffdingCharge
    n sourceMesh sectionEpsilon sineEpsilon
  let full := fullEntryGaussianFailureBudget n r
    (fullEntryGaussianTrainableThreshold n r q)
    (fullEntryGaussianTrainableThreshold n r q)
    (fullEntryGaussianOuterThreshold n r q)
    (fullEntryGaussianTrainableThreshold n r q)
  let reference := (((k + 1 : ℕ) : ℝ) ^ 2) *
    initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
      n r delta (9 * rho * (n : ℝ))
  let energy := 2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * (n : ℝ) / 2))
  let cosine := 20 / ((n : ℝ) * cosineEpsilon ^ 2)
  have hq : 0 < q := logarithmicTailTolerance_pos hn (D + 1)
  have hfull' : full ≤ q := hfull
  have href' : 4 * reference < q := href
  have henergy' : energy < q := henergy
  have hlocal' : G * localCharge < q := hlocal
  have hcos' : G * cosine < q := hcos
  have hfullG := mul_le_mul_of_nonneg_left hfull' hG.le
  have hrefG := mul_lt_mul_of_pos_left href' hG
  have henergyG := mul_lt_mul_of_pos_left henergy' hG
  have hreal : G * (localCharge + (full + q / 8) + (reference + energy) + cosine) <
      (4 * G + 3) * q := by
    nlinarith
  change G * (localCharge + (full + q / 8) + (reference + energy) + cosine) <
    logarithmicTailTolerance n D
  exact hreal.trans hscale

/-- The complete calibrated grid charge has the same inverse-logarithmic
rate in the extended nonnegative reals used by probability estimates. -/
theorem eventually_scaledFactorialAdaptedChordGridNodeFailureCharge_fixedGrid_lt
    (N sourceMesh : ℕ) {R a delta rho sectionEpsilon cosineEpsilon sineEpsilon D : ℝ}
    (hR : 2 ≤ R) (ha : 0 < a)
    (hdelta : 0 < delta) (hdelta_lt_one : delta < 1) (hrho : 0 < rho)
    (hsection : 0 < sectionEpsilon) (hcosine : 0 < cosineEpsilon)
    (hsine : 0 < sineEpsilon) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      ((N + 1) ^ 2 : ℕ) *
        scaledFactorialAdaptedChordGridNodeFailureCharge n
          (logarithmicHiddenRank R n) sourceMesh
          (initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
            n (logarithmicHiddenRank R n) (n : ℝ) a)
          (fullEntryGaussianTrainableThreshold n (logarithmicHiddenRank R n)
            (logarithmicTailTolerance n (D + 1)))
          (fullEntryGaussianTrainableThreshold n (logarithmicHiddenRank R n)
            (logarithmicTailTolerance n (D + 1)))
          (fullEntryGaussianOuterThreshold n (logarithmicHiddenRank R n)
            (logarithmicTailTolerance n (D + 1)))
          (fullEntryGaussianTrainableThreshold n (logarithmicHiddenRank R n)
            (logarithmicTailTolerance n (D + 1)))
          (logarithmicTailTolerance n (D + 1)) delta (9 * rho * (n : ℝ))
          (n : ℝ) sectionEpsilon cosineEpsilon sineEpsilon <
        ENNReal.ofReal (logarithmicTailTolerance n D) := by
  have hreal := eventually_scaledFactorialAdaptedChordGridNodeFailureChargeReal_fixedGrid_lt
    N sourceMesh hR ha hdelta hdelta_lt_one hrho hsection hcosine hsine hD
  filter_upwards [hreal, eventually_gt_atTop 1] with n hreal hn
  have hq : 0 ≤ logarithmicTailTolerance n (D + 1) :=
    (logarithmicTailTolerance_pos hn (D + 1)).le
  have hnpos : 0 < n := Nat.zero_lt_of_lt hn
  rw [scaledFactorialAdaptedChordGridNodeFailureCharge_eq_ofReal
    _ _ _ _ _ _ _ _ _ _ _ hq hnpos hcosine]
  rw [← ENNReal.ofReal_natCast ((N + 1) ^ 2), ← ENNReal.ofReal_mul (by positivity :
    0 ≤ (((N + 1) ^ 2 : ℕ) : ℝ))]
  exact (ENNReal.ofReal_lt_ofReal_iff
    (logarithmicTailTolerance_pos hn D)).mpr hreal

end

end MMNNTrain
