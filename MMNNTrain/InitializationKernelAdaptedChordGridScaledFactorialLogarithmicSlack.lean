import MMNNTrain.InitializationKernelAdaptedChordGridScaledFactorialBudgetSlack
import MMNNTrain.InitializationLogarithmicRankSourceProfileSlack
import MMNNTrain.InitializationFullEntryTailRate

/-!
# Determinant comparison slack at the logarithmic hidden rank

The reference determinant floor is fixed and positive. At logarithmic rank,
one fixed relative-band profile eventually fits any prescribed positive
scalar tolerance. The width-energy remainder also tends to zero. Thus the
source mesh, kernel mesh, concentration tolerances, and Taylor degree can be
selected together at every sufficiently large width.
-/

namespace MMNNTrain

open Filter

noncomputable section

/-- At a logarithmic hidden rank, a fixed positive determinant floor yields
an eventually admissible relative-band profile and finite meshes and degree
meeting the actual determinant comparison budget. The amplitude bounds may
depend on width; they do not affect existence of the Taylor degree. -/
theorem exists_eventually_scaledFactorialAdaptedDetBudget_logarithmicRank
    {R d : ℝ} (hR : 0 < R) (hd : 0 < d) (H L : ℕ → ℝ) :
    ∃ delta rho : ℝ, 0 < delta ∧ delta < 1 ∧ 0 < rho ∧
      ∀ᶠ n : ℕ in atTop,
        2 / (9 * (logarithmicHiddenRank R n : ℝ) + 2) ≤ delta ∧
        ∃ sourceMesh kernelMesh M : ℕ,
          0 < sourceMesh ∧ 0 < kernelMesh ∧
          initializationFrozenHiddenTaylorScaledGaussianChordUniformError
            n (logarithmicHiddenRank R n) M (H n) (L n) ≤ 1 ∧
          (let deviation :=
            initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
              n delta (9 * rho * (n : ℝ))
           let rhoBudget :=
            2 * ((min 1 (d / 10000000000)) / 2 + 4 / (sourceMesh : ℝ)) / 3 +
              (2 * ((min 1 (d / 10000000000)) / 2 + 2 *
                  (initializationFrozenHiddenTaylorScaledGaussianChordUniformError
                    n (logarithmicHiddenRank R n) M (H n) (L n) +
                    (deviation +
                      initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                        n (logarithmicHiddenRank R n) kernelMesh (n : ℝ)))) +
                ((min 1 (d / 10000000000)) / 2 +
                  (initializationFrozenHiddenTaylorScaledGaussianChordUniformError
                    n (logarithmicHiddenRank R n) M (H n) (L n) +
                    (deviation +
                      initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                        n (logarithmicHiddenRank R n) kernelMesh (n : ℝ))))) / 3
           600 * rhoBudget * (1 + rhoBudget) ^ 4 ≤ d / (2 * 3 ^ 5)) := by
  let a : ℝ := min 1 (d / 10000000000)
  have ha : 0 < a := by
    dsimp only [a]
    exact lt_min (by norm_num) (by positivity)
  have ha_one : a ≤ 1 := min_le_left _ _
  have ha_d : a ≤ d / 10000000000 := min_le_right _ _
  obtain ⟨delta, rho, hdelta, hdelta_lt_one, hrho, hprofile⟩ :=
    exists_eventually_relativeBandProfileMeshDeviation_lt_logarithmicRank hR ha
  refine ⟨delta, rho, hdelta, hdelta_lt_one, hrho, ?_⟩
  have henergy :=
    eventually_logarithmicHiddenRank_widthEnergyCharge_lt_logarithmicTailTolerance
      R 1 (by norm_num)
  have htail := eventually_logarithmicTailTolerance_lt
    (zeta := (1 : ℝ)) (q := a / 2) (by norm_num) (by positivity)
  filter_upwards [hprofile, henergy, htail, eventually_gt_atTop 0,
    (tendsto_logarithmicHiddenRank_atTop hR).eventually (eventually_ge_atTop 1)]
    with n hprofile henergy htail hn hr
  have hprofile_nonneg :
      0 ≤ initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
        n delta (9 * rho * (n : ℝ)) := by
    unfold initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
    have hnReal : 0 < (n : ℝ) := by exact_mod_cast hn
    positivity
  have henergy_small :
      2 * (logarithmicHiddenRank R n : ℝ) * (n : ℝ) *
        Real.exp (-(3 * (n : ℝ) / 2)) < a / 2 := lt_trans henergy htail
  obtain ⟨sourceMesh, kernelMesh, M, hsourceMesh, hkernelMesh, hsmall, hbudget⟩ :=
    exists_scaledFactorialAdaptedDetBudget_meshes_and_degree
      n (logarithmicHiddenRank R n) (H n) (L n) delta (9 * rho * (n : ℝ))
      (n : ℝ) d a hn hr (by positivity) hd ha ha_one ha_d
      ⟨hprofile_nonneg, hprofile.2.le⟩ (by
        simpa only [mul_assoc] using henergy_small)
  refine ⟨hprofile.1, sourceMesh, kernelMesh, M,
    hsourceMesh, hkernelMesh, hsmall, ?_⟩
  simpa only [a] using hbudget

end

end MMNNTrain
