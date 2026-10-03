import MMNNTrain.Initialization.Fields.AdaptedGrids.InitializationKernelAdaptedChordGridScaledFactorialBudgetSlack
import MMNNTrain.Initialization.Schedules.InitializationLogarithmicRankSourceProfileSlack
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryTailRate

/-!
# Explicit source and kernel meshes for the adapted determinant budget

The concentration rate needs a source mesh independent of width and the
specific kernel mesh for which the reference-tail cardinality was bounded.
This makes those choices visible in the deterministic budget theorem.
-/

namespace MMNNTrain

open Filter

noncomputable section

/-- A width-independent source mesh for a fixed positive error tolerance. -/
def scaledFactorialAdaptedDetSourceMeshChoice (a : ℝ) : ℕ := Nat.ceil (8 / a) + 1

theorem scaledFactorialAdaptedDetSourceMeshChoice_pos (a : ℝ) :
    0 < scaledFactorialAdaptedDetSourceMeshChoice a := by
  unfold scaledFactorialAdaptedDetSourceMeshChoice
  omega

/-- The deterministic determinant budget can be met with the same explicit
meshes used by the logarithmic-rank failure-rate estimate. -/
theorem exists_scaledFactorialAdaptedDetBudget_degree_for_explicit_meshes
    (n r : ℕ) (H L delta eta tau d a : ℝ)
    (hn : 0 < n) (hr : 0 < r) (htau : 0 ≤ tau)
    (hd : 0 < d) (ha : 0 < a) (ha_one : a ≤ 1)
    (ha_d : a ≤ d / 10000000000)
    (hprofile :
      0 ≤ initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
          n delta eta ∧
      initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
          n delta eta ≤ a)
    (henergy :
      2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2)) < a / 2) :
    ∃ M : ℕ,
      initializationFrozenHiddenTaylorScaledGaussianChordUniformError n r M H L ≤ 1 ∧
      (let sourceMesh := scaledFactorialAdaptedDetSourceMeshChoice a
       let kernelMesh :=
         initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
           n r tau a
       let deviation :=
         initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
           n delta eta
       let rho :=
         2 * (a / 2 + 4 / (sourceMesh : ℝ)) / 3 +
           (2 * (a / 2 + 2 *
               (initializationFrozenHiddenTaylorScaledGaussianChordUniformError n r M H L +
                 (deviation +
                   initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                     n r kernelMesh tau))) +
             (a / 2 +
               (initializationFrozenHiddenTaylorScaledGaussianChordUniformError n r M H L +
                 (deviation +
                   initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                     n r kernelMesh tau)))) / 3
       600 * rho * (1 + rho) ^ 4 ≤ d / (2 * 3 ^ 5)) := by
  let sourceMesh := scaledFactorialAdaptedDetSourceMeshChoice a
  let kernelMesh :=
    initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice n r tau a
  have hsourceMesh : 0 < sourceMesh := scaledFactorialAdaptedDetSourceMeshChoice_pos a
  have hsourceReal : 0 < (sourceMesh : ℝ) := by exact_mod_cast hsourceMesh
  have hsourceBound : 4 / (sourceMesh : ℝ) ≤ a := by
    have hchoice : 8 / a ≤ (sourceMesh : ℝ) := by
      dsimp only [sourceMesh, scaledFactorialAdaptedDetSourceMeshChoice]
      calc
        8 / a ≤ (Nat.ceil (8 / a) : ℝ) := Nat.le_ceil _
        _ ≤ ((Nat.ceil (8 / a) + 1 : ℕ) : ℝ) := by norm_num
    have hscaled : 8 ≤ (sourceMesh : ℝ) * a :=
      (div_le_iff₀ ha).mp hchoice
    exact (div_le_iff₀ hsourceReal).mpr (by linarith)
  have hmesh_lt :
      initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
        n r kernelMesh tau < a :=
    initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess_lt_of_choice
      hn hr htau ha henergy
  have hmesh_nonneg :
      0 ≤ initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
        n r kernelMesh tau := by
    unfold initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
    positivity
  obtain ⟨M, hsmall, hbudget⟩ :=
    exists_scaledFactorialTaylorDegree_for_adaptedDetBudget_of_small_errors
      n r sourceMesh kernelMesh H L
      (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
        n delta eta) tau (a / 2) (a / 2) (a / 2) d a
      hd ha.le ha_one ha_d
      ⟨by positivity, by linarith⟩
      ⟨by positivity, hsourceBound⟩
      ⟨by positivity, by linarith⟩
      ⟨by positivity, by linarith⟩
      hprofile ⟨hmesh_nonneg, hmesh_lt.le⟩
  exact ⟨M, hsmall, hbudget⟩

/-- At logarithmic rank, one fixed source mesh and the explicit kernel mesh
simultaneously meet the actual-section determinant comparison budget. -/
theorem exists_eventually_scaledFactorialAdaptedDetBudget_explicitMeshes_logarithmicRank
    {R d : ℝ} (hR : 0 < R) (hd : 0 < d) (H L : ℕ → ℝ) :
    ∃ delta rho : ℝ, 0 < delta ∧ delta < 1 ∧ 0 < rho ∧
      ∀ᶠ n : ℕ in atTop,
        2 / (9 * (logarithmicHiddenRank R n : ℝ) + 2) ≤ delta ∧
        ∃ M : ℕ,
          initializationFrozenHiddenTaylorScaledGaussianChordUniformError
            n (logarithmicHiddenRank R n) M (H n) (L n) ≤ 1 ∧
          (let a := min 1 (d / 10000000000)
           let sourceMesh := scaledFactorialAdaptedDetSourceMeshChoice a
           let kernelMesh :=
             initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
               n (logarithmicHiddenRank R n) (n : ℝ) a
           let deviation :=
             initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
               n delta (9 * rho * (n : ℝ))
           let rhoBudget :=
             2 * (a / 2 + 4 / (sourceMesh : ℝ)) / 3 +
               (2 * (a / 2 + 2 *
                   (initializationFrozenHiddenTaylorScaledGaussianChordUniformError
                     n (logarithmicHiddenRank R n) M (H n) (L n) +
                     (deviation +
                       initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                         n (logarithmicHiddenRank R n) kernelMesh (n : ℝ)))) +
                 (a / 2 +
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
  obtain ⟨M, hsmall, hbudget⟩ :=
    exists_scaledFactorialAdaptedDetBudget_degree_for_explicit_meshes
      n (logarithmicHiddenRank R n) (H n) (L n) delta (9 * rho * (n : ℝ))
      (n : ℝ) d a hn hr (by positivity) hd ha ha_one ha_d
      ⟨hprofile_nonneg, hprofile.2.le⟩ (by
        simpa only [mul_assoc] using henergy_small)
  refine ⟨hprofile.1, M, hsmall, ?_⟩
  simpa only [a] using hbudget

end

end MMNNTrain
