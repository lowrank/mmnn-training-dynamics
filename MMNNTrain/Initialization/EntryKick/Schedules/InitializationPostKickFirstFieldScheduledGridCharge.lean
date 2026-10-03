import MMNNTrain.Initialization.EntryKick.Schedules.InitializationPostKickFineGridLogarithmicSchedule
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickFirstFieldGaussianThreshold

/-!
# Scheduled initialized first-field grid charge

At polylogarithmic rank the concrete amplitude shell and paired-grid mesh
leave an inverse-logarithmic Gaussian charge for the first vector field.
-/

namespace MMNNTrain

open Filter Topology

noncomputable section

/-- The selected first-field finite-grid Gaussian charge has the prescribed
inverse-logarithmic rate with no free entropy or threshold hypothesis. -/
theorem eventually_postKickFirstField_scheduledGridCharge_le_inverseLog
    (R D : ℝ) (hR : 0 < R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let B := standardizedAmplitudeEnergyShellLogThreshold n
      let ε := postKickMatrixFieldFineMesh n (B ^ 2) (1 / (n : ℝ))
      (Fintype.card
        (hiddenSiteBallGridIndex r (2 * (n : ℝ) ^ 5) ε ×
          fineUnitSphereGridIndex r ε) : ℝ) *
          2 * Real.exp (-(postKickFirstFieldGaussianGridThreshold n D ^ 2 /
            (2 * (1 / (r : ℝ))))) ≤
        logarithmicTailTolerance n D := by
  have hrank : ∀ᶠ n : ℕ in atTop, 1 ≤ logarithmicHiddenRank R n :=
    (tendsto_logarithmicHiddenRank_atTop hR).eventually (eventually_ge_atTop 1)
  filter_upwards [eventually_ge_atTop 16,
    eventually_logarithmicHiddenRank_succ_le_width R,
    eventually_postKickFineGrid_logarithmicShell_mesh_floor,
    hrank] with n hn hrn hmesh hr
  let r := logarithmicHiddenRank R n
  let B := standardizedAmplitudeEnergyShellLogThreshold n
  let ε := postKickMatrixFieldFineMesh n (B ^ 2) (1 / (n : ℝ))
  have hεpos : 0 < ε :=
    (postKickMatrixFieldFineMesh_pos_le_one n (B ^ 2) (1 / (n : ℝ))
      (by positivity)).1
  exact postKickFineGrid_firstFieldExplicitThreshold_charge_le hn hr hrn
    (by positivity) le_rfl hεpos hmesh hεpos hmesh hD

/-- Under the manuscript's unit physical-amplitude shell, the scheduled
first-field grid charge has any prescribed polynomial width tail. -/
theorem eventually_postKickFirstField_unitEnergyShellGridCharge_le_inverseWidthPow
    (R D : ℝ) (hR : 0 < R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let ε := postKickMatrixFieldFineMesh n 1 (1 / (n : ℝ))
      (Fintype.card
        (hiddenSiteBallGridIndex r (2 * (n : ℝ) ^ 5) ε ×
          fineUnitSphereGridIndex r ε) : ℝ) *
          2 * Real.exp (-(postKickFirstFieldGaussianGridThreshold n D ^ 2 /
            (2 * (1 / (r : ℝ))))) ≤ ((n : ℝ) ^ D)⁻¹ := by
  have hrank : ∀ᶠ n : ℕ in atTop, 1 ≤ logarithmicHiddenRank R n :=
    (tendsto_logarithmicHiddenRank_atTop hR).eventually (eventually_ge_atTop 1)
  filter_upwards [eventually_ge_atTop 16,
    eventually_logarithmicHiddenRank_succ_le_width R,
    eventually_postKickFineGrid_unitEnergyShell_mesh_floor, hrank]
      with n hn hrn hmesh hr
  let r := logarithmicHiddenRank R n
  let ε := postKickMatrixFieldFineMesh n 1 (1 / (n : ℝ))
  have hεpos : 0 < ε :=
    (postKickMatrixFieldFineMesh_pos_le_one n 1 (1 / (n : ℝ)) (by positivity)).1
  exact postKickFineGrid_firstFieldExplicitThreshold_charge_le_inverseWidthPow
    hn hr hrn (by positivity) le_rfl hεpos hmesh hεpos hmesh hD

#print axioms eventually_postKickFirstField_scheduledGridCharge_le_inverseLog
#print axioms eventually_postKickFirstField_unitEnergyShellGridCharge_le_inverseWidthPow

end

end MMNNTrain
