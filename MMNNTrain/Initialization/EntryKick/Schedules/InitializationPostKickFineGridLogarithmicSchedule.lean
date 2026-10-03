import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickFineGridEntropyCalibration
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationStandardizedAmplitudeEnergyShellLogThreshold
import MMNNTrain.Initialization.Reference.InitializationPositiveStrictLocalizedHighRadiusCap

/-!
# Calibrated matrix-field grid at logarithmic hidden rank

The physical amplitude energy supplied by the logarithmic Gaussian shell is
`4 log n`. Eventually this is below the width, so the polynomial mesh and
paired-grid entropy lemmas apply with the concrete manuscript parameters.
-/

namespace MMNNTrain

open Filter Topology

noncomputable section

/-- The squared logarithmic amplitude-shell radius is eventually below width. -/
theorem eventually_standardizedAmplitudeEnergyShellLogThreshold_sq_le_width :
    ∀ᶠ n : ℕ in atTop,
      (standardizedAmplitudeEnergyShellLogThreshold n) ^ 2 ≤ (n : ℝ) := by
  have hsmall :=
    ((isLittleO_log_rpow_rpow_atTop (1 : ℝ)
      (by norm_num : (0 : ℝ) < 1)).comp_tendsto
        tendsto_natCast_atTop_atTop).const_mul_left 4
  filter_upwards [hsmall.eventuallyLE, eventually_ge_atTop 16] with n hbound hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlogpos : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hbound' : 4 * Real.log (n : ℝ) ≤ (n : ℝ) := by
    have h := hbound
    simpa only [Function.comp_apply, Real.rpow_one, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ 4 * Real.log (n : ℝ)),
      abs_of_pos hnpos] using h
  simpa only [standardizedAmplitudeEnergyShellLogThreshold,
    Real.sq_sqrt (by positivity : 0 ≤ 4 * Real.log (n : ℝ))] using hbound'

/-- The logarithmic hidden rank plus one is eventually no larger than width. -/
theorem eventually_logarithmicHiddenRank_succ_le_width (R : ℝ) :
    ∀ᶠ n : ℕ in atTop, logarithmicHiddenRank R n + 1 ≤ n := by
  have hrank := eventually_logarithmicHiddenRank_succ_le_subpower R (1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [hrank, eventually_ge_atTop 16] with n hrank hn
  have hnreal : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hsqrt : Real.sqrt (n : ℝ) ≤ n := by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · nlinarith [sq_nonneg ((n : ℝ) - 1)]
  have hcast : ((logarithmicHiddenRank R n + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
    calc
      _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) := hrank
      _ = Real.sqrt (n : ℝ) := (Real.sqrt_eq_rpow _).symm
      _ ≤ (n : ℝ) := hsqrt
  exact_mod_cast hcast

/-- The concrete logarithmic-shell mesh is eventually at least `n⁻³`. -/
theorem eventually_postKickFineGrid_logarithmicShell_mesh_floor :
    ∀ᶠ n : ℕ in atTop,
      1 / (n : ℝ) ^ 3 ≤
        postKickMatrixFieldFineMesh n
          ((standardizedAmplitudeEnergyShellLogThreshold n) ^ 2)
          (1 / (n : ℝ)) := by
  filter_upwards [eventually_ge_atTop 16,
    eventually_standardizedAmplitudeEnergyShellLogThreshold_sq_le_width]
      with n hn hE
  exact postKickMatrixFieldFineMesh_ge_inv_width_cube_of_energy_le_width
    hn hE le_rfl

/-- At logarithmic hidden rank, the concrete paired grid has at most
`n^(15r)` points for all sufficiently large widths. -/
theorem eventually_postKickFineGrid_logarithmicShell_card_le_width_pow (R : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      Fintype.card
        (hiddenSiteBallGridIndex (logarithmicHiddenRank R n)
            (2 * (n : ℝ) ^ 5)
            (postKickMatrixFieldFineMesh n
              ((standardizedAmplitudeEnergyShellLogThreshold n) ^ 2)
              (1 / (n : ℝ))) ×
          fineUnitSphereGridIndex (logarithmicHiddenRank R n)
            (postKickMatrixFieldFineMesh n
              ((standardizedAmplitudeEnergyShellLogThreshold n) ^ 2)
              (1 / (n : ℝ)))) ≤
        n ^ (15 * logarithmicHiddenRank R n) := by
  filter_upwards [eventually_ge_atTop 16,
    eventually_logarithmicHiddenRank_succ_le_width R,
    eventually_standardizedAmplitudeEnergyShellLogThreshold_sq_le_width]
      with n hn hr hE
  exact postKickMatrixFieldCalibratedFineGrid_card_le_width_pow_of_energy_le_width
    hn hr (by positivity) le_rfl hE le_rfl

/-- With the physical unit-energy shell, the fine mesh still has the
polynomial floor required by the paired-grid entropy estimate. -/
theorem eventually_postKickFineGrid_unitEnergyShell_mesh_floor :
    ∀ᶠ n : ℕ in atTop,
      1 / (n : ℝ) ^ 3 ≤ postKickMatrixFieldFineMesh n 1 (1 / (n : ℝ)) := by
  filter_upwards [eventually_ge_atTop 16] with n hn
  exact postKickMatrixFieldFineMesh_ge_inv_width_cube_of_energy_le_width
    hn (by exact_mod_cast (show 1 ≤ n by omega)) le_rfl

/-- At logarithmic hidden rank, the unit-energy-shell paired grid still has
at most `n^(15r)` sites and directions. -/
theorem eventually_postKickFineGrid_unitEnergyShell_card_le_width_pow (R : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      Fintype.card
        (hiddenSiteBallGridIndex (logarithmicHiddenRank R n)
            (2 * (n : ℝ) ^ 5)
            (postKickMatrixFieldFineMesh n 1 (1 / (n : ℝ))) ×
          fineUnitSphereGridIndex (logarithmicHiddenRank R n)
            (postKickMatrixFieldFineMesh n 1 (1 / (n : ℝ)))) ≤
        n ^ (15 * logarithmicHiddenRank R n) := by
  filter_upwards [eventually_ge_atTop 16,
    eventually_logarithmicHiddenRank_succ_le_width R] with n hn hr
  exact postKickMatrixFieldCalibratedFineGrid_card_le_width_pow_of_energy_le_width
    hn hr (by positivity) le_rfl
      (by exact_mod_cast (show 1 ≤ n by omega)) le_rfl

#print axioms eventually_postKickFineGrid_logarithmicShell_card_le_width_pow
#print axioms eventually_postKickFineGrid_unitEnergyShell_mesh_floor
#print axioms eventually_postKickFineGrid_unitEnergyShell_card_le_width_pow

end

end MMNNTrain
