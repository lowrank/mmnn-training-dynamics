import MMNNTrain.InitializationPostKickMatrixFieldConcreteUniformTail
import MMNNTrain.InitializationPostKickMatrixFieldScheduledGridCharge
import MMNNTrain.InitializationStandardizedAmplitudeEnergyShellLogTail
import MMNNTrain.InitializationOuterRowEnergyChiSquareTail

/-!
# Scheduled uniform initialized matrix-field tail

The concrete row-good event, amplitude shell, and deterministic paired grid
are combined at one logarithmic hidden-rank schedule.  The result controls
hidden sites selected after observing the initialization.
-/

namespace MMNNTrain

open Filter Topology MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- At logarithmic hidden rank, failure of the uniform matrix-field cap on
the manuscript hidden-value ball has an explicit inverse-log probability. -/
theorem eventually_initializationPostKickMatrixFieldBallBadEvent_measureReal_le_inverseLog
    (R D : ℝ) (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let B := standardizedAmplitudeEnergyShellLogThreshold n
      let T := postKickMatrixFieldGaussianGridThreshold n r D
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
          (initializationPostKickMatrixFieldBallBadEvent n r
            (2 * (n : ℝ) ^ 5) T (1 / (n : ℝ))) ≤
        6 * logarithmicTailTolerance n D := by
  have hrow :=
    eventually_outerRowFourthConcreteGoodEvent_failure_measureReal_le_two_inverseLog
      R D hR hD
  have hshell :=
    eventually_standardizedAmplitudeEnergyShell_logThreshold_failure_le_inverseLog R D
  have hgrid :=
    eventually_postKickMatrixField_scheduledGridCharge_le_inverseLog R D
      (by linarith) hD
  have hrank : ∀ᶠ n : ℕ in atTop, 1 ≤ logarithmicHiddenRank R n :=
    (tendsto_logarithmicHiddenRank_atTop (by linarith : 0 < R)).eventually
      (eventually_ge_atTop 1)
  filter_upwards [hrow, hshell, hgrid, hrank, eventually_ge_atTop 16]
    with n hrow hshell hgrid hr hn
  let r := logarithmicHiddenRank R n
  let B := standardizedAmplitudeEnergyShellLogThreshold n
  let T := postKickMatrixFieldGaussianGridThreshold n r D
  let H : ℝ := 1 / (n : ℝ)
  let radius : ℝ := 2 * (n : ℝ) ^ 5
  let ε := postKickMatrixFieldFineMesh n (B ^ 2) H
  let μ : Measure (InitializationCoordinate n r → ℝ) :=
    initializationProbabilitySpace n r
  let X := nonAmplitudeEnvironmentTuple n r
  let Env := outerRowFourthEnvironmentGoodEvent n r
  let rowBad := (initializationOuterRowFourthConcreteGoodEvent n r)ᶜ
  let shellBad := (initializationStandardizedOutputAmplitudeEnergyShellEvent n r B)ᶜ
  let q := logarithmicTailTolerance n D
  let gridCharge : ℝ :=
    (Fintype.card (hiddenSiteBallGridIndex r radius ε × fineUnitSphereGridIndex r ε) :
      ℝ) * 2 * Real.exp (-(T ^ 2 / (2 * (2 / (3 * (r : ℝ) ^ 2)))))
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hq : 0 ≤ q := by dsimp [q, logarithmicTailTolerance]; positivity
  have hX : Measurable X := by
    dsimp [X, nonAmplitudeEnvironmentTuple]
    exact measurable_pi_lambda _ fun j ↦ measurable_pi_apply _
  have hrowMap : (μ.map X) Envᶜ = μ rowBad := by
    rw [Measure.map_apply hX (measurableSet_outerRowFourthEnvironmentGoodEvent n r).compl]
    change μ ((X ⁻¹' Env)ᶜ) = μ rowBad
    rw [outerRowFourthEnvironmentGoodEvent_preimage_eq]
  have hrowReal : μ.real rowBad ≤ 2 * q := by
    simpa only [μ, rowBad, q, logarithmicTailTolerance] using hrow
  have hshellReal : μ.real shellBad ≤ q := by
    simpa only [μ, shellBad, B, q, logarithmicTailTolerance] using hshell
  have hgridReal : gridCharge ≤ q := by
    simpa only [gridCharge, radius, ε, H, T, B, r, q] using hgrid
  have hrowBound : (μ.map X) Envᶜ ≤ ENNReal.ofReal (2 * q) := by
    rw [hrowMap, ← ENNReal.ofReal_toReal (measure_ne_top μ rowBad)]
    exact ENNReal.ofReal_le_ofReal hrowReal
  have hshellBound : μ shellBad ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ shellBad)]
    exact ENNReal.ofReal_le_ofReal hshellReal
  have hgridBound : ENNReal.ofReal gridCharge ≤ ENNReal.ofReal q :=
    ENNReal.ofReal_le_ofReal hgridReal
  have htail : μ (initializationPostKickMatrixFieldBallBadEvent n r radius T H) ≤
      (μ.map X) Envᶜ + μ shellBad + ((μ.map X) Envᶜ + ENNReal.ofReal gridCharge) := by
    simpa only [μ, X, Env, shellBad, B, radius, T, H, gridCharge, ε,
      Fintype.card_prod, hiddenSiteBallGridIndex_card, Nat.cast_mul, mul_assoc, neg_div,
      postKickMatrixFieldManuscriptVariance, NNReal.coe_mk] using
      (initializationPostKickMatrixFieldBallBadEvent_measure_le_rowGood
        n r (by omega) (by omega) radius B T H
        (by positivity) (Real.sqrt_nonneg _) (postKickMatrixFieldGaussianGridThreshold_nonneg
          n r D) (by positivity))
  have hupper : μ (initializationPostKickMatrixFieldBallBadEvent n r radius T H) ≤
      ENNReal.ofReal (6 * q) := by
    calc
      μ (initializationPostKickMatrixFieldBallBadEvent n r radius T H) ≤
          (μ.map X) Envᶜ + μ shellBad +
            ((μ.map X) Envᶜ + ENNReal.ofReal gridCharge) := htail
      _ ≤ ENNReal.ofReal (2 * q) + ENNReal.ofReal q +
          (ENNReal.ofReal (2 * q) + ENNReal.ofReal q) := by
        exact add_le_add (add_le_add hrowBound hshellBound)
          (add_le_add hrowBound hgridBound)
      _ = ENNReal.ofReal ((2 * q + q) + (2 * q + q)) := by
        rw [ENNReal.ofReal_add (by positivity : 0 ≤ 2 * q + q)
          (by positivity : 0 ≤ 2 * q + q),
          ENNReal.ofReal_add (by positivity : 0 ≤ 2 * q) hq]
      _ = ENNReal.ofReal (6 * q) := by congr 1; ring
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hupper
  rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ 6 * q)] at hreal
  change μ.real (initializationPostKickMatrixFieldBallBadEvent n r radius T H) ≤
    6 * q at hreal
  simpa only [μ, r, radius, T, H, q] using hreal

#print axioms eventually_initializationPostKickMatrixFieldBallBadEvent_measureReal_le_inverseLog

end

end MMNNTrain
