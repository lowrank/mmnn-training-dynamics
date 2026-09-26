import MMNNTrain.InitializationKernelAdaptedChordSharedLogarithmicTail
import MMNNTrain.InitializationKernelAdaptedChordExactEnergySchedule
import MMNNTrain.InitializationKernelAdaptedChordExactEnergyGlobalTail

/-!
# TeX target: `lem: readable shell renewal`

This paper-facing owner synchronizes the reference-field tail, its common
environment schedule, and the quarter-power exact-energy budget. The literal
uniform point-score lower tail is a later, still-open step.
-/

namespace MMNNTrain

open Filter MeasureTheory
open scoped ENNReal Real

noncomputable section

/-- One event schedule carries the cubic-scale reference-field charge and
the exact-energy compatibility data needed by the shell-renewal proof. -/
theorem eventually_shellRenewal_cubicExactEnergySchedule
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) (target : RealTrigPolynomial) :
    ∃ N : ℕ, ∃ delta : ℝ, 0 < N ∧ 0 < delta ∧
      ∀ᶠ n : ℕ in atTop,
        ∃ M : ℕ,
          let r := logarithmicHiddenRank R n
          M = r / 4 ∧
          2 * (M + 3) < r ∧
          let B := fullEntryGaussianTrainableThreshold n r
            (logarithmicTailTolerance n (D + 5))
          let L := B + target.coefficientSum +
            frozenResidualNormLogarithmicRadius n (D + 3)
          let rho := (n : ℝ) ^ (-(1 : ℝ) / 4)
          let q := logarithmicTailTolerance n ((D + 1) / 3)
          let u := q / (8 * (1 + L))
          scheduledAdaptedChordGoodEnvironmentFailure n r M N delta B <
              ENNReal.ofReal (logarithmicTailTolerance n (D + 3)) ∧
            (initializationProbabilitySpace n r :
                Measure (InitializationCoordinate n r → ℝ))
              {z | ∃ p : CompactifiedChordEndpoint,
                ‖frozenReferenceCosineCompactifiedField n r M
                  (nonAmplitudeEnvironmentTuple n r z) target
                  (initializationStandardizedOutputAmplitudeEuclideanVector n r z) p‖ ≤ u} <
              ENNReal.ofReal (logarithmicTailTolerance n D) ∧
            0 < rho ∧
            0 < u ∧
            3 * (u ^ 2 / 6 + rho * L ^ 2) ≤ u ^ 2 ∧
            ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / rho ^ 2) <
              ENNReal.ofReal (logarithmicTailTolerance n D) := by
  obtain ⟨N, delta, hN, hdelta, hfield⟩ :=
    exists_eventually_shared_scheduledEnvironment_referenceField_tail_cubicScale
      hR hD target
  have henergy :=
    eventually_quarterPower_exactEnergy_compatibility_separateThresholdCharge
      (R := R) (D₁ := D + 5) (D₂ := D + 3)
      (Dthreshold := (D + 1) / 3) (Dcharge := D) target (by linarith) (by linarith)
  refine ⟨N, delta, hN, hdelta, ?_⟩
  filter_upwards [hfield, henergy] with n hfield henergy
  obtain ⟨M, hquarter, hwidth, hgood, hsmall⟩ := hfield
  obtain ⟨hrho, hu, hcompat, hcharge⟩ := henergy
  refine ⟨M, ?_⟩
  dsimp only
  exact ⟨hquarter, hwidth, hgood, hsmall, hrho, hu, hcompat, hcharge⟩

/-- The shared cubic field schedule gives the paper's lower-tail input for
the exact compactified coefficient energy, with an explicit five-charge
inverse-log bound. -/
theorem eventually_shellRenewal_compactifiedCoefficientEnergyTail
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) (target : RealTrigPolynomial) :
    ∃ N : ℕ, ∃ delta : ℝ, 0 < N ∧ 0 < delta ∧
      ∀ᶠ n : ℕ in atTop,
        ∃ M : ℕ,
          let r := logarithmicHiddenRank R n
          M = r / 4 ∧
          2 * (M + 3) < r ∧
          let B := fullEntryGaussianTrainableThreshold n r
            (logarithmicTailTolerance n (D + 5))
          let L := B + target.coefficientSum +
            frozenResidualNormLogarithmicRadius n (D + 3)
          let q := ENNReal.ofReal (logarithmicTailTolerance n D)
          let u := logarithmicTailTolerance n ((D + 1) / 3) / (8 * (1 + L))
          (initializationProbabilitySpace n r :
              Measure (InitializationCoordinate n r → ℝ))
            {z | ∃ p : CompactifiedChordEndpoint,
              compactifiedChordConditionalCoefficientEnergy n r M target p.1.1 p.1.2
                (nonAmplitudeEnvironmentTuple n r z)
                (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤ u ^ 2 / 6} ≤
            5 * q := by
  obtain ⟨N, delta, hN, hdelta, hdata⟩ :=
    eventually_shellRenewal_cubicExactEnergySchedule hR hD target
  have hlogAtTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog := hlogAtTop.eventually (eventually_gt_atTop 1)
  refine ⟨N, delta, hN, hdelta, ?_⟩
  filter_upwards [hdata, hlog, eventually_gt_atTop (1 : ℕ)]
    with n hdata hlog hn
  obtain ⟨M, hquarter, hwidth, hgood, hfield, hrho, hu, hcompat, hcov⟩ := hdata
  let r := logarithmicHiddenRank R n
  let B := fullEntryGaussianTrainableThreshold n r
    (logarithmicTailTolerance n (D + 5))
  let rho := (n : ℝ) ^ (-(1 : ℝ) / 4)
  let q := ENNReal.ofReal (logarithmicTailTolerance n D)
  let Lbig := B + target.coefficientSum + frozenResidualNormLogarithmicRadius n (D + 3)
  let u := logarithmicTailTolerance n ((D + 1) / 3) / (8 * (1 + Lbig))
  let L := B + target.coefficientSum + frozenResidualNormLogarithmicRadius n D
  let g := scheduledAdaptedChordGoodEnvironmentFailure n r M N delta B
  have hn0 : n ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt hn)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hlogOne : 1 ≤ Real.log (n : ℝ) := by linarith
  have hresSq : frozenResidualNormLogarithmicRadius n D ^ 2 ≤
      frozenResidualNormLogarithmicRadius n (D + 3) ^ 2 := by
    rw [frozenResidualNormLogarithmicRadius_sq hD hlog,
      frozenResidualNormLogarithmicRadius_sq (by linarith) hlog]
    have hll : 0 ≤ Real.log (Real.log (n : ℝ)) := Real.log_nonneg hlog.le
    nlinarith
  have hres : frozenResidualNormLogarithmicRadius n D ≤
      frozenResidualNormLogarithmicRadius n (D + 3) := by
    have hleft := frozenResidualNormLogarithmicRadius_nonneg n D
    have hright := frozenResidualNormLogarithmicRadius_nonneg n (D + 3)
    nlinarith
  have hLsmall : 0 ≤ L := by
    dsimp only [L]
    have hcoeff := target.coefficientSum_nonneg
    have hres' := frozenResidualNormLogarithmicRadius_nonneg n D
    linarith
  have hLschedule : 0 ≤ Lbig := by
    dsimp only [Lbig]
    have hcoeff := target.coefficientSum_nonneg
    have hres' := frozenResidualNormLogarithmicRadius_nonneg n (D + 3)
    linarith
  have hLorder : L ≤ Lbig := by
    dsimp only [L, Lbig]
    linarith
  have hLsq : L ^ 2 ≤ Lbig ^ 2 := by
    exact (sq_le_sq₀ hLsmall hLschedule).2 hLorder
  have hcompatSmall : 3 * (u ^ 2 / 6 + rho * L ^ 2) ≤ u ^ 2 := by
    have hcompatSchedule :
        3 * (u ^ 2 / 6 + rho * Lbig ^ 2) ≤ u ^ 2 := by
      simpa only [u, rho, Lbig, B, r] using hcompat
    calc
      3 * (u ^ 2 / 6 + rho * L ^ 2) ≤
          3 * (u ^ 2 / 6 + rho *
            (B + target.coefficientSum +
              frozenResidualNormLogarithmicRadius n (D + 3)) ^ 2) := by
                gcongr
      _ ≤ u ^ 2 := hcompatSchedule
  have htolMono : logarithmicTailTolerance n (D + 3) ≤
      logarithmicTailTolerance n D := by
    unfold logarithmicTailTolerance
    exact Real.rpow_le_rpow_of_exponent_le hlogOne (by linarith)
  have hg : g ≤ q := by
    have hgood' : g < ENNReal.ofReal (logarithmicTailTolerance n (D + 3)) := by
      simpa only [g, B, r, scheduledAdaptedChordGoodEnvironmentFailure] using hgood
    exact hgood'.le.trans (ENNReal.ofReal_le_ofReal htolMono)
  have hfield' :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))
        {z | ∃ p : CompactifiedChordEndpoint,
          ‖frozenReferenceCosineCompactifiedField n r M
            (nonAmplitudeEnvironmentTuple n r z) target
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z) p‖ ≤ u} ≤ q :=
    by simpa only [r, u, q, Lbig, B] using hfield.le
  have hrho' : 0 < rho := by simpa only [rho] using hrho
  have hu' : 0 < u := by simpa only [u, Lbig, B, r] using hu
  have henergy :=
    measure_compactifiedChordConditionalCoefficientEnergy_continuumSmallBall_le_charges
    (n := n) (r := r) (M := M) (N := N) hn0 target delta B D hB hD hlog
      (radius := rho) (t := u ^ 2 / 6) (u := u) hrho' hu'.le hcompatSmall
      (fieldCharge := q) hfield'
  refine ⟨M, ?_⟩
  dsimp only
  refine ⟨hquarter, hwidth, ?_⟩
  calc
    _ ≤ ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / rho ^ 2) +
        (g + (g + ENNReal.ofReal (logarithmicTailTolerance n D))) + q := henergy
    _ ≤ q + (q + (q + q)) + q := by
      have hcov' : ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / rho ^ 2) ≤ q := hcov.le
      gcongr
    _ = 5 * q := by ring

#print axioms eventually_shellRenewal_compactifiedCoefficientEnergyTail

#print axioms eventually_shellRenewal_cubicExactEnergySchedule

end

end MMNNTrain
