import MMNNTrain.Initialization.Fields.AdaptedGrids.InitializationKernelAdaptedChordExactEnergySchedule

/-!
# One inverse-logarithmic budget for exact compactified coefficient energy

The quarter-power covariance schedule and the assembled event cover yield
the requested tail once the same logarithmic-rank index carries both the
scheduled environment bound and the reference-field small-ball bound.
-/

namespace MMNNTrain

open Filter MeasureTheory
open scoped ENNReal Real

noncomputable section

/-- If the same index `M` has the scheduled good-environment and weighted-field
small-ball bounds, the exact coefficient-energy sublevel has a pure
inverse-logarithmic tail at the compatible threshold. -/
theorem eventually_exactEnergy_continuumTail_of_common_goodAndField_with_scales
    {R D D₁ D₂ E C : ℝ} (target : RealTrigPolynomial)
    (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) (hCharge : D < C) (hEnv : C ≤ D₂) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let B := fullEntryGaussianTrainableThreshold n r
        (logarithmicTailTolerance n D₁)
      let L := B + target.coefficientSum + frozenResidualNormLogarithmicRadius n D₂
      let u := logarithmicTailTolerance n E / (8 * (1 + L))
      ∀ M N : ℕ, ∀ delta : ℝ,
        scheduledAdaptedChordGoodEnvironmentFailure n r M N delta B ≤
          ENNReal.ofReal (logarithmicTailTolerance n D₂) →
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          {z | ∃ p : CompactifiedChordEndpoint,
            ‖frozenReferenceCosineCompactifiedField n r M
              (nonAmplitudeEnvironmentTuple n r z) target
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z) p‖ ≤ u} ≤
            ENNReal.ofReal (logarithmicTailTolerance n C) →
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          {z | ∃ p : CompactifiedChordEndpoint,
            compactifiedChordConditionalCoefficientEnergy n r M target p.1.1 p.1.2
              (nonAmplitudeEnvironmentTuple n r z)
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤
                u ^ 2 / 6} <
          ENNReal.ofReal (logarithmicTailTolerance n D) := by
  have hsched := eventually_quarterPower_exactEnergy_compatibility_separateThresholdCharge
    (R := R) (D₁ := D₁) (D₂ := D₂) (Dthreshold := E) (Dcharge := C)
    target hD₁ hD₂
  have hscale := eventually_logarithmicTailTolerance_lt
    (by linarith : 0 < C - D) (by norm_num : (0 : ℝ) < 1 / 5)
  have hlogAtTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog := hlogAtTop.eventually (eventually_gt_atTop 1)
  filter_upwards [hsched, hscale, hlog, eventually_gt_atTop 1]
    with n hsched hscale hlog hn
  let r := logarithmicHiddenRank R n
  let B := fullEntryGaussianTrainableThreshold n r
    (logarithmicTailTolerance n D₁)
  let L := B + target.coefficientSum + frozenResidualNormLogarithmicRadius n D₂
  let u := logarithmicTailTolerance n E / (8 * (1 + L))
  let q0 := logarithmicTailTolerance n D
  let qcharge := logarithmicTailTolerance n C
  let qgap := logarithmicTailTolerance n (C - D)
  let qenv := logarithmicTailTolerance n D₂
  have hn0 : n ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt hn)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hqcharge : 0 ≤ qcharge :=
    (logarithmicTailTolerance_pos hn C).le
  have hq0 : 0 < q0 := logarithmicTailTolerance_pos hn D
  have hqenv : qenv ≤ qcharge := by
    have hlogOne : 1 ≤ Real.log (n : ℝ) := by linarith
    unfold qenv qcharge logarithmicTailTolerance
    exact Real.rpow_le_rpow_of_exponent_le hlogOne (by linarith)
  have hqfactor : qcharge = q0 * qgap := by
    dsimp only [qcharge, q0, qgap]
    unfold logarithmicTailTolerance
    rw [← Real.rpow_add (by linarith : 0 < Real.log (n : ℝ))]
    congr 1
    ring
  have hqgap : qgap < 1 / 5 := by simpa only [qgap] using hscale
  have hfiveReal : 5 * qcharge < q0 := by
    rw [hqfactor]
    have hsmall := mul_lt_mul_of_pos_left hqgap hq0
    have hscaled := mul_lt_mul_of_pos_left hsmall (by norm_num : (0 : ℝ) < 5)
    calc
      5 * (q0 * qgap) < 5 * (q0 * (1 / 5)) := hscaled
      _ = q0 := by ring
  have hfive : (5 : ENNReal) * ENNReal.ofReal qcharge < ENNReal.ofReal q0 := by
    rw [show (5 : ENNReal) = ENNReal.ofReal 5 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 5)]
    exact (ENNReal.ofReal_lt_ofReal_iff (logarithmicTailTolerance_pos hn D)).mpr
      (by simpa only [q0, qcharge] using hfiveReal)
  have hsched' :
      0 < (n : ℝ) ^ (-(1 : ℝ) / 4) ∧ 0 < u ∧
        3 * (u ^ 2 / 6 + (n : ℝ) ^ (-(1 : ℝ) / 4) * L ^ 2) ≤ u ^ 2 ∧
        ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) /
          ((n : ℝ) ^ (-(1 : ℝ) / 4)) ^ 2) < ENNReal.ofReal qcharge := by
    simpa only [r, B, L, u, qcharge] using hsched
  dsimp only
  intro M N delta hgood hfield
  have hmain := measure_compactifiedChordConditionalCoefficientEnergy_continuumSmallBall_le_charges
    (n := n) (r := r) (M := M) (N := N) hn0 target delta B D₂ hB hD₂ hlog
    (radius := (n : ℝ) ^ (-(1 : ℝ) / 4)) (t := u ^ 2 / 6) (u := u)
    hsched'.1 hsched'.2.1.le hsched'.2.2.1
    (fieldCharge := ENNReal.ofReal qcharge) hfield
  have hgood' : scheduledAdaptedChordGoodEnvironmentFailure n r M N delta B ≤
      ENNReal.ofReal qcharge :=
    hgood.trans (ENNReal.ofReal_le_ofReal hqenv)
  have hcharge :
      ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) /
          ((n : ℝ) ^ (-(1 : ℝ) / 4)) ^ 2) ≤ ENNReal.ofReal qcharge :=
    hsched'.2.2.2.le
  have hres : ENNReal.ofReal qenv ≤ ENNReal.ofReal qcharge :=
    ENNReal.ofReal_le_ofReal hqenv
  have hsum :
      ENNReal.ofReal qcharge +
        (ENNReal.ofReal qcharge + (ENNReal.ofReal qcharge + ENNReal.ofReal qcharge)) +
          ENNReal.ofReal qcharge = (5 : ENNReal) * ENNReal.ofReal qcharge := by ring
  calc
    _ ≤ ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) /
          ((n : ℝ) ^ (-(1 : ℝ) / 4)) ^ 2) +
        (scheduledAdaptedChordGoodEnvironmentFailure n r M N delta B +
          (scheduledAdaptedChordGoodEnvironmentFailure n r M N delta B +
            ENNReal.ofReal qenv)) + ENNReal.ofReal qcharge := by
      simpa only [r, B, L, u, qcharge, qenv] using hmain
    _ ≤ ENNReal.ofReal qcharge +
        (ENNReal.ofReal qcharge + (ENNReal.ofReal qcharge + ENNReal.ofReal qcharge)) +
          ENNReal.ofReal qcharge := by gcongr
    _ = (5 : ENNReal) * ENNReal.ofReal qcharge := hsum
    _ < ENNReal.ofReal q0 := hfive

/-- The original scheduled-energy interface is the `D+5`, `D+3`, `D+2`
specialization of the shared budget argument. -/
theorem eventually_exactEnergy_continuumTail_of_common_goodAndField
    {R D : ℝ} (target : RealTrigPolynomial) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let B := fullEntryGaussianTrainableThreshold n r
        (logarithmicTailTolerance n (D + 5))
      let L := B + target.coefficientSum + frozenResidualNormLogarithmicRadius n (D + 3)
      let u := logarithmicTailTolerance n (D + 2) / (8 * (1 + L))
      ∀ M N : ℕ, ∀ delta : ℝ,
        scheduledAdaptedChordGoodEnvironmentFailure n r M N delta B ≤
          ENNReal.ofReal (logarithmicTailTolerance n (D + 3)) →
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          {z | ∃ p : CompactifiedChordEndpoint,
            ‖frozenReferenceCosineCompactifiedField n r M
              (nonAmplitudeEnvironmentTuple n r z) target
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z) p‖ ≤ u} ≤
            ENNReal.ofReal (logarithmicTailTolerance n (D + 1)) →
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          {z | ∃ p : CompactifiedChordEndpoint,
            compactifiedChordConditionalCoefficientEnergy n r M target p.1.1 p.1.2
              (nonAmplitudeEnvironmentTuple n r z)
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤
                u ^ 2 / 6} <
          ENNReal.ofReal (logarithmicTailTolerance n D) := by
  exact eventually_exactEnergy_continuumTail_of_common_goodAndField_with_scales
    (R := R) (D := D) (D₁ := D + 5) (D₂ := D + 3) (E := D + 2) (C := D + 1)
    target (by linarith) (by linarith) (by linarith) (by linarith)

/-- The same global covariance/overflow/field argument at a separately
chosen cubic small-ball scale. This retains the manuscript's one-third
exponent instead of fixing the threshold to `D + 2`. -/
theorem eventually_exactEnergy_continuumTail_of_common_goodAndField_at_scale
    {R D E : ℝ} (target : RealTrigPolynomial) (hD : 0 ≤ D) (_hE : 0 ≤ E) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let B := fullEntryGaussianTrainableThreshold n r
        (logarithmicTailTolerance n (D + 6))
      let L := B + target.coefficientSum + frozenResidualNormLogarithmicRadius n (D + 4)
      let u := logarithmicTailTolerance n E / (8 * (1 + L))
      ∀ M N : ℕ, ∀ delta : ℝ,
        scheduledAdaptedChordGoodEnvironmentFailure n r M N delta B ≤
          ENNReal.ofReal (logarithmicTailTolerance n (D + 4)) →
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          {z | ∃ p : CompactifiedChordEndpoint,
            ‖frozenReferenceCosineCompactifiedField n r M
              (nonAmplitudeEnvironmentTuple n r z) target
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z) p‖ ≤ u} ≤
            ENNReal.ofReal (logarithmicTailTolerance n (D + 1)) →
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          {z | ∃ p : CompactifiedChordEndpoint,
            compactifiedChordConditionalCoefficientEnergy n r M target p.1.1 p.1.2
              (nonAmplitudeEnvironmentTuple n r z)
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤
                u ^ 2 / 6} ≤
          ENNReal.ofReal (logarithmicTailTolerance n D) := by
  have hcore := eventually_exactEnergy_continuumTail_of_common_goodAndField_with_scales
    (R := R) (D := D) (D₁ := D + 6) (D₂ := D + 4) (E := E) (C := D + 1)
    target (by linarith) (by linarith) (by linarith) (by linarith)
  filter_upwards [hcore] with n hcore
  dsimp only
  intro M N delta hgood hfield
  exact (hcore M N delta hgood hfield).le

end

end MMNNTrain
