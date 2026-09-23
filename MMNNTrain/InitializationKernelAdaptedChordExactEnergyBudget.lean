import MMNNTrain.InitializationKernelAdaptedChordExactEnergySchedule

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
  have hsched := eventually_quarterPower_exactEnergy_compatibility
    (R := R) (D₁ := D + 5) (D₂ := D + 3) (D := D + 2) target
    (by linarith) (by linarith)
  have hscale := eventually_const_mul_logarithmicTailTolerance_succ_lt
    5 D (by norm_num)
  have hq21 := eventually_const_mul_logarithmicTailTolerance_succ_lt
    1 (D + 1) (by norm_num)
  have hq32 := eventually_const_mul_logarithmicTailTolerance_succ_lt
    1 (D + 2) (by norm_num)
  have hlogAtTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog := hlogAtTop.eventually (eventually_gt_atTop 1)
  filter_upwards [hsched, hscale, hq21, hq32, hlog, eventually_gt_atTop 1]
    with n hsched hscale hq21 hq32 hlog hn
  let r := logarithmicHiddenRank R n
  let B := fullEntryGaussianTrainableThreshold n r
    (logarithmicTailTolerance n (D + 5))
  let L := B + target.coefficientSum + frozenResidualNormLogarithmicRadius n (D + 3)
  let u := logarithmicTailTolerance n (D + 2) / (8 * (1 + L))
  let q0 := logarithmicTailTolerance n D
  let q1 := logarithmicTailTolerance n (D + 1)
  let q2 := logarithmicTailTolerance n (D + 2)
  let q3 := logarithmicTailTolerance n (D + 3)
  have hn0 : n ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt hn)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hq1 : 0 ≤ q1 := (logarithmicTailTolerance_pos hn (D + 1)).le
  have hq2 : q2 ≤ q1 := by
    simpa only [q1, q2, one_mul, show D + 1 + 1 = D + 2 by ring] using hq21.le
  have hq3 : q3 ≤ q1 := by
    have hq32' : q3 ≤ q2 := by
      simpa only [q2, q3, one_mul, show D + 2 + 1 = D + 3 by ring] using hq32.le
    exact hq32'.trans hq2
  have hfive : (5 : ENNReal) * ENNReal.ofReal q1 < ENNReal.ofReal q0 := by
    rw [show (5 : ENNReal) = ENNReal.ofReal 5 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 5)]
    exact (ENNReal.ofReal_lt_ofReal_iff (logarithmicTailTolerance_pos hn D)).mpr
      (by simpa only [q0, q1] using hscale)
  have hsched' :
      0 < (n : ℝ) ^ (-(1 : ℝ) / 4) ∧ 0 < u ∧
        3 * (u ^ 2 / 6 + (n : ℝ) ^ (-(1 : ℝ) / 4) * L ^ 2) ≤ u ^ 2 ∧
        ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) /
          ((n : ℝ) ^ (-(1 : ℝ) / 4)) ^ 2) < ENNReal.ofReal q2 := by
    simpa only [r, B, L, u, q2] using hsched
  dsimp only
  intro M N delta hgood hfield
  have hmain := measure_compactifiedChordConditionalCoefficientEnergy_continuumSmallBall_le_charges
    (n := n) (r := r) (M := M) (N := N) hn0 target
    delta B (D + 3) hB (by linarith) hlog
    (radius := (n : ℝ) ^ (-(1 : ℝ) / 4)) (t := u ^ 2 / 6) (u := u)
    hsched'.1 hsched'.2.1.le hsched'.2.2.1
    (fieldCharge := ENNReal.ofReal q1) hfield
  have hgood' : scheduledAdaptedChordGoodEnvironmentFailure n r M N delta B ≤
      ENNReal.ofReal q1 :=
    hgood.trans (ENNReal.ofReal_le_ofReal hq3)
  have hcharge :
      ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) /
          ((n : ℝ) ^ (-(1 : ℝ) / 4)) ^ 2) ≤ ENNReal.ofReal q1 :=
    hsched'.2.2.2.le.trans (ENNReal.ofReal_le_ofReal hq2)
  have hres : ENNReal.ofReal q3 ≤ ENNReal.ofReal q1 :=
    ENNReal.ofReal_le_ofReal hq3
  have hsum :
      ENNReal.ofReal q1 +
        (ENNReal.ofReal q1 + (ENNReal.ofReal q1 + ENNReal.ofReal q1)) +
          ENNReal.ofReal q1 = (5 : ENNReal) * ENNReal.ofReal q1 := by ring
  calc
    _ ≤ ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) /
          ((n : ℝ) ^ (-(1 : ℝ) / 4)) ^ 2) +
        (scheduledAdaptedChordGoodEnvironmentFailure n r M N delta B +
          (scheduledAdaptedChordGoodEnvironmentFailure n r M N delta B +
            ENNReal.ofReal q3)) + ENNReal.ofReal q1 := by
      simpa only [r, B, L, u, q1, q3] using hmain
    _ ≤ ENNReal.ofReal q1 +
        (ENNReal.ofReal q1 + (ENNReal.ofReal q1 + ENNReal.ofReal q1)) +
          ENNReal.ofReal q1 := by gcongr
    _ = (5 : ENNReal) * ENNReal.ofReal q1 := hsum
    _ < ENNReal.ofReal q0 := hfive

end

end MMNNTrain
