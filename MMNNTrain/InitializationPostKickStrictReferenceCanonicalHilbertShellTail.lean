import MMNNTrain.InitializationPostKickStrictReferenceHilbertShellRedundancy
import MMNNTrain.InitializationZeroCutoffDiskSourceCubicScheduledTail
import MMNNTrain.InitializationRenewalScalePositiveStrictCutoffTail

/-!
# Canonical probability of the Hilbert strict-reference shell

The output-source tail is subsumed by the full Hilbert source tail. Full entry,
the renewal-cutoff complement, and the cubic source cap therefore give a
three-charge high-probability shell at the shared logarithmic schedule.
-/

namespace MMNNTrain

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The concrete strict-reference Hilbert shell has the requested
inverse-logarithmic probability at logarithmic rank. This does not assert a
small covariance comparison or ridge reconstruction budget. -/
theorem eventually_measureReal_postKickStrictReferenceHilbertGoodEvent_canonical_lower
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let delta := q / 4
      let M := generalDeltaStrictTailDegree n r delta 1 (1 / (n : ℝ) ^ 20)
      let tau := renewalScalePositiveStrictCutoff n r M
      let B := fullEntryGaussianTrainableThreshold n r q
      let W := initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold
        n r delta
      1 - logarithmicTailTolerance n D ≤
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real
          (initializationPostKickStrictReferenceHilbertGoodEvent n r M
            B B W B tau ((n : ℝ) ^ 3) ((n : ℝ) ^ (-(1 : ℝ) / 10))) := by
  have hentry := eventually_measureReal_fullEntryEvent_diskOuter_compl_le_logTail hR hD
  have hsource := eventually_measureReal_sourceInitialAmplitudeL2HilbertTail_disk_cubic_le
    hR hD
  have hmarkov := eventually_renewalScaleCutoffMarkovCharge_le_half_logTail (D + 5)
  have hqOne := eventually_logarithmicTailTolerance_lt
    (by linarith : 0 < D + 5) zero_lt_one
  have hrank := (tendsto_logarithmicHiddenRank_atTop
    (by linarith : 0 < R)).eventually (eventually_gt_atTop 0)
  have hpoly := eventually_strictLocalizedPolynomialRemnants_le_logarithmicTailTolerance
    (D + 5)
  have hscale := eventually_const_mul_logarithmicTailTolerance_succ_lt
    4 (D + 4) (by norm_num)
  have hlog : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 1)
  filter_upwards [hentry, hsource, hmarkov, hqOne, hrank, hpoly, hscale, hlog,
    eventually_gt_atTop 1] with n hentry hsource hmarkov hqOne hrank hpoly hscale hlog hn
  dsimp only at hentry hsource hmarkov hqOne hpoly hscale ⊢
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 5)
  let delta := q / 4
  let M := generalDeltaStrictTailDegree n r delta 1 (1 / (n : ℝ) ^ 20)
  let tau := renewalScalePositiveStrictCutoff n r M
  let B := fullEntryGaussianTrainableThreshold n r q
  let W := initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold
    n r delta
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let C := initializationActualStrictComplementSourceTailEvent n r M tau
    ((n : ℝ) ^ (-(1 : ℝ) / 10))
  let S := initializationSourceInitialAmplitudeL2HilbertTailEvent n r ((n : ℝ) ^ 3)
  let E := fullEntryEvent n r B B W B
  have hq : 0 < q := logarithmicTailTolerance_pos hn (D + 5)
  have hdelta : 0 < delta := by dsimp [delta]; positivity
  have hdeltaOne : delta ≤ 1 := by dsimp [delta, q]; linarith
  have hp : 0 ≤ (4 / 3 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 20) := by positivity
  have hcompENN : μ C ≤ ENNReal.ofReal (2 * delta) +
      ENNReal.ofReal ((4 / 3 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 20)) := by
    simpa only [μ, C, M, tau] using
      (measure_initializationActualStrictComplementSourceTailEvent_renewalScaleCutoff
        n r (by omega : n ≠ 0) (by dsimp only [r]; omega)
        hdelta hdeltaOne (by exact_mod_cast (show 1 ≤ n by omega)))
  have hcomp : μ.real C ≤ q := by
    have hbound : μ.real C ≤ 2 * delta +
        (4 / 3 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 20) := by
      change (μ C).toReal ≤ _
      calc
        (μ C).toReal ≤ (ENNReal.ofReal (2 * delta) +
            ENNReal.ofReal ((4 / 3 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 20))).toReal :=
          (ENNReal.toReal_le_toReal (measure_ne_top _ _)
            ((ENNReal.add_ne_top).2 ⟨ENNReal.ofReal_ne_top,
              ENNReal.ofReal_ne_top⟩)).2 hcompENN
        _ = 2 * delta + (4 / 3 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 20) := by
          rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
            ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * delta),
            ENNReal.toReal_ofReal hp]
    dsimp only [delta, q] at hbound ⊢
    linarith
  have hentryGood : 1 - q ≤ μ.real E := by
    have hsum : μ.real E + μ.real Eᶜ = 1 :=
      probReal_add_probReal_compl (measurableSet_fullEntryEvent n r B B W B)
    dsimp only [μ, E, B, W, q, delta, r] at hentry ⊢
    linarith
  have hfirst : 1 - (q + q) ≤ μ.real (E ∩ Cᶜ) := by
    have h := measureReal_inter_compl_lower_of_measure_le μ E C hentryGood hcomp
    linarith
  have hsecond : 1 - (q + q + (q + 1 / (n : ℝ) ^ 2)) ≤
      μ.real ((E ∩ Cᶜ) ∩ Sᶜ) := by
    have h := measureReal_inter_compl_lower_of_measure_le μ (E ∩ Cᶜ) S
      hfirst (by simpa only [μ, S, q, r] using hsource)
    linarith
  have hpoly' : 1 / (n : ℝ) ^ 2 ≤ q := by
    dsimp only [q] at hpoly ⊢
    linarith [show (0 : ℝ) ≤ (2 / 3) / (n : ℝ) ^ 20 by positivity]
  have hscale' : 4 * q ≤ logarithmicTailTolerance n D := by
    have hstep : 4 * q ≤ logarithmicTailTolerance n (D + 4) := by
      simpa only [q, show D + 4 + 1 = D + 5 by ring] using hscale.le
    exact hstep.trans
      (logarithmicTailTolerance_antitone_of_log_ge_one hlog (by linarith))
  calc
    1 - logarithmicTailTolerance n D ≤
        1 - (q + q + (q + 1 / (n : ℝ) ^ 2)) := by linarith
    _ ≤ μ.real ((E ∩ Cᶜ) ∩ Sᶜ) := hsecond
    _ = μ.real (initializationPostKickStrictReferenceHilbertGoodEvent n r M
        B B W B tau ((n : ℝ) ^ 3) ((n : ℝ) ^ (-(1 : ℝ) / 10))) := by
      rw [initializationPostKickStrictReferenceHilbertGoodEvent_eq_threeWay]

#print axioms eventually_measureReal_postKickStrictReferenceHilbertGoodEvent_canonical_lower

end

end MMNNTrain
