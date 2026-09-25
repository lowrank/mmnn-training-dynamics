import MMNNTrain.InitializationOuterRowAllUnitFourthLogRankTolerance

/-!
# Manuscript-scale all-direction fourth moment

The explicit calibrated sphere-net estimate controls the literal manuscript
threshold `2n/r²` at logarithmic hidden rank.
-/

namespace MMNNTrain

open Filter Topology MeasureTheory

noncomputable section

/-- Failure of the manuscript's all-unit outer-row fourth-moment bound. -/
def initializationOuterRowAllUnitFourthManuscriptBadEvent (n r : ℕ) :
    Set (InitializationCoordinate n r → ℝ) :=
  {z | ∃ u : EuclideanSpace ℝ (Fin r), ‖u‖ = 1 ∧
    2 * (n : ℝ) / (r : ℝ) ^ 2 <
      ∑ k : Fin n,
        (∑ i : Fin r, u i * z (.outerWeight k i : InitializationCoordinate n r)) ^ 4}

/-- The net interpolation threshold fits below the manuscript's `2n/r²`
when the net tolerance is at most one Gaussian variance-squared baseline. -/
theorem outerRowFourth_interpolatedLevel_le_manuscript
    (n r : ℕ) (hr : r ≠ 0) (ε : ℝ) (hεnonneg : 0 ≤ ε)
    (hε : ε ≤ (n : ℝ) * (outerWeightVariance r : ℝ) ^ 2) :
    ((8 / 7 : ℝ) * Real.sqrt (Real.sqrt
      ((n : ℝ) * (3 * (outerWeightVariance r : ℝ) ^ 2) + ε))) ^ 4 ≤
      2 * (n : ℝ) / (r : ℝ) ^ 2 := by
  let B : ℝ := (n : ℝ) * (outerWeightVariance r : ℝ) ^ 2
  let M : ℝ := (n : ℝ) * (3 * (outerWeightVariance r : ℝ) ^ 2) + ε
  let root : ℝ := Real.sqrt (Real.sqrt M)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hMcap : M ≤ 4 * B := by dsimp [M, B]; linarith
  have hroot4 : root ^ 4 = M := by
    calc
      root ^ 4 = (Real.sqrt (Real.sqrt M) ^ 2) ^ 2 := by
        dsimp [root]; ring
      _ = (Real.sqrt M) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg M)]
      _ = M := Real.sq_sqrt hM
  have hfour : ((8 / 7 : ℝ) * root) ^ 4 ≤ 18 * B := by
    rw [mul_pow, hroot4]
    calc
      (8 / 7 : ℝ) ^ 4 * M ≤ (8 / 7 : ℝ) ^ 4 * (4 * B) :=
        mul_le_mul_of_nonneg_left hMcap (by positivity)
      _ ≤ 18 * B := by nlinarith [hB]
  have hvariance : 18 * B = 2 * (n : ℝ) / (r : ℝ) ^ 2 := by
    dsimp [B]
    rw [outerWeightVariance_coe]
    field_simp
    <;> ring
  simpa only [root, M] using hfour.trans_eq hvariance

/-- The manuscript bad event is contained in the calibrated net bad event
whenever its scalar tolerance is below the Gaussian baseline. -/
theorem initializationOuterRowAllUnitFourthManuscriptBadEvent_subset_calibrated
    (n r : ℕ) (hr : r ≠ 0) (ε : ℝ) (hεnonneg : 0 ≤ ε)
    (hε : ε ≤ (n : ℝ) * (outerWeightVariance r : ℝ) ^ 2) :
    initializationOuterRowAllUnitFourthManuscriptBadEvent n r ⊆
      initializationOuterRowAllUnitFourthBadEvent n r ε := by
  intro z hz
  rcases hz with ⟨u, hu, hbad⟩
  refine ⟨u, hu, ?_⟩
  change ((8 / 7 : ℝ) * Real.sqrt (Real.sqrt
    ((n : ℝ) * (3 * (outerWeightVariance r : ℝ) ^ 2) + ε))) ^ 4 <
      ∑ k : Fin n,
        (∑ i : Fin r, u i * z (.outerWeight k i : InitializationCoordinate n r)) ^ 4
  exact lt_of_le_of_lt
    (outerRowFourth_interpolatedLevel_le_manuscript n r hr ε hεnonneg hε) hbad

/-- At logarithmic hidden rank, the manuscript's literal all-direction
fourth-moment event fails with at most inverse-logarithmic probability. -/
theorem eventually_initializationOuterRowAllUnitFourthManuscriptBadEvent_measureReal_le_inverseLog
    (R D : ℝ) (hR : 0 < R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
          (initializationOuterRowAllUnitFourthManuscriptBadEvent n r) ≤
        (Real.log (n : ℝ)) ^ (-D) := by
  have htolerance := eventually_outerRowFourthNetTolerance_le_gaussianBaseline R D hR hD
  have hrank : ∀ᶠ n : ℕ in atTop, 16 ≤ logarithmicHiddenRank R n :=
    (tendsto_logarithmicHiddenRank_atTop hR).eventually (eventually_ge_atTop 16)
  have hlog : ∀ᶠ n : ℕ in atTop, 1 < Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_gt_atTop 1)
  filter_upwards [htolerance, hrank, hlog, eventually_ge_atTop 1] with
    n htolerance hrank hlog hn
  let r := logarithmicHiddenRank R n
  let δ := (Real.log (n : ℝ)) ^ (-D)
  let ε := outerRowFourthNetTolerance n r δ
  have hεnonneg : 0 ≤ ε := by
    dsimp [ε, outerRowFourthNetTolerance]
    positivity
  have hsubset :=
    initializationOuterRowAllUnitFourthManuscriptBadEvent_subset_calibrated
      n r (by omega) ε hεnonneg htolerance
  let μ : Measure (InitializationCoordinate n r → ℝ) :=
    initializationProbabilitySpace n r
  calc
    μ.real (initializationOuterRowAllUnitFourthManuscriptBadEvent n r) ≤
        μ.real (initializationOuterRowAllUnitFourthBadEvent n r ε) :=
      measureReal_mono hsubset (measure_ne_top _ _)
    _ ≤ δ := initializationOuterRowAllUnitFourthBadEvent_measureReal_le_inverseLog
      n r (by omega) hrank D hD hlog

#print axioms eventually_initializationOuterRowAllUnitFourthManuscriptBadEvent_measureReal_le_inverseLog

end

end MMNNTrain
