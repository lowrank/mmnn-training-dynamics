import MMNNTrain.Initialization.Fields.AdaptedGrids.InitializationKernelAdaptedChordScheduledGridSmallBall
import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedChordConditionalAmplitudeResidualUpperTail
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryGaussianBudgetLogarithmicRank

/-!
# The measurable good environment for the scheduled adapted small ball

The grid determinant event, almost-sure frequency support, and strict
output-bias cap are combined into the exact environment set on which the
weighted uniform small-ball estimate applies.
-/

namespace MMNNTrain

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- A measurable non-amplitude environment event carrying the three
hypotheses needed by the calibrated fixed-grid uniform small ball. -/
def scheduledAdaptedChordGoodEnvironmentEvent
    (n r M N : ℕ) (delta B : ℝ) : Set (NonAmplitudeEnvironment n r) :=
  frozenHiddenTaylorConditionalCosineKernelAdaptedChordGridDetEvent n r M N delta ∩
    nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r ∩
      nonAmplitudeEnvironmentOutputBiasStrictBoundEvent n r B

theorem measurableSet_scheduledAdaptedChordGoodEnvironmentEvent
    (n r M N : ℕ) (delta B : ℝ) :
    MeasurableSet (scheduledAdaptedChordGoodEnvironmentEvent n r M N delta B) := by
  unfold scheduledAdaptedChordGoodEnvironmentEvent
  exact ((measurableSet_frozenHiddenTaylorConditionalCosineKernelAdaptedChordGridDetEvent
    n r M N delta).inter (measurableSet_nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r)).inter
      (measurableSet_nonAmplitudeEnvironmentOutputBiasStrictBoundEvent n r B)

/-- Frequency support costs no probability; the good environment fails only
through the grid determinant or output-bias tails. -/
theorem measure_map_scheduledAdaptedChordGoodEnvironmentEvent_compl_le
    (n r M N : ℕ) (delta B : ℝ) :
    ((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
      (nonAmplitudeEnvironmentTuple n r))
      (scheduledAdaptedChordGoodEnvironmentEvent n r M N delta B)ᶜ ≤
      ((initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r))
        (frozenHiddenTaylorConditionalCosineKernelAdaptedChordGridDetEvent
          n r M N delta)ᶜ +
      ((initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r))
        (nonAmplitudeEnvironmentOutputBiasStrictBoundEvent n r B)ᶜ := by
  let μ : Measure (NonAmplitudeEnvironment n r) :=
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map (nonAmplitudeEnvironmentTuple n r)
  let G := frozenHiddenTaylorConditionalCosineKernelAdaptedChordGridDetEvent n r M N delta
  let F := nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r
  let Bgood := nonAmplitudeEnvironmentOutputBiasStrictBoundEvent n r B
  have hsubset : (scheduledAdaptedChordGoodEnvironmentEvent n r M N delta B)ᶜ ⊆
      Gᶜ ∪ (Fᶜ ∪ Bgoodᶜ) := by
    intro e he
    by_cases hg : e ∈ G
    · by_cases hf : e ∈ F
      · exact Or.inr (Or.inr (by
          intro hb
          exact he ⟨⟨hg, hf⟩, hb⟩))
      · exact Or.inr (Or.inl hf)
    · exact Or.inl hg
  calc
    μ (scheduledAdaptedChordGoodEnvironmentEvent n r M N delta B)ᶜ ≤
        μ (Gᶜ ∪ (Fᶜ ∪ Bgoodᶜ)) := measure_mono hsubset
    _ ≤ μ Gᶜ + μ (Fᶜ ∪ Bgoodᶜ) := measure_union_le _ _
    _ ≤ μ Gᶜ + (μ Fᶜ + μ Bgoodᶜ) :=
      add_le_add le_rfl (measure_union_le _ _)
    _ = μ Gᶜ + μ Bgoodᶜ := by
      rw [measure_map_nonAmplitudeEnvironmentInnerFrequencyUnitEvent_compl_eq_zero]
      simp

/-- The exact environment set needed by the fixed-grid small-ball theorem has
an arbitrarily prescribed inverse-logarithmic failure budget. -/
theorem exists_eventually_scheduledAdaptedChordGoodEnvironment_tail_logarithmicRank_quarterRank
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∃ d : ℝ, ∃ N : ℕ, ∃ delta rho : ℝ,
      0 < d ∧ 0 < N ∧ 1600 / (N : ℝ) ≤ (d / (2 * 3 ^ 5)) / 2 ∧
      0 < delta ∧ delta < 1 ∧ 0 < rho ∧
      ∀ᶠ n : ℕ in atTop,
        ∃ M : ℕ,
          let r := logarithmicHiddenRank R n
          M = r / 4 ∧
          2 * (M + 3) < r ∧
          let B := fullEntryGaussianTrainableThreshold n r
            (logarithmicTailTolerance n (D + 2))
          ((initializationProbabilitySpace n r :
              Measure (InitializationCoordinate n r → ℝ)).map
            (nonAmplitudeEnvironmentTuple n r))
            (scheduledAdaptedChordGoodEnvironmentEvent
              n r M N (d / (2 * 3 ^ 5)) B)ᶜ <
            ENNReal.ofReal (logarithmicTailTolerance n D) := by
  obtain ⟨d, N, delta, rho, hd, hN, hmesh, hdelta, hdeltaOne, hrho, hgrid⟩ :=
    exists_eventually_scaledFactorialAdaptedChordGridDetEvent_tail_logarithmicRank_quarterRank
      hR (show 0 ≤ D + 1 by linarith)
  have hRpos : 0 < R := lt_of_lt_of_le (by norm_num) hR
  have hfull := eventually_fullEntryGaussianFailureBudget_sharedQuantile_logarithmicRank_le
    hRpos (show 0 < D + 2 by linarith)
  have hq21 := eventually_const_mul_logarithmicTailTolerance_succ_lt
    1 (D + 1) (by norm_num)
  have hscale := eventually_const_mul_logarithmicTailTolerance_succ_lt
    2 D (by norm_num)
  refine ⟨d, N, delta, rho, hd, hN, hmesh, hdelta, hdeltaOne, hrho, ?_⟩
  filter_upwards [hgrid, hfull, hq21, hscale, eventually_gt_atTop 1]
    with n hgrid hfull hq21 hscale hn
  obtain ⟨M, hM, hwidth, hgridTail⟩ := hgrid
  let r := logarithmicHiddenRank R n
  let q1 := logarithmicTailTolerance n (D + 1)
  let q2 := logarithmicTailTolerance n (D + 2)
  let B := fullEntryGaussianTrainableThreshold n r q2
  let W := fullEntryGaussianOuterThreshold n r q2
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hbias := measure_map_nonAmplitudeEnvironmentOutputBiasStrictBoundEvent_compl_le
    n r hB
  have hsingle : 2 * Real.exp (-B ^ 2 / (2 * (trainableVariance n : ℝ))) ≤
      fullEntryGaussianFailureBudget n r B B W B := by
    unfold fullEntryGaussianFailureBudget
    have hA : 0 ≤ ∑ _k : Fin n,
        2 * Real.exp (-B ^ 2 / (2 * (trainableVariance n : ℝ))) := by positivity
    have hW : 0 ≤ ∑ _k : Fin n, ∑ _i : Fin r,
        2 * Real.exp (-W ^ 2 / (2 * (outerWeightVariance r : ℝ))) := by positivity
    have hH : 0 ≤ 2 * Real.exp (-B ^ 2 / (2 * (trainableVariance n : ℝ))) +
        (∑ _i : Fin r, 2 * Real.exp (-B ^ 2 / (2 * (trainableVariance n : ℝ)))) +
          ∑ _i : Fin r, ∑ _j : Fin n,
            2 * Real.exp (-B ^ 2 / (2 * (trainableVariance n : ℝ))) := by positivity
    linarith
  have hfull' : fullEntryGaussianFailureBudget n r B B W B ≤ q2 := hfull
  have hbias' :
      ((initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r))
        (nonAmplitudeEnvironmentOutputBiasStrictBoundEvent n r B)ᶜ ≤
        ENNReal.ofReal q2 :=
    hbias.trans (ENNReal.ofReal_le_ofReal (hsingle.trans hfull'))
  have hgood := measure_map_scheduledAdaptedChordGoodEnvironmentEvent_compl_le
    n r M N (d / (2 * 3 ^ 5)) B
  have hq1 : 0 ≤ q1 := (logarithmicTailTolerance_pos hn (D + 1)).le
  have hq2 : q2 ≤ q1 := by
    dsimp only [q2, q1]
    simpa only [one_mul, show D + 1 + 1 = D + 2 by ring] using hq21.le
  have hq2pos : 0 ≤ q2 := (logarithmicTailTolerance_pos hn (D + 2)).le
  have hcharge : ENNReal.ofReal q1 + ENNReal.ofReal q2 ≤
      ENNReal.ofReal (2 * q1) := by
    rw [← ENNReal.ofReal_add hq1 hq2pos]
    apply ENNReal.ofReal_le_ofReal
    linarith
  refine ⟨M, ?_, ?_⟩
  · simpa only [r] using hM
  constructor
  · simpa only [r] using hwidth
  ·
    have hbound :
        ((initializationProbabilitySpace n r :
            Measure (InitializationCoordinate n r → ℝ)).map
          (nonAmplitudeEnvironmentTuple n r))
          (scheduledAdaptedChordGoodEnvironmentEvent
            n r M N (d / (2 * 3 ^ 5)) B)ᶜ ≤ ENNReal.ofReal (2 * q1) := by
      calc
        _ ≤ _ := hgood
        _ ≤ ENNReal.ofReal q1 + ENNReal.ofReal q2 :=
          add_le_add hgridTail.le hbias'
        _ ≤ ENNReal.ofReal (2 * q1) := hcharge
    exact hbound.trans_lt ((ENNReal.ofReal_lt_ofReal_iff
      (logarithmicTailTolerance_pos hn D)).mpr (by simpa only [q1] using hscale))

/-- The scheduled good-environment tail with its original width-only interface. -/
theorem exists_eventually_scheduledAdaptedChordGoodEnvironment_tail_logarithmicRank_with_width
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∃ d : ℝ, ∃ N : ℕ, ∃ delta rho : ℝ,
      0 < d ∧ 0 < N ∧ 1600 / (N : ℝ) ≤ (d / (2 * 3 ^ 5)) / 2 ∧
      0 < delta ∧ delta < 1 ∧ 0 < rho ∧
      ∀ᶠ n : ℕ in atTop,
        ∃ M : ℕ,
          let r := logarithmicHiddenRank R n
          2 * (M + 3) < r ∧
          let B := fullEntryGaussianTrainableThreshold n r
            (logarithmicTailTolerance n (D + 2))
          ((initializationProbabilitySpace n r :
              Measure (InitializationCoordinate n r → ℝ)).map
            (nonAmplitudeEnvironmentTuple n r))
            (scheduledAdaptedChordGoodEnvironmentEvent
              n r M N (d / (2 * 3 ^ 5)) B)ᶜ <
            ENNReal.ofReal (logarithmicTailTolerance n D) := by
  obtain ⟨d, N, delta, rho, hd, hN, hmesh, hdelta, hdeltaOne, hrho, htail⟩ :=
    exists_eventually_scheduledAdaptedChordGoodEnvironment_tail_logarithmicRank_quarterRank
      hR hD
  refine ⟨d, N, delta, rho, hd, hN, hmesh, hdelta, hdeltaOne, hrho, ?_⟩
  filter_upwards [htail] with n hn
  obtain ⟨M, _hM, hwidth, hprobability⟩ := hn
  exact ⟨M, hwidth, hprobability⟩

/-- The exact environment set needed by the fixed-grid small-ball theorem has
an arbitrarily prescribed inverse-logarithmic failure budget. -/
theorem exists_eventually_scheduledAdaptedChordGoodEnvironment_tail_logarithmicRank
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∃ d : ℝ, ∃ N : ℕ, ∃ delta rho : ℝ,
      0 < d ∧ 0 < N ∧ 1600 / (N : ℝ) ≤ (d / (2 * 3 ^ 5)) / 2 ∧
      0 < delta ∧ delta < 1 ∧ 0 < rho ∧
      ∀ᶠ n : ℕ in atTop,
        ∃ M : ℕ,
          let r := logarithmicHiddenRank R n
          let B := fullEntryGaussianTrainableThreshold n r
            (logarithmicTailTolerance n (D + 2))
          ((initializationProbabilitySpace n r :
              Measure (InitializationCoordinate n r → ℝ)).map
            (nonAmplitudeEnvironmentTuple n r))
            (scheduledAdaptedChordGoodEnvironmentEvent
              n r M N (d / (2 * 3 ^ 5)) B)ᶜ <
            ENNReal.ofReal (logarithmicTailTolerance n D) := by
  obtain ⟨d, N, delta, rho, hd, hN, hmesh, hdelta, hdeltaOne, hrho,
      htail⟩ :=
    exists_eventually_scheduledAdaptedChordGoodEnvironment_tail_logarithmicRank_with_width
      hR hD
  refine ⟨d, N, delta, rho, hd, hN, hmesh, hdelta, hdeltaOne, hrho, ?_⟩
  filter_upwards [htail] with n htail
  obtain ⟨M, _hwidth, hprobability⟩ := htail
  exact ⟨M, hprobability⟩

#print axioms exists_eventually_scheduledAdaptedChordGoodEnvironment_tail_logarithmicRank_quarterRank

end

end MMNNTrain
