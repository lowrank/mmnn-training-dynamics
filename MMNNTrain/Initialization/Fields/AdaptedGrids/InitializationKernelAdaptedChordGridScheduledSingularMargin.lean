import MMNNTrain.Initialization.Fields.AdaptedGrids.InitializationKernelAdaptedChordGridScaledFactorialScheduledTail
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationNonAmplitudeFrequencySupport

/-!
# Scheduled uniform fifth singular margin

The grid determinant event gives a continuum fifth singular-value margin on
the almost-sure unit-frequency support. Therefore its already calibrated
failure probability also bounds the failure of the uniform margin.
-/

namespace MMNNTrain

open Filter MeasureTheory Set
open scoped ENNReal NNReal Real

noncomputable section

/-- The actual adapted analysis map has a common fifth singular-value floor
on the whole compactified endpoint square. -/
def frozenHiddenTaylorConditionalCosineKernelAdaptedChordSingularMarginEvent
    (n r M : ℕ) (sigma : ℝ) : Set (NonAmplitudeEnvironment n r) :=
  {e | ∀ k : CompactifiedChordEndpoint,
    sigma ≤ LinearMap.singularValues
      (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMap
        (n := n) (r := r) (M := M) e
        (nonAmplitudeEnvironmentCompactifiedChordSection n r k.1.1 k.1.2 e)
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r k.1.1 k.1.2 e)
        trigonometricFiveTests) 4}

/-- Almost-sure unit-frequency support makes the grid determinant failure
bound transfer directly to failure of the continuum singular margin. -/
theorem measure_map_adaptedChordSingularMarginEvent_compl_le_gridDetEvent_compl
    {n r M N : ℕ} (hn : n ≠ 0) (hN : 0 < N)
    {delta sigma : ℝ} (hdelta : 0 < delta)
    (hmesh : 1600 / (N : ℝ) ≤ delta / 2)
    (hsigma : 0 < sigma) (hsigmaSq : sigma ^ 2 ≤ (delta / 2) / 5 ^ 4) :
    ((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
      (nonAmplitudeEnvironmentTuple n r))
      (frozenHiddenTaylorConditionalCosineKernelAdaptedChordSingularMarginEvent
        n r M sigma)ᶜ ≤
      ((initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r))
        (frozenHiddenTaylorConditionalCosineKernelAdaptedChordGridDetEvent
          n r M N delta)ᶜ := by
  let μ : Measure (NonAmplitudeEnvironment n r) :=
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r)
  have hsubset :
      (frozenHiddenTaylorConditionalCosineKernelAdaptedChordSingularMarginEvent
        n r M sigma)ᶜ ⊆
      (frozenHiddenTaylorConditionalCosineKernelAdaptedChordGridDetEvent
        n r M N delta)ᶜ ∪
      (nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r)ᶜ := by
    intro e he
    by_cases hfrequency : e ∈ nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r
    · left
      by_contra hgrid
      have hgridMem : e ∈ frozenHiddenTaylorConditionalCosineKernelAdaptedChordGridDetEvent
          n r M N delta := by simpa using hgrid
      have hmargin :=
        frozenHiddenTaylorConditionalCosineKernelAdaptedChordGridDetEvent_singularMargin
          hn hN e hfrequency hdelta hmesh hgridMem hsigma hsigmaSq
      exact he hmargin
    · exact Or.inr hfrequency
  calc
    μ (frozenHiddenTaylorConditionalCosineKernelAdaptedChordSingularMarginEvent
        n r M sigma)ᶜ ≤
        μ ((frozenHiddenTaylorConditionalCosineKernelAdaptedChordGridDetEvent
          n r M N delta)ᶜ ∪
          (nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r)ᶜ) :=
      measure_mono hsubset
    _ ≤ μ (frozenHiddenTaylorConditionalCosineKernelAdaptedChordGridDetEvent
          n r M N delta)ᶜ +
        μ (nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r)ᶜ :=
      measure_union_le _ _
    _ = μ (frozenHiddenTaylorConditionalCosineKernelAdaptedChordGridDetEvent
          n r M N delta)ᶜ := by
      rw [measure_map_nonAmplitudeEnvironmentInnerFrequencyUnitEvent_compl_eq_zero]
      simp

/-- A width-independent positive fifth singular margin holds on the whole
compactified chart with arbitrarily fast inverse-logarithmic failure rate. -/
theorem exists_eventually_adaptedChordSingularMargin_tail_logarithmicRank
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∃ sigma : ℝ, 0 < sigma ∧
      ∀ᶠ n : ℕ in atTop,
        ∃ M : ℕ,
          let r := logarithmicHiddenRank R n
          ((initializationProbabilitySpace n r :
              Measure (InitializationCoordinate n r → ℝ)).map
            (nonAmplitudeEnvironmentTuple n r))
            (frozenHiddenTaylorConditionalCosineKernelAdaptedChordSingularMarginEvent
              n r M sigma)ᶜ <
            ENNReal.ofReal (logarithmicTailTolerance n D) := by
  obtain ⟨d, N, delta, rho, hd, hN, hmesh, _hdelta, _hdeltaOne, _hrho, htail⟩ :=
    exists_eventually_scaledFactorialAdaptedChordGridDetEvent_tail_logarithmicRank hR hD
  let floor : ℝ := d / (2 * 3 ^ 5)
  let sigma : ℝ := Real.sqrt ((floor / 2) / 5 ^ 4)
  have hfloor : 0 < floor := by dsimp only [floor]; positivity
  have hrad : 0 ≤ (floor / 2) / 5 ^ 4 := by positivity
  have hsigma : 0 < sigma := Real.sqrt_pos.2 (by positivity)
  have hsigmaSq : sigma ^ 2 ≤ (floor / 2) / 5 ^ 4 := by
    dsimp only [sigma]
    rw [Real.sq_sqrt hrad]
  refine ⟨sigma, hsigma, ?_⟩
  filter_upwards [htail, eventually_gt_atTop 0] with n htail hn
  obtain ⟨M, hgridTail⟩ := htail
  let r := logarithmicHiddenRank R n
  have hmargin :=
    measure_map_adaptedChordSingularMarginEvent_compl_le_gridDetEvent_compl
      (n := n) (r := r) (M := M) (N := N) (delta := floor) (sigma := sigma)
      (Nat.ne_of_gt hn) hN hfloor hmesh hsigma hsigmaSq
  refine ⟨M, ?_⟩
  exact hmargin.trans_lt (by simpa only [floor, r] using hgridTail)

end

end MMNNTrain
