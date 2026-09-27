import MMNNTrain.InitializationChordJetDiskScoreRadiusAlignment
import MMNNTrain.InitializationAllFrequencySupport
import MMNNTrain.InitializationPostKickMixedNetScoreConditionalAdapter
import MMNNTrain.InitializationPostKickMixedCurveRenewalDecay

/-!
# Exact-score diagonal and mixed-kernel boundary

The scheduled compactified exact-score event controls the diagonal derivative
of the point-score field.  The population old--new renewal lemma, however,
uses a lower bound for the point score itself.  This file records the exact
diagonal consequence and composes it with the established population lemma
while leaving that genuinely different point-score input explicit.
-/

namespace MMNNTrain

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- Uniform lower energy for the derivative of the physical point-score
field.  This is the quantity directly seen by the diagonal of the
compactified chord chart. -/
def initializationPostKickMixedPointScoreDerivativeGoodEvent
    (target : RealTrigPolynomial) (n r : ℕ) (u : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  {z | ∀ x ∈ Icc (-1 : ℝ) 1,
    u ^ 2 ≤ ∑ i,
      (deriv (fun t ↦ initialHiddenKickPointScore
        (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
        t i) x) ^ 2}

/-- Off the compactified exact-score small event, its diagonal gives a
uniform derivative-score energy lower bound.  The almost-sure unit-frequency
event is needed to identify the diagonal with a derivative in the ordinary
calculus sense. -/
theorem allInnerFrequencyUnitEvent_inter_compl_compactifiedExactScoreEndpointSmallEvent_subset_pointScoreDerivativeGood
    {n r : ℕ} (target : RealTrigPolynomial) (hn : 0 < n) {u : ℝ}
    (hu : 0 ≤ u) :
    allInnerFrequencyUnitEvent n r ∩
        (compactifiedExactScoreEndpointSmallEvent target u)ᶜ ⊆
      initializationPostKickMixedPointScoreDerivativeGoodEvent target n r u := by
  intro z hz x hx
  have hfrequency : ∀ j, |(decodeInitialization z).1.innerFrequency j| ≤ 1 :=
    decodeInitialization_innerFrequency_abs_le_one_of_mem_allInnerFrequencyUnitEvent
      z hz.1
  let e := nonAmplitudeEnvironmentTuple n r z
  let a := initializationOutputAmplitudeVector n r z
  let fixed := (decodeInitialization z).1
  let k : CompactifiedChordEndpoint := ⟨(x, x), hx, hx⟩
  have hnot : ¬ ‖initialHiddenKickCompactifiedChordScoreEuclideanVector
      e target.eval a fixed x x‖ ≤ u := by
    intro hs
    exact hz.2 ⟨k, hs⟩
  have hroot : u < Real.sqrt
      (∑ i, (initialHiddenKickCompactifiedChordScore e target.eval a fixed x x i) ^ 2) := by
    rw [← norm_initialHiddenKickCompactifiedChordScoreEuclideanVector]
    exact lt_of_not_ge hnot
  have hsumNonneg : 0 ≤
      ∑ i, (initialHiddenKickCompactifiedChordScore e target.eval a fixed x x i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have henergy : u ^ 2 ≤
      ∑ i, (initialHiddenKickCompactifiedChordScore e target.eval a fixed x x i) ^ 2 := by
    nlinarith [Real.sqrt_nonneg
      (∑ i, (initialHiddenKickCompactifiedChordScore e target.eval a fixed x x i) ^ 2),
      Real.sq_sqrt hsumNonneg]
  have hdiag (i : Fin r) :
      deriv (fun t ↦ initialHiddenKickPointScore e target.eval a fixed t i) x =
        initialHiddenKickCompactifiedChordScore e target.eval a fixed x x i := by
    exact deriv_initialHiddenKickPointScore_eq_compactifiedChordScore_diagonal
      e target.eval a fixed x hn hfrequency target.continuous_eval i
  change u ^ 2 ≤ ∑ i,
    (deriv (fun t ↦ initialHiddenKickPointScore
      (nonAmplitudeEnvironmentTuple n r z) target.eval
      (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 t i) x) ^ 2
  simpa only [e, a, fixed, hdiag] using henergy

/-- The scheduled exact-score tail also controls failure of the derivative
score event, with only the null unit-frequency complement added.  This is a
diagonal-derivative estimate, not a tail for the point-score event required by
old--new separation. -/
theorem exists_eventually_measure_pointScoreDerivativeGoodEvent_compl_le
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) (target : RealTrigPolynomial) :
    ∃ N₀ : ℕ, ∃ deltaEnv : ℝ, 0 < N₀ ∧ 0 < deltaEnv ∧
      ∀ᶠ n : ℕ in atTop,
        let r := logarithmicHiddenRank R n
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ))
          (initializationPostKickMixedPointScoreDerivativeGoodEvent target n r
            (logarithmicTailTolerance n (D + 4)))ᶜ ≤
          ENNReal.ofReal (9 * logarithmicTailTolerance n D) := by
  obtain ⟨N₀, deltaEnv, hN₀, hdeltaEnv, htail⟩ :=
    exists_eventually_compactifiedExactScoreEndpointSmallEvent_le_diskNineLogTail
      hR hD target
  refine ⟨N₀, deltaEnv, hN₀, hdeltaEnv, ?_⟩
  filter_upwards [htail, eventually_gt_atTop (1 : ℕ)] with n htail hn
  dsimp only at htail ⊢
  let r := logarithmicHiddenRank R n
  let u := logarithmicTailTolerance n (D + 4)
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have hfreq : μ (allInnerFrequencyUnitEvent n r)ᶜ = 0 := by
    exact ae_iff.mp (ae_mem_allInnerFrequencyUnitEvent n r)
  have hbad :
      (initializationPostKickMixedPointScoreDerivativeGoodEvent target n r u)ᶜ ⊆
        (allInnerFrequencyUnitEvent n r)ᶜ ∪
          compactifiedExactScoreEndpointSmallEvent target u := by
    intro z hz
    by_cases hfrequency : z ∈ allInnerFrequencyUnitEvent n r
    · by_cases hsmall : z ∈ compactifiedExactScoreEndpointSmallEvent target u
      · exact Or.inr hsmall
      · exact False.elim (hz
          (allInnerFrequencyUnitEvent_inter_compl_compactifiedExactScoreEndpointSmallEvent_subset_pointScoreDerivativeGood
            target (by omega) (by
              dsimp [u]
              exact (logarithmicTailTolerance_pos hn (D + 4)).le)
            ⟨hfrequency, hsmall⟩))
    · exact Or.inl hfrequency
  calc
    μ (initializationPostKickMixedPointScoreDerivativeGoodEvent target n r u)ᶜ ≤
        μ ((allInnerFrequencyUnitEvent n r)ᶜ ∪
          compactifiedExactScoreEndpointSmallEvent target u) := measure_mono hbad
    _ ≤ μ (allInnerFrequencyUnitEvent n r)ᶜ +
          μ (compactifiedExactScoreEndpointSmallEvent target u) := measure_union_le _ _
    _ ≤ ENNReal.ofReal (9 * logarithmicTailTolerance n D) := by
      rw [hfreq]
      simpa [μ, r, u] using htail

/-- Conditional mixed-kernel composition of the compactified exact-score
diagonal bridge.  The additional `hpoint` hypothesis is deliberately the
literal point-score event: the TeX old--new separation argument uses the
kick displacement at `x`, whereas the diagonal compactified chord controls
the derivative of that point-score field.  No implication between these two
quantities is assumed here. -/
theorem fullEntryEvent_inter_compactifiedExactScoreComplement_and_pointScoreGood_implies_mixedKernelRenewal
    {n r : ℕ} (B A W H : ℝ) (z : InitializationCoordinate n r → ℝ)
    (hzEntry : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) (hn : n ≠ 0) (hr : r ≠ 0)
    {u q expansion Lambda s : ℝ} (hu : 0 ≤ u) (hq : 0 ≤ q)
    (hfrequency : z ∈ allInnerFrequencyUnitEvent n r)
    (hnotSmall : z ∉ compactifiedExactScoreEndpointSmallEvent target u)
    (hpoint : z ∈ initializationPostKickMixedPointScoreGoodEvent target n r q)
    (hs : 2 ≤ s) (hLambda : 8 * s ^ 2 ≤ Lambda)
    (hkick : Lambda / s ≤
      Real.sqrt ((r : ℝ) * expansion ^ 2 * q) / Real.sqrt (r : ℝ))
    (hold : Real.sqrt ((r : ℝ) * (((n : ℝ) + 1) * H) ^ 2) /
      Real.sqrt (r : ℝ) ≤ s) :
    ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
      u ^ 2 ≤ ∑ i,
        (deriv (fun t ↦ initialHiddenKickPointScore
          (nonAmplitudeEnvironmentTuple n r z) target.eval
          (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
          t i) x) ^ 2 ∧
      postKickMixedCurvePopulationGaussianKernel r
        (initializationPostFirstKickHiddenCurvePair target expansion z).1
        (initializationPostFirstKickHiddenCurvePair target expansion z).2 x y ≤
        Real.exp (-((Lambda / (2 * s ^ 2)) ^ 2 / 6)) / 2 := by
  intro x hx y hy
  have hderivative :=
    allInnerFrequencyUnitEvent_inter_compl_compactifiedExactScoreEndpointSmallEvent_subset_pointScoreDerivativeGood
      target (Nat.pos_of_ne_zero hn) hu ⟨hfrequency, hnotSmall⟩ x hx
  change ∀ t ∈ Icc (-1 : ℝ) 1,
    initialHiddenKickPointScoreEnergyAtLeast
      (nonAmplitudeEnvironmentTuple n r z) target.eval
      (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 t q at hpoint
  have hpopulation := fullEntryEvent_postFirstKickMixedPopulationKernel_le_renewal
    B A W H z hzEntry target hn hr expansion q Lambda s hq
    hpoint
    hs hLambda hkick hold x hx y hy
  exact ⟨hderivative, hpopulation⟩

#print axioms allInnerFrequencyUnitEvent_inter_compl_compactifiedExactScoreEndpointSmallEvent_subset_pointScoreDerivativeGood
#print axioms exists_eventually_measure_pointScoreDerivativeGoodEvent_compl_le
#print axioms fullEntryEvent_inter_compactifiedExactScoreComplement_and_pointScoreGood_implies_mixedKernelRenewal

end

end MMNNTrain
