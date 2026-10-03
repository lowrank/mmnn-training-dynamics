import MMNNTrain.Initialization.EntryKick.Fields.InitializationPostKickStrictProjectionChordDistanceShell
import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedExactScoreUniformPostKickLower

/-!
# Uniform chord lower bound after strict-high projection

The full-entry exact-score event supplies a simultaneous post-kick lower
chord bound.  The source-tail shell controls the perturbation under strict
projection, so their intersection transfers that lower bound to the frozen
high sample without charging full-entry failure twice.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The exact-score and source-tail event whose intersection yields the
projected frozen sample's compactified chord lower bound. -/
def initializationPostKickStrictProjectionChordLowerGoodEvent
    (n r M : ℕ) (target : RealTrigPolynomial)
    (B A W H tau highRadius complementRadius u : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  initializationPostKickStrictProjectionChordDistanceGoodEvent
      n r M B A W H tau highRadius complementRadius ∩
    (compactifiedExactScoreEndpointSmallEvent target u)ᶜ

/-- On the combined shell, every compactified post-kick chord vector of the
strict frozen-high sample retains the chosen lower energy. -/
theorem initializationPostKickStrictProjectionChordLowerGoodEvent_implies_projected_lower
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0)
    (expansion : ℝ) {B A W H tau highRadius complementRadius u projectedLower : ℝ}
    (hB : 0 ≤ B) (hhighRadius : 0 ≤ highRadius)
    (hcomplementRadius : 0 ≤ complementRadius)
    (hprojectedLower : 0 ≤ projectedLower)
    (hu : 0 ≤ u)
    (hscoreMargin : 0 ≤ Real.sqrt (r : ℝ) * |expansion| * Real.sqrt (u ^ 2) -
      Real.sqrt ((r : ℝ) * ((n : ℝ) * H) ^ 2))
    (hlowerMargin : Real.sqrt projectedLower +
      (r : ℝ) * |expansion| *
        (complementRadius *
          (B + target.coefficientSum + 2 * highRadius + complementRadius)) ≤
      Real.sqrt ((Real.sqrt (r : ℝ) * |expansion| * Real.sqrt (u ^ 2) -
        Real.sqrt ((r : ℝ) * ((n : ℝ) * H) ^ 2)) ^ 2))
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostKickStrictProjectionChordLowerGoodEvent
      n r M target B A W H tau highRadius complementRadius u) :
    initializationPostFirstKickStrictFrozenHighSample
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).1
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2 ∈
      initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
        n r target expansion projectedLower := by
  have hscoreLower :=
    fullEntryEvent_inter_compl_compactifiedExactScoreEndpointSmallEvent_subset_postKickUniform
      B A W H target expansion u hn hu hscoreMargin
  have hzLower := hscoreLower ⟨hz.1.1.1, hz.2⟩
  have hdistance : ∀ k : CompactifiedChordEndpoint,
      ‖hiddenCurveCompactifiedDividedDifferenceEuclideanVector
          (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1
              (decodeInitialization z).2 target.eval)
            (etaKick n r expansion)) k.1.1 k.1.2 -
        hiddenCurveCompactifiedDividedDifferenceEuclideanVector
          (decodeInitialization
            (initializationPostFirstKickStrictFrozenHighSample
              (initializationActualStrictEnvironmentHigh
                (n := n) (r := r) M tau z).1
              (initializationActualStrictEnvironmentHigh
                (n := n) (r := r) M tau z).2)).1
          (simultaneousStep
            (decodeInitialization
              (initializationPostFirstKickStrictFrozenHighSample
                (initializationActualStrictEnvironmentHigh
                  (n := n) (r := r) M tau z).1
                (initializationActualStrictEnvironmentHigh
                  (n := n) (r := r) M tau z).2)).2
            (populationGradient
              (decodeInitialization
                (initializationPostFirstKickStrictFrozenHighSample
                  (initializationActualStrictEnvironmentHigh
                    (n := n) (r := r) M tau z).1
                  (initializationActualStrictEnvironmentHigh
                    (n := n) (r := r) M tau z).2)).1
              (decodeInitialization
                (initializationPostFirstKickStrictFrozenHighSample
                  (initializationActualStrictEnvironmentHigh
                    (n := n) (r := r) M tau z).1
                  (initializationActualStrictEnvironmentHigh
                    (n := n) (r := r) M tau z).2)).2 target.eval)
            (etaKick n r expansion)) k.1.1 k.1.2‖ ≤
        (r : ℝ) * |expansion| *
          (complementRadius *
            (B + target.coefficientSum + 2 * highRadius + complementRadius)) := by
    intro k
    exact norm_postFirstKickCompactifiedChord_sub_actualStrictFrozenHigh_le_of_mem_distanceGoodEvent
      target hn expansion hB hhighRadius hcomplementRadius hz.1 k.1.1 k.1.2
  exact strictProjectedFrozenSample_mem_compactifiedChordLower_of_original_of_chordDistance
    target expansion tau (sq_nonneg _) hprojectedLower hlowerMargin hzLower hdistance

/-- The exact-score-small failure restricted to full entry is covered by the
finite compactified endpoint grid.  This lets the combined shell reuse node
tails without paying the full-entry failure a second time. -/
theorem measure_fullEntryEvent_inter_compactifiedExactScoreEndpointSmallEvent_le_of_grid
    {n r N : ℕ} (B A W H : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (target : RealTrigPolynomial) (hn : 0 < n) (hN : 0 < N) (u : ℝ)
    (failure : {q : ℝ × ℝ // q ∈ compactifiedChordEndpointGrid N} → ℝ≥0∞)
    (hnode : ∀ p,
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (compactifiedExactScoreGridNodeSmallEvent B A W target u p) ≤ failure p) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (fullEntryEvent n r B A W H ∩
          compactifiedExactScoreEndpointSmallEvent target u) ≤ ∑ p, failure p := by
  have hsubset :
      fullEntryEvent n r B A W H ∩ compactifiedExactScoreEndpointSmallEvent
          (n := n) (r := r) target u ⊆
        ⋃ p : {q : ℝ × ℝ // q ∈ compactifiedChordEndpointGrid N},
          compactifiedExactScoreGridNodeSmallEvent B A W target u p := by
    simpa only [compactifiedExactScoreEndpointSmallEvent,
      compactifiedExactScoreGridNodeSmallEvent] using
      fullEntryEvent_inter_exists_compactifiedChordEndpoint_exactScore_small_subset_iUnion_grid
        (n := n) (r := r) B A W H hB hA hW target hn hN u
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (fullEntryEvent n r B A W H ∩
          compactifiedExactScoreEndpointSmallEvent (n := n) (r := r) target u) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (⋃ p : {q : ℝ × ℝ // q ∈ compactifiedChordEndpointGrid N},
          compactifiedExactScoreGridNodeSmallEvent B A W target u p) := measure_mono hsubset
    _ ≤
      ∑ p, (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))
          (compactifiedExactScoreGridNodeSmallEvent B A W target u p) :=
      measure_iUnion_fintype_le _ _
    _ ≤ ∑ p, failure p := Finset.sum_le_sum fun p _ ↦ hnode p

/-- The simultaneous exact-score/source-tail shell costs one entry charge,
the fixed-grid score charges, and the two source-field tail charges. -/
theorem measure_initializationPostKickStrictProjectionChordLowerGoodEvent_compl_le
    {n r M : ℕ} (target : RealTrigPolynomial)
    (B A W H tau highRadius complementRadius u : ℝ)
    {entryFailure scoreFailure highFailure complementFailure : ℝ≥0∞}
    (hentry : (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
        (fullEntryEvent n r B A W H)ᶜ ≤ entryFailure)
    (hscore : (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
        (fullEntryEvent n r B A W H ∩
          compactifiedExactScoreEndpointSmallEvent (n := n) (r := r) target u) ≤
      scoreFailure)
    (hhigh : (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
        (initializationActualStrictHighSourceTailEvent n r M tau highRadius) ≤ highFailure)
    (hcomplement : (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
        (initializationActualStrictComplementSourceTailEvent
          n r M tau complementRadius) ≤ complementFailure) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationPostKickStrictProjectionChordLowerGoodEvent
        n r M target B A W H tau highRadius complementRadius u)ᶜ ≤
      entryFailure + scoreFailure + highFailure + complementFailure := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let entry := fullEntryEvent n r B A W H
  let score := compactifiedExactScoreEndpointSmallEvent (n := n) (r := r) target u
  let high := initializationActualStrictHighSourceTailEvent n r M tau highRadius
  let complement := initializationActualStrictComplementSourceTailEvent
    n r M tau complementRadius
  have hsubset :
      (initializationPostKickStrictProjectionChordLowerGoodEvent
        n r M target B A W H tau highRadius complementRadius u)ᶜ ⊆
      entryᶜ ∪ ((entry ∩ score) ∪ (high ∪ complement)) := by
    intro z hz
    by_cases hentryz : z ∈ entry
    · by_cases hhighz : z ∈ high
      · exact Or.inr (Or.inr (Or.inl hhighz))
      · by_cases hcomplementz : z ∈ complement
        · exact Or.inr (Or.inr (Or.inr hcomplementz))
        · by_cases hscorez : z ∈ score
          · exact Or.inr (Or.inl ⟨hentryz, hscorez⟩)
          · apply False.elim (hz ?_)
            exact ⟨⟨⟨hentryz, hhighz⟩, hcomplementz⟩, hscorez⟩
    · exact Or.inl hentryz
  calc
    μ (initializationPostKickStrictProjectionChordLowerGoodEvent
        n r M target B A W H tau highRadius complementRadius u)ᶜ ≤
      μ (entryᶜ ∪ ((entry ∩ score) ∪ (high ∪ complement))) := measure_mono hsubset
    _ ≤ μ entryᶜ + (μ (entry ∩ score) + (μ high + μ complement)) := by
      calc
        μ (entryᶜ ∪ ((entry ∩ score) ∪ (high ∪ complement))) ≤
            μ entryᶜ + μ ((entry ∩ score) ∪ (high ∪ complement)) := measure_union_le _ _
        _ ≤ μ entryᶜ + (μ (entry ∩ score) + μ (high ∪ complement)) :=
          by
            gcongr
            exact measure_union_le _ _
        _ ≤ μ entryᶜ + (μ (entry ∩ score) + (μ high + μ complement)) := by
          gcongr
          exact measure_union_le _ _
    _ ≤ entryFailure + (scoreFailure + (highFailure + complementFailure)) :=
      add_le_add hentry (add_le_add hscore (add_le_add hhigh hcomplement))
    _ = entryFailure + scoreFailure + highFailure + complementFailure := by
      simp [add_assoc]

/-- Package the pointwise projected chord lower bound as a lower-chord shell
for the analytic-kernel environment theorem. -/
def initializationPostKickStrictProjectionChordLowerEnvironmentShell
    {n r : ℕ} (target : RealTrigPolynomial) (expansion projectedLower : ℝ) :
    Set (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) :=
  {p | initializationPostFirstKickStrictFrozenHighSample p.1 p.2 ∈
    initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion projectedLower}

/-- The single initialization event that supplies both the robust analytic
curve-net comparison and the projected lower-chord shell. -/
def initializationPostKickStrictProjectionLocalizedGoodEvent
    {n r d L N M : ℕ} (target : RealTrigPolynomial)
    (B A Aproj W H step epsilon expansion tau highRadius complementRadius u : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  initializationPostKickStrictProjectionAnalyticKernelGoodEvent
      n r d L N M target B A Aproj W H step epsilon expansion tau ∩
    initializationPostKickStrictProjectionChordLowerGoodEvent
      n r M target B A W H tau highRadius complementRadius u

/-- A probability ledger for the localized covariance shell, charging
full-entry failure once even though both component events use full entry. -/
theorem measure_initializationPostKickStrictProjectionLocalizedGoodEvent_compl_le
    {n r d L N M : ℕ} (target : RealTrigPolynomial)
    (B A Aproj W H step epsilon expansion tau highRadius complementRadius u : ℝ)
    {entryFailure netFailure scoreFailure highFailure complementFailure : ℝ≥0∞}
    (hentry : (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
        (fullEntryEvent n r B A W H)ᶜ ≤ entryFailure)
    (hnet : (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
        (initializationPostKickFiniteCurveNetEndpointGridBadEvent
          (n := n) (N := N)
          (postKickAnalyticTaylorCoefficientGrid r d L
            (initializationPostFirstKickAnalyticTaylorCoefficientRadius
              n r B Aproj W H target expansion) step) epsilon) ≤ netFailure)
    (hscore : (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
        (fullEntryEvent n r B A W H ∩
          compactifiedExactScoreEndpointSmallEvent (n := n) (r := r) target u) ≤
      scoreFailure)
    (hhigh : (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
        (initializationActualStrictHighSourceTailEvent n r M tau highRadius) ≤ highFailure)
    (hcomplement : (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
        (initializationActualStrictComplementSourceTailEvent
          n r M tau complementRadius) ≤ complementFailure) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationPostKickStrictProjectionLocalizedGoodEvent
        (d := d) (L := L) (N := N) (M := M)
        target B A Aproj W H step epsilon expansion tau highRadius complementRadius u)ᶜ ≤
      entryFailure + netFailure + scoreFailure + highFailure + complementFailure := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let entry := fullEntryEvent n r B A W H
  let netBad := initializationPostKickFiniteCurveNetEndpointGridBadEvent
    (n := n) (N := N)
    (postKickAnalyticTaylorCoefficientGrid r d L
      (initializationPostFirstKickAnalyticTaylorCoefficientRadius
        n r B Aproj W H target expansion) step) epsilon
  let score := compactifiedExactScoreEndpointSmallEvent (n := n) (r := r) target u
  let high := initializationActualStrictHighSourceTailEvent n r M tau highRadius
  let complement := initializationActualStrictComplementSourceTailEvent
    n r M tau complementRadius
  have hsubset :
      (initializationPostKickStrictProjectionLocalizedGoodEvent
        (d := d) (L := L) (N := N) (M := M)
        target B A Aproj W H step epsilon expansion tau highRadius complementRadius u)ᶜ ⊆
      entryᶜ ∪ (netBad ∪ ((entry ∩ score) ∪ (high ∪ complement))) := by
    intro z hz
    by_cases hentryz : z ∈ entry
    · by_cases hnetbad : z ∈ netBad
      · exact Or.inr (Or.inl hnetbad)
      · by_cases hhighz : z ∈ high
        · exact Or.inr (Or.inr (Or.inr (Or.inl hhighz)))
        · by_cases hcomplementz : z ∈ complement
          · exact Or.inr (Or.inr (Or.inr (Or.inr hcomplementz)))
          · by_cases hscorez : z ∈ score
            · exact Or.inr (Or.inr (Or.inl ⟨hentryz, hscorez⟩))
            · apply False.elim (hz ?_)
              have hnetgood : z ∉ netBad := hnetbad
              have hhighgood : z ∉ high := hhighz
              have hcomplementgood : z ∉ complement := hcomplementz
              have hscoregood : z ∉ score := hscorez
              change z ∈
                initializationPostKickStrictProjectionAnalyticKernelGoodEvent
                    n r d L N M target B A Aproj W H step epsilon expansion tau ∧
                  z ∈ initializationPostKickStrictProjectionChordLowerGoodEvent
                    n r M target B A W H tau highRadius complementRadius u
              constructor
              · change z ∈ entry ∩ netBadᶜ
                exact ⟨hentryz, hnetgood⟩
              · change z ∈
                  initializationPostKickStrictProjectionChordDistanceGoodEvent
                    n r M B A W H tau highRadius complementRadius ∩ scoreᶜ
                exact ⟨⟨⟨hentryz, hhighgood⟩, hcomplementgood⟩, hscoregood⟩
    · exact Or.inl hentryz
  calc
    μ (initializationPostKickStrictProjectionLocalizedGoodEvent
        (d := d) (L := L) (N := N) (M := M)
        target B A Aproj W H step epsilon expansion tau highRadius complementRadius u)ᶜ ≤
      μ (entryᶜ ∪ (netBad ∪ ((entry ∩ score) ∪ (high ∪ complement)))) :=
        measure_mono hsubset
    _ ≤ μ entryᶜ +
        (μ netBad + (μ (entry ∩ score) + (μ high + μ complement))) := by
      calc
        μ (entryᶜ ∪ (netBad ∪ ((entry ∩ score) ∪ (high ∪ complement)))) ≤
            μ entryᶜ + μ (netBad ∪ ((entry ∩ score) ∪ (high ∪ complement))) :=
          measure_union_le _ _
        _ ≤ μ entryᶜ + (μ netBad + μ ((entry ∩ score) ∪ (high ∪ complement))) := by
          gcongr
          exact measure_union_le _ _
        _ ≤ μ entryᶜ + (μ netBad + (μ (entry ∩ score) + μ (high ∪ complement))) := by
          gcongr
          exact measure_union_le _ _
        _ ≤ μ entryᶜ + (μ netBad + (μ (entry ∩ score) + (μ high + μ complement))) := by
          gcongr
          exact measure_union_le _ _
    _ ≤ entryFailure + (netFailure + (scoreFailure + (highFailure + complementFailure))) :=
      add_le_add hentry (add_le_add hnet (add_le_add hscore (add_le_add hhigh hcomplement)))
    _ = entryFailure + netFailure + scoreFailure + highFailure + complementFailure := by
      simp [add_assoc]

/-- Membership in the combined initialization event places the exposed
environment/high pair in the exact localized shell consumed by the Schur
calibration. -/
theorem initializationActualStrictEnvironmentHigh_mem_localizedCovarianceShell_of_goodEvent
    {n r d L N M : ℕ} (target : RealTrigPolynomial)
    (B A Aproj W H step epsilon expansion tau highRadius complementRadius u projectedLower : ℝ)
    (hn : n ≠ 0) (hA : 0 ≤ A) (hAproj : Real.sqrt (n : ℝ) * A < Aproj)
    (hB : 0 ≤ B) (hhighRadius : 0 ≤ highRadius)
    (hcomplementRadius : 0 ≤ complementRadius)
    (hprojectedLower : 0 ≤ projectedLower) (hu : 0 ≤ u)
    (hscoreMargin : 0 ≤ Real.sqrt (r : ℝ) * |expansion| * Real.sqrt (u ^ 2) -
      Real.sqrt ((r : ℝ) * ((n : ℝ) * H) ^ 2))
    (hlowerMargin : Real.sqrt projectedLower +
      (r : ℝ) * |expansion| *
        (complementRadius *
          (B + target.coefficientSum + 2 * highRadius + complementRadius)) ≤
      Real.sqrt ((Real.sqrt (r : ℝ) * |expansion| * Real.sqrt (u ^ 2) -
        Real.sqrt ((r : ℝ) * ((n : ℝ) * H) ^ 2)) ^ 2))
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostKickStrictProjectionLocalizedGoodEvent
      (d := d) (L := L) (N := N) (M := M)
      target B A Aproj W H step epsilon expansion tau highRadius complementRadius u) :
    initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z ∈
      initializationPostKickStrictReferenceLocalizedCovarianceEnvironmentShell
        d L N target B Aproj W H step epsilon expansion
        (initializationPostKickStrictProjectionChordLowerEnvironmentShell
          target expansion projectedLower) := by
  have hnet := strictProjectedFrozenSample_mem_analyticCurveNetGoodEvent
    (M := M) hn target hA hAproj hz.1
  have hlower := initializationPostKickStrictProjectionChordLowerGoodEvent_implies_projected_lower
    target hn expansion hB hhighRadius hcomplementRadius hprojectedLower hu
      hscoreMargin hlowerMargin hz.2
  change initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z ∈
    initializationPostKickStrictProjectionChordLowerEnvironmentShell
      target expansion projectedLower at hlower
  change
    initializationPostFirstKickStrictFrozenHighSample
        (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).1
        (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2 ∈
        initializationPostKickAnalyticCurveNetGoodEvent n r d L N B Aproj W H
          (initializationPostFirstKickAnalyticTaylorCoefficientRadius
            n r B Aproj W H target expansion) step epsilon ∧
      initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z ∈
        initializationPostKickStrictProjectionChordLowerEnvironmentShell
          target expansion projectedLower
  exact ⟨hnet, hlower⟩

/-- The exposed-pair localized covariance shell fails with at most the five
explicit charges: full entry, analytic net, endpoint score, and the two
strict-source tails. -/
theorem measure_initializationActualStrictEnvironmentHigh_not_mem_localizedCovarianceShell_le
    {n r d L N M : ℕ} (target : RealTrigPolynomial)
    (B A Aproj W H step epsilon expansion tau highRadius complementRadius u projectedLower : ℝ)
    (hn : n ≠ 0) (hA : 0 ≤ A) (hAproj : Real.sqrt (n : ℝ) * A < Aproj)
    (hB : 0 ≤ B) (hhighRadius : 0 ≤ highRadius)
    (hcomplementRadius : 0 ≤ complementRadius)
    (hprojectedLower : 0 ≤ projectedLower) (hu : 0 ≤ u)
    (hscoreMargin : 0 ≤ Real.sqrt (r : ℝ) * |expansion| * Real.sqrt (u ^ 2) -
      Real.sqrt ((r : ℝ) * ((n : ℝ) * H) ^ 2))
    (hlowerMargin : Real.sqrt projectedLower +
      (r : ℝ) * |expansion| *
        (complementRadius *
          (B + target.coefficientSum + 2 * highRadius + complementRadius)) ≤
      Real.sqrt ((Real.sqrt (r : ℝ) * |expansion| * Real.sqrt (u ^ 2) -
        Real.sqrt ((r : ℝ) * ((n : ℝ) * H) ^ 2)) ^ 2))
    {entryFailure netFailure scoreFailure highFailure complementFailure : ℝ≥0∞}
    (hentry : (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
        (fullEntryEvent n r B A W H)ᶜ ≤ entryFailure)
    (hnet : (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
        (initializationPostKickFiniteCurveNetEndpointGridBadEvent
          (n := n) (N := N)
          (postKickAnalyticTaylorCoefficientGrid r d L
            (initializationPostFirstKickAnalyticTaylorCoefficientRadius
              n r B Aproj W H target expansion) step) epsilon) ≤ netFailure)
    (hscore : (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
        (fullEntryEvent n r B A W H ∩
          compactifiedExactScoreEndpointSmallEvent (n := n) (r := r) target u) ≤
      scoreFailure)
    (hhigh : (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
        (initializationActualStrictHighSourceTailEvent n r M tau highRadius) ≤ highFailure)
    (hcomplement : (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
        (initializationActualStrictComplementSourceTailEvent
          n r M tau complementRadius) ≤ complementFailure) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z ∉
        initializationPostKickStrictReferenceLocalizedCovarianceEnvironmentShell
          d L N target B Aproj W H step epsilon expansion
          (initializationPostKickStrictProjectionChordLowerEnvironmentShell
            target expansion projectedLower)} ≤
      entryFailure + netFailure + scoreFailure + highFailure + complementFailure := by
  let G := initializationPostKickStrictProjectionLocalizedGoodEvent
    (n := n) (r := r) (d := d) (L := L) (N := N) (M := M)
      target B A Aproj W H step epsilon expansion tau
      highRadius complementRadius u
  let lowerShell := initializationPostKickStrictProjectionChordLowerEnvironmentShell
    (n := n) (r := r) target expansion projectedLower
  have hgood : ∀ z ∈ G,
      initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z ∈
        initializationPostKickStrictReferenceLocalizedCovarianceEnvironmentShell
          d L N target B Aproj W H step epsilon expansion lowerShell := by
    intro z hz
    exact initializationActualStrictEnvironmentHigh_mem_localizedCovarianceShell_of_goodEvent
      target B A Aproj W H step epsilon expansion tau highRadius complementRadius u
        projectedLower hn hA hAproj hB hhighRadius hcomplementRadius hprojectedLower hu
        hscoreMargin hlowerMargin hz
  have hfailure :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) Gᶜ ≤
        entryFailure + netFailure + scoreFailure + highFailure + complementFailure := by
    simpa only [G, initializationPostKickStrictProjectionLocalizedGoodEvent] using
      measure_initializationPostKickStrictProjectionLocalizedGoodEvent_compl_le
        (d := d) (L := L) (N := N) (M := M) target B A Aproj W H step epsilon expansion tau
          highRadius complementRadius u hentry hnet hscore hhigh hcomplement
  simpa only [lowerShell] using
    measure_initializationActualStrictEnvironmentHigh_not_mem_localizedCovarianceShell_le_of_goodEvent
      (d := d) (L := L) (N := N) (M := M) target B Aproj W H step epsilon expansion tau
        lowerShell G hgood hfailure

/-- On the combined projected good event, the literal actual-reference
finite-source covariance is at most `1/64`. -/
theorem initializationActualStrictReferenceCandidateCovariance_le_one_div_64_of_projectedLocalizedGoodEvent
    {n r d L N M : ℕ} (target : RealTrigPolynomial)
    (B A Aproj W H step epsilon expansion tau highRadius complementRadius u projectedLower : ℝ)
    (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N)
    (hA : 0 ≤ A) (hAproj : Real.sqrt (n : ℝ) * A < Aproj)
    (hAproj0 : 0 ≤ Aproj) (hB : 0 ≤ B) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hstep : 0 < step) (hepsilon : 0 ≤ epsilon)
    (hreach : 2 * initializationPostFirstKickAnalyticTaylorCoefficientRadius
      n r B Aproj W H target expansion ≤ step * L)
    (hprojectedLower : 0 < projectedLower)
    (hgrowth : postKickPopulationGaussianCanonicalLowerChordThreshold r ≤ projectedLower)
    (herror : initializationPostKickAnalyticCurveNetOperatorError
      n r d L N B Aproj W H step epsilon target expansion ≤ 1 / 128)
    (hhighRadius : 0 ≤ highRadius)
    (hcomplementRadius : 0 ≤ complementRadius) (hu : 0 ≤ u)
    (hscoreMargin : 0 ≤ Real.sqrt (r : ℝ) * |expansion| * Real.sqrt (u ^ 2) -
      Real.sqrt ((r : ℝ) * ((n : ℝ) * H) ^ 2))
    (hlowerMargin : Real.sqrt projectedLower +
      (r : ℝ) * |expansion| *
        (complementRadius *
          (B + target.coefficientSum + 2 * highRadius + complementRadius)) ≤
      Real.sqrt ((Real.sqrt (r : ℝ) * |expansion| * Real.sqrt (u ^ 2) -
        Real.sqrt ((r : ℝ) * ((n : ℝ) * H) ^ 2)) ^ 2))
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostKickStrictProjectionLocalizedGoodEvent
      (n := n) (r := r) (d := d) (L := L) (N := N) (M := M)
      target B A Aproj W H step epsilon expansion tau highRadius complementRadius u) :
    ‖finiteSourceFeatureCovariance
      (initializationPostFirstKickStrictReferenceCandidateFeatureMap target
        (etaKick n r expansion)
        (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).1
        (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2)‖ ≤ 1 / 64 := by
  let lowerShell := initializationPostKickStrictProjectionChordLowerEnvironmentShell
    (n := n) (r := r) target expansion projectedLower
  have heh := initializationActualStrictEnvironmentHigh_mem_localizedCovarianceShell_of_goodEvent
    target B A Aproj W H step epsilon expansion tau highRadius complementRadius u
      projectedLower hn hA hAproj hB hhighRadius hcomplementRadius
      hprojectedLower.le hu
      hscoreMargin hlowerMargin hz
  have hcov := finiteSourceFeatureCovariance_strictReferenceCandidate_le_one_div_64_on_localizedEnvironmentShell
    hn hr hN target expansion hB hAproj0 hW hH hstep hepsilon hreach hprojectedLower hgrowth
      herror (lowerChordShell := lowerShell) (by
        intro e high hh
        exact hh)
  exact hcov _ _ heh

theorem initializationActualStrictEnvironmentHigh_mem_strictProjectionChordLowerEnvironmentShell
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0)
    (expansion : ℝ) {B A W H tau highRadius complementRadius u projectedLower : ℝ}
    (hB : 0 ≤ B) (hhighRadius : 0 ≤ highRadius)
    (hcomplementRadius : 0 ≤ complementRadius)
    (hprojectedLower : 0 ≤ projectedLower)
    (hu : 0 ≤ u)
    (hscoreMargin : 0 ≤ Real.sqrt (r : ℝ) * |expansion| * Real.sqrt (u ^ 2) -
      Real.sqrt ((r : ℝ) * ((n : ℝ) * H) ^ 2))
    (hlowerMargin : Real.sqrt projectedLower +
      (r : ℝ) * |expansion| *
        (complementRadius *
          (B + target.coefficientSum + 2 * highRadius + complementRadius)) ≤
      Real.sqrt ((Real.sqrt (r : ℝ) * |expansion| * Real.sqrt (u ^ 2) -
        Real.sqrt ((r : ℝ) * ((n : ℝ) * H) ^ 2)) ^ 2))
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostKickStrictProjectionChordLowerGoodEvent
      n r M target B A W H tau highRadius complementRadius u) :
    initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z ∈
      initializationPostKickStrictProjectionChordLowerEnvironmentShell
        target expansion projectedLower := by
  exact initializationPostKickStrictProjectionChordLowerGoodEvent_implies_projected_lower
    target hn expansion hB hhighRadius hcomplementRadius hprojectedLower hu hscoreMargin
      hlowerMargin hz

end

end MMNNTrain
