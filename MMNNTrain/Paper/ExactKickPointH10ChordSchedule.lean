import MMNNTrain.Paper.ExactKickPointH10ScheduledTail
import MMNNTrain.Initialization.Fields.Score.InitializationInitialCurveEnvelopeRenewalSchedule
import MMNNTrain.Initialization.EntryKick.Reference.InitializationPostKickStrictProjectionUpperReferenceShell
import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetPaperKickSlackExactScoreTail

/-!
## Mathematical correspondence

Role: Paper-specific moment, environment, or chord proof step.
Mathematical content: A scheduled coordinate H10 event controls chord envelopes and transfers them
to frozen-reference covariance comparison bounds.
Lean entry: `eventually_measureReal_frozenReferenceCovarianceNorm_bad_le`.
Manuscript references (secondary): `lem: exact kick upper`.
A supporting module is not by itself a proof of the full referenced paper statement.
-/

/-!
# Uniform compactified-chord bounds from the scheduled point-score `H^10` tail

The scheduled event controls each coordinate's point-score `H^10` norm at
scale `(log n)^K / sqrt r`. The deterministic divided-difference estimate
then gives the uniform coordinate chord bound, while the finite Hilbert sum
cancels `sqrt r` and gives the vector bound.
-/

namespace MMNNTrain

open Filter MeasureTheory Set

noncomputable section

/-- The measurable finite-coordinate failure event from the scheduled
point-score `H^10` estimate. -/
def exactKickPointH10ScheduledChordFailureEvent
    (n r : ℕ) (threshold K : ℝ) (target : RealTrigPolynomial) :
    Set (InitializationCoordinate n r → ℝ) :=
  (exactKickUpperAmplitudeMomentGoodSampleEvent n r threshold)ᶜ ∪
    ⋃ ij : Fin r × Fin 9, {z |
      (Real.log (n : ℝ)) ^ K / Real.sqrt (r : ℝ) <
        |exactKickPointScoreH10CoordinateIntegratedEnergyFormula
          (nonAmplitudeEnvironmentTuple n r z) target.eval
          (initializationOutputAmplitudeVector n r z) ij.1 ij.2.1|}

/-- Off the scheduled failure event, the actual compactified chord is
uniformly bounded on the whole chart: each coordinate has the `r^(-1/2)`
scale, and its Euclidean vector has no width loss. -/
theorem exactKickPointH10ScheduledChord_bounds_of_not_mem_failureEvent
    {n r : ℕ} (hn : 0 < n) (hr : 25 ≤ r) (threshold K : ℝ)
    (hthreshold : threshold ≤ (n : ℝ) / (2 * (r : ℝ)))
    (hlog : 1 < Real.log (n : ℝ))
    (target : RealTrigPolynomial)
    (htarget : populationNormSq target.eval = 1)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∉ exactKickPointH10ScheduledChordFailureEvent n r threshold K target) :
    (∀ (i : Fin r) (x y : ℝ), x ∈ Icc (-1 : ℝ) 1 → y ∈ Icc (-1 : ℝ) 1 →
      |initialHiddenKickCompactifiedChordScore
          (nonAmplitudeEnvironmentTuple n r z) target.eval
          (initializationOutputAmplitudeVector n r z)
          (exactKickH10FixedFromEnvironment (nonAmplitudeEnvironmentTuple n r z))
          x y i| ≤ 3 * (Real.log (n : ℝ)) ^ K / Real.sqrt (r : ℝ)) ∧
    (∀ (x y : ℝ), x ∈ Icc (-1 : ℝ) 1 → y ∈ Icc (-1 : ℝ) 1 →
      ‖initialHiddenKickCompactifiedChordScoreEuclideanVector
          (nonAmplitudeEnvironmentTuple n r z) target.eval
          (initializationOutputAmplitudeVector n r z)
          (exactKickH10FixedFromEnvironment (nonAmplitudeEnvironmentTuple n r z))
          x y‖ ≤ 3 * (Real.log (n : ℝ)) ^ K) ∧
    (∀ (i : Fin r) (j : Fin 9) (x : ℝ), x ∈ Icc (-1 : ℝ) 1 →
      |initialHiddenKickPointScoreIteratedDerivative
          (nonAmplitudeEnvironmentTuple n r z) target.eval
          (initializationOutputAmplitudeVector n r z)
          (exactKickH10FixedFromEnvironment (nonAmplitudeEnvironmentTuple n r z))
          i j.1 x| ≤ 3 * (Real.log (n : ℝ)) ^ K / Real.sqrt (r : ℝ)) ∧
    (∀ (j : Fin 9) (x : ℝ), x ∈ Icc (-1 : ℝ) 1 →
      Real.sqrt (∑ i : Fin r,
        (initialHiddenKickPointScoreIteratedDerivative
          (nonAmplitudeEnvironmentTuple n r z) target.eval
          (initializationOutputAmplitudeVector n r z)
          (exactKickH10FixedFromEnvironment (nonAmplitudeEnvironmentTuple n r z))
          i j.1 x) ^ 2) ≤ 3 * (Real.log (n : ℝ)) ^ K) := by
  let e := nonAmplitudeEnvironmentTuple n r z
  let a := initializationOutputAmplitudeVector n r z
  let X := nonAmplitudeEnvironmentTuple n r
  let fixed := exactKickH10FixedFromEnvironment e
  let E := exactKickUpperAmplitudeMomentGoodEnvironment n r threshold
  let G := exactKickUpperAmplitudeMomentGoodSampleEvent n r threshold
  let ε := (Real.log (n : ℝ)) ^ K / Real.sqrt (r : ℝ)
  have hgood : z ∈ G := by
    have hGnot : z ∉ Gᶜ := by
      intro hG
      apply hz
      change z ∈ Gᶜ ∪ _
      exact Or.inl hG
    by_contra h
    have hGcompl : z ∈ Gᶜ := by simpa only [Set.mem_compl_iff] using h
    exact hGnot hGcompl
  have hpre : G = X ⁻¹' E := by
    dsimp [G, E, X]
    exact (exactKickUpperAmplitudeMomentGoodEnvironment_preimage_eq n r threshold).symm
  have he : e ∈ E := by
    have hzpre : z ∈ X ⁻¹' E := by
      rw [← hpre]
      exact hgood
    change X z ∈ E
    exact Set.mem_preimage.mp hzpre
  have hbounds := exactKickUpperAmplitudeMomentGoodEnvironment_bounds
    hr threshold hthreshold e he target htarget
  have hfrequency : ∀ k, |fixed.innerFrequency k| ≤ 1 := by
    intro k
    have hf := hbounds.2.2.2.2 k
    rw [exactKickUpperEnvironmentFixedParameters_eq_h10Fixed e] at hf
    exact hf
  have henergy (i : Fin r) (j : Fin 9) :
      |exactKickPointScoreH10CoordinateIntegratedEnergyFormula e target.eval a i j.1| ≤ ε := by
    apply le_of_not_gt
    intro hlt
    apply hz
    change z ∈ Gᶜ ∪ _
    right
    exact Set.mem_iUnion.mpr ⟨(i, j), by
      simpa [exactKickPointH10ScheduledChordFailureEvent, e, a, ε] using hlt⟩
  have hnorm (i : Fin r) (j : Fin 9) :
      initialHiddenKickPointScoreIteratedDerivativeH10CoordinateNorm
        e target.eval a fixed i j.1 target.continuous_eval hn hfrequency ≤ ε := by
    have hEq :=
      initialHiddenKickPointScoreIteratedDerivativeH10CoordinateNorm_eq_exactKickPointScoreH10CoordinateIntegratedEnergyFormula
        e target.eval a i j.1 target.continuous_eval hn hfrequency
    have h := henergy i j
    rw [← hEq] at h
    have hnonneg : 0 ≤ initialHiddenKickPointScoreIteratedDerivativeH10CoordinateNorm
        e target.eval a fixed i j.1 target.continuous_eval hn hfrequency := by
      unfold initialHiddenKickPointScoreIteratedDerivativeH10CoordinateNorm
      exact norm_nonneg _
    simpa [fixed, abs_of_nonneg hnonneg] using h
  let H : Fin r → Fin 9 → ℝ := fun i j ↦ normalizedIntervalH10Norm
    (fun u ↦ iteratedDeriv j.1
      (fun v ↦ initialHiddenKickPointScore e target.eval a fixed v i) u)
    (contDiff_initialHiddenKickPointScore_iterated_ten
      e target.eval a fixed i target.continuous_eval hn hfrequency j.1)
  have hHnorm (i : Fin r) (j : Fin 9) :
      H i j = initialHiddenKickPointScoreIteratedDerivativeH10CoordinateNorm
        e target.eval a fixed i j.1 target.continuous_eval hn hfrequency := by
    dsimp [H, initialHiddenKickPointScoreIteratedDerivativeH10CoordinateNorm]
  have hHbound (i : Fin r) (j : Fin 9) : H i j ≤ ε := by
    rw [hHnorm i j]
    exact hnorm i j
  have hsum : ∑ i : Fin r, H i 0 ^ 2 ≤ (r : ℝ) * ε ^ 2 := by
    calc
      ∑ i : Fin r, H i 0 ^ 2 ≤ ∑ _i : Fin r, ε ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        have hHi : 0 ≤ H i 0 := norm_nonneg _
        exact (sq_le_sq₀ hHi (by positivity)).2 (hHbound i 0)
      _ = (r : ℝ) * ε ^ 2 := by simp
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hsqrtR : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.2 hrpos
  have hLnonneg : 0 ≤ (Real.log (n : ℝ)) ^ K :=
    Real.rpow_nonneg (by linarith) _
  have hεnonneg : 0 ≤ ε := by
    dsimp [ε]
    exact div_nonneg hLnonneg hsqrtR.le
  have hroot : Real.sqrt ((r : ℝ) * ε ^ 2) = (Real.log (n : ℝ)) ^ K := by
    calc
      Real.sqrt ((r : ℝ) * ε ^ 2) = Real.sqrt (r : ℝ) * ε := by
        rw [Real.sqrt_mul hrpos.le, Real.sqrt_sq hεnonneg]
      _ = (Real.log (n : ℝ)) ^ K := by
        dsimp [ε]
        field_simp [ne_of_gt hsqrtR]
  have hrow : initialHiddenKickPointScoreH10RowEnergy
      e target.eval a fixed target.continuous_eval hn hfrequency ≤
        (Real.log (n : ℝ)) ^ K := by
    change Real.sqrt (∑ i : Fin r, H i 0 ^ 2) ≤ (Real.log (n : ℝ)) ^ K
    exact (Real.sqrt_le_sqrt hsum).trans_eq hroot
  have hcoordinates : ∀ (i : Fin r) (x y : ℝ),
      x ∈ Icc (-1 : ℝ) 1 → y ∈ Icc (-1 : ℝ) 1 →
        |initialHiddenKickCompactifiedChordScore e target.eval a fixed x y i| ≤
          3 * (Real.log (n : ℝ)) ^ K / Real.sqrt (r : ℝ) := by
    intro i x y hx hy
    have hpoint := abs_initialHiddenKickCompactifiedChordScore_le_three_mul_H10
      e target.eval a fixed i target.continuous_eval hn hfrequency hx hy
    calc
      |initialHiddenKickCompactifiedChordScore e target.eval a fixed x y i| ≤
          3 * H i 0 := by simpa [H, iteratedDeriv_zero] using hpoint
      _ ≤ 3 * (Real.log (n : ℝ)) ^ K / Real.sqrt (r : ℝ) := by
        calc
          3 * H i 0 ≤ 3 * ((Real.log (n : ℝ)) ^ K / Real.sqrt (r : ℝ)) :=
            mul_le_mul_of_nonneg_left (by simpa [ε] using hHbound i 0) (by norm_num)
          _ = 3 * (Real.log (n : ℝ)) ^ K / Real.sqrt (r : ℝ) := by ring
  have hvector : ∀ (x y : ℝ), x ∈ Icc (-1 : ℝ) 1 → y ∈ Icc (-1 : ℝ) 1 →
      ‖initialHiddenKickCompactifiedChordScoreEuclideanVector e target.eval a fixed x y‖ ≤
        3 * (Real.log (n : ℝ)) ^ K := by
    intro x y hx hy
    calc
      _ ≤ 3 * initialHiddenKickPointScoreH10RowEnergy
          e target.eval a fixed target.continuous_eval hn hfrequency :=
        norm_initialHiddenKickCompactifiedChordScoreEuclideanVector_le_three_mul_pointH10RowEnergy
          e target.eval a fixed target.continuous_eval hn hfrequency hx hy
      _ ≤ 3 * (Real.log (n : ℝ)) ^ K := by
        exact mul_le_mul_of_nonneg_left hrow (by norm_num)
  have hsections : ∀ (i : Fin r) (j : Fin 9) (x : ℝ),
      x ∈ Icc (-1 : ℝ) 1 →
        |initialHiddenKickPointScoreIteratedDerivative e target.eval a fixed i j.1 x| ≤
          3 * (Real.log (n : ℝ)) ^ K / Real.sqrt (r : ℝ) := by
    intro i j x hx
    let f : ℝ → ℝ := fun u ↦ iteratedDeriv j.1
      (fun v ↦ initialHiddenKickPointScore e target.eval a fixed v i) u
    have hf := contDiff_initialHiddenKickPointScore_iterated_ten
      e target.eval a fixed i target.continuous_eval hn hfrequency j.1
    have hpoint := norm_iteratedDeriv_le_three_mul_normalizedIntervalH10Norm
      f hf ⟨0, by omega⟩ hx
    have hnormpoint : ‖iteratedDeriv j.1
        (fun v ↦ initialHiddenKickPointScore e target.eval a fixed v i) x‖ ≤ 3 * H i j := by
      simpa [f, H] using hpoint
    have hvalueEq := congrFun
      (iteratedDeriv_initialHiddenKickPointScore_eq_iteratedScore
        e target.eval a fixed i target.continuous_eval hn hfrequency j.1) x
    have hpoint' : |initialHiddenKickPointScoreIteratedDerivative
        e target.eval a fixed i j.1 x| ≤ 3 * H i j := by
      rw [Real.norm_eq_abs, hvalueEq] at hnormpoint
      exact hnormpoint
    calc
      |initialHiddenKickPointScoreIteratedDerivative e target.eval a fixed i j.1 x| ≤
          3 * ((Real.log (n : ℝ)) ^ K / Real.sqrt (r : ℝ)) := by
        calc
          _ ≤ 3 * H i j := hpoint'
          _ ≤ 3 * ((Real.log (n : ℝ)) ^ K / Real.sqrt (r : ℝ)) :=
            mul_le_mul_of_nonneg_left (by simpa [ε] using hHbound i j) (by norm_num)
      _ = 3 * (Real.log (n : ℝ)) ^ K / Real.sqrt (r : ℝ) := by ring
  have hsectionVectors : ∀ (j : Fin 9) (x : ℝ), x ∈ Icc (-1 : ℝ) 1 →
      Real.sqrt (∑ i : Fin r,
        (initialHiddenKickPointScoreIteratedDerivative e target.eval a fixed i j.1 x) ^ 2) ≤
          3 * (Real.log (n : ℝ)) ^ K := by
    intro j x hx
    have hsumJ : ∑ i : Fin r,
        (initialHiddenKickPointScoreIteratedDerivative e target.eval a fixed i j.1 x) ^ 2 ≤
          (r : ℝ) * (3 * ε) ^ 2 := by
      calc
        _ ≤ ∑ _i : Fin r, (3 * ε) ^ 2 := by
          apply Finset.sum_le_sum
          intro i hi
          have h := hsections i j x hx
          have hscaled :
              |initialHiddenKickPointScoreIteratedDerivative e target.eval a fixed i j.1 x| ≤
                3 * ε := by
            calc
              _ ≤ 3 * (Real.log (n : ℝ)) ^ K / Real.sqrt (r : ℝ) := h
              _ = 3 * ε := by simp [ε]; ring
          have hsquare := (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 hscaled
          simpa [sq_abs] using hsquare
        _ = (r : ℝ) * (3 * ε) ^ 2 := by simp
    have hroot3 : Real.sqrt ((r : ℝ) * (3 * ε) ^ 2) =
        3 * (Real.log (n : ℝ)) ^ K := by
      have hrootFactor : Real.sqrt (r : ℝ) * ε = (Real.log (n : ℝ)) ^ K := by
        calc
          _ = Real.sqrt ((r : ℝ) * ε ^ 2) := by
            rw [Real.sqrt_mul hrpos.le, Real.sqrt_sq hεnonneg]
          _ = _ := hroot
      calc
        Real.sqrt ((r : ℝ) * (3 * ε) ^ 2) = Real.sqrt (r : ℝ) * (3 * ε) := by
          rw [Real.sqrt_mul hrpos.le, Real.sqrt_sq (by positivity)]
        _ = 3 * (Real.log (n : ℝ)) ^ K := by
          calc
            _ = 3 * (Real.sqrt (r : ℝ) * ε) := by ring
            _ = 3 * (Real.log (n : ℝ)) ^ K := by rw [hrootFactor]
    exact (Real.sqrt_le_sqrt hsumJ).trans_eq hroot3
  exact ⟨by simpa [e, a] using hcoordinates, by simpa [e, a] using hvector,
    by simpa [e, a] using hsections, by simpa [e, a] using hsectionVectors⟩

/-- The uniform chord event inherits the explicit logarithmic-rank failure
charge from the finite-coordinate scheduled `H^10` tail. -/
theorem eventually_measureReal_exactKickPointH10ScheduledChordFailureEvent_le
    {R D K : ℝ} (hR : 2 ≤ R) (hD : 0 < D) (hK : 0 < K)
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let threshold := initializationOuterWeightProjectedEnergyNetThreshold n r
        ((n : ℝ) ^ (-D))
      let μ : Measure (InitializationCoordinate n r → ℝ) :=
        initializationProbabilitySpace n r
      μ.real (exactKickPointH10ScheduledChordFailureEvent n r threshold K target) ≤
        100 * (D + 20) * logarithmicTailTolerance n D +
          2 * ((n : ℝ) ^ D)⁻¹ + logarithmicTailTolerance n D := by
  simpa [exactKickPointH10ScheduledChordFailureEvent] using
    eventually_measureReal_exactKickPointH10ScheduledTail_le
      hR hD hK target htarget

/-- Insert the sharp H10 score cap into the literal first-kick norm identity.
The initialized-chord cap is kept separate so its confidence event can be
charged independently. -/
theorem exactKickPointH10ScheduledChord_postKickUpper_of_not_mem_failureEvent
    {n r : ℕ} (hn : 0 < n) (hr : 25 ≤ r) (threshold K : ℝ)
    (hthreshold : threshold ≤ (n : ℝ) / (2 * (r : ℝ)))
    (hlog : 1 < Real.log (n : ℝ))
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∉ exactKickPointH10ScheduledChordFailureEvent n r threshold K target)
    (hfrequency : ∀ j, |(decodeInitialization z).1.innerFrequency j| ≤ 1)
    (expansion initialUpper : ℝ)
    (hinitial : ∀ k : CompactifiedChordEndpoint,
      ‖hiddenCurveCompactifiedDividedDifferenceEuclideanVector (decodeInitialization z).1
        (decodeInitialization z).2 k.1.1 k.1.2‖ ≤ initialUpper) :
    z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent n r target expansion
      (initialUpper + Real.sqrt (r : ℝ) * |expansion| *
        (3 * (Real.log (n : ℝ)) ^ K)) := by
  apply postFirstKickCompactifiedChordUniformNormUpper_of_initial_and_score
    z target (Nat.ne_of_gt hn) expansion initialUpper _ hfrequency hinitial
  intro k
  have h := (exactKickPointH10ScheduledChord_bounds_of_not_mem_failureEvent
    hn hr threshold K hthreshold hlog target htarget z hz).2.1
    k.1.1 k.1.2 k.2.1 k.2.2
  rwa [exactKickH10FixedFromEnvironment_nonAmplitudeEnvironmentTuple] at h

/-- The sharp actual post-kick upper shell at a logarithmic kick scale.
The displayed ledger charges the existing initialized-envelope and H10
score failures; it is an unconditional initialization-probability estimate. -/
theorem eventually_measureReal_exactKickPointH10_postKickUpper_compl_le
    {R D K p lambda : ℝ} (hR : 2 ≤ R) (hD : 0 < D) (hK : 0 < K)
    (hp : (1 / 2 : ℝ) < p)
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let expansion := (Real.log (n : ℝ)) ^ lambda
      let upper := Real.sqrt (r : ℝ) * (Real.log (n : ℝ)) ^ p +
        Real.sqrt (r : ℝ) * |expansion| * (3 * (Real.log (n : ℝ)) ^ K)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
          n r target expansion upper)ᶜ ≤
        100 * (D + 20) * logarithmicTailTolerance n D +
          2 * ((n : ℝ) ^ D)⁻¹ + 2 * logarithmicTailTolerance n D := by
  have hRpos : 0 < R := by linarith
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_gt_atTop (1 : ℝ))
  filter_upwards [eventually_measureReal_exactKickPointH10ScheduledChordFailureEvent_le
      hR hD hK target htarget,
    eventually_measureReal_initializedCompactifiedChord_norm_bad_le_of_half_lt hRpos hD hp,
    eventually_projectedRowNet_threshold_le_half_div_power_failure R D hRpos hD,
    (tendsto_logarithmicHiddenRank_atTop hRpos).eventually (eventually_ge_atTop 25),
    eventually_gt_atTop (0 : ℕ), hlog] with n htail hinitialTail hthreshold hr hn hlog
  let r := logarithmicHiddenRank R n
  let threshold := initializationOuterWeightProjectedEnergyNetThreshold n r ((n : ℝ) ^ (-D))
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let scoreBad := exactKickPointH10ScheduledChordFailureEvent n r threshold K target
  let initialBad : Set (InitializationCoordinate n r → ℝ) := {z | ∃ k : CompactifiedChordEndpoint,
    Real.sqrt (r : ℝ) * (Real.log (n : ℝ)) ^ p <
      ‖hiddenCurveCompactifiedDividedDifferenceEuclideanVector (decodeInitialization z).1
        (decodeInitialization z).2 k.1.1 k.1.2‖}
  have hsub : (initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target ((Real.log (n : ℝ)) ^ lambda)
      (Real.sqrt (r : ℝ) * (Real.log (n : ℝ)) ^ p + Real.sqrt (r : ℝ) *
        |(Real.log (n : ℝ)) ^ lambda| * (3 * (Real.log (n : ℝ)) ^ K)))ᶜ ⊆
      scoreBad ∪ initialBad := by
    intro z hz
    by_contra hbad
    have hscore : z ∉ scoreBad := fun h ↦ hbad (Or.inl h)
    have hinit : ∀ k : CompactifiedChordEndpoint,
        ‖hiddenCurveCompactifiedDividedDifferenceEuclideanVector (decodeInitialization z).1
          (decodeInitialization z).2 k.1.1 k.1.2‖ ≤
          Real.sqrt (r : ℝ) * (Real.log (n : ℝ)) ^ p := by
      intro k
      apply le_of_not_gt
      exact fun h ↦ hbad (Or.inr ⟨k, h⟩)
    have hgood : z ∈ exactKickUpperAmplitudeMomentGoodSampleEvent n r threshold := by
      by_contra h
      exact hscore (Or.inl h)
    have hfrequency :=
      decodeInitialization_innerFrequency_abs_le_one_of_mem_allInnerFrequencyUnitEvent z
        hgood.2
    exact hz (exactKickPointH10ScheduledChord_postKickUpper_of_not_mem_failureEvent
      hn hr threshold K hthreshold hlog target htarget z hscore hfrequency _ _ hinit)
  calc
    _ ≤ μ.real (scoreBad ∪ initialBad) :=
      measureReal_mono hsub
    _ ≤ μ.real scoreBad + μ.real initialBad := measureReal_union_le _ _
    _ ≤ _ := by linarith

/-- A strict log-exponent gap absorbs any fixed multiplicative constant. -/
theorem eventually_const_mul_log_rpow_le_log_rpow
    (C a b : ℝ) (hab : a < b) :
    ∀ᶠ n : ℕ in atTop, C * (Real.log (n : ℝ)) ^ a ≤ (Real.log (n : ℝ)) ^ b := by
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlarge := ((tendsto_rpow_atTop (sub_pos.mpr hab)).comp hlog).eventually
    (eventually_ge_atTop C)
  filter_upwards [hlarge, hlog.eventually (eventually_gt_atTop (0 : ℝ))]
    with n hlarge hn
  change 0 < Real.log (n : ℝ) at hn
  calc
    C * (Real.log (n : ℝ)) ^ a ≤
        (Real.log (n : ℝ)) ^ (b - a) * (Real.log (n : ℝ)) ^ a :=
      mul_le_mul_of_nonneg_right hlarge (Real.rpow_nonneg hn.le _)
    _ = (Real.log (n : ℝ)) ^ b := by rw [← Real.rpow_add hn]; congr 1; ring

/-- At a strict score-to-shell exponent gap, the actual curve lies below
twice the manuscript shell scale with the same failure ledger. -/
theorem eventually_measureReal_exactKickPointH10_postKickUpper_scaled_compl_le
    {R D K Ksh lambda : ℝ} (hR : 2 ≤ R) (hD : 0 < D) (hK : 0 < K)
    (hgap : K < Ksh) (hdominance : (1 / 2 : ℝ) < lambda + Ksh)
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
          n r target ((Real.log (n : ℝ)) ^ lambda)
          (2 * Real.sqrt (r : ℝ) * (Real.log (n : ℝ)) ^ lambda *
            (Real.log (n : ℝ)) ^ Ksh))ᶜ ≤
        100 * (D + 20) * logarithmicTailTolerance n D +
          2 * ((n : ℝ) ^ D)⁻¹ + 2 * logarithmicTailTolerance n D := by
  let p := ((1 / 2 : ℝ) + lambda + Ksh) / 2
  have hp : (1 / 2 : ℝ) < p := by dsimp [p]; linarith
  have hpupper : p < lambda + Ksh := by dsimp [p]; linarith
  filter_upwards [eventually_measureReal_exactKickPointH10_postKickUpper_compl_le
      hR hD hK hp target htarget,
    eventually_const_mul_log_rpow_le_log_rpow 1 p (lambda + Ksh) hpupper,
    eventually_const_mul_log_rpow_le_log_rpow 3 K Ksh hgap,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_gt_atTop (0 : ℝ))] with n htail hinit hscore hn
  change 0 < Real.log (n : ℝ) at hn
  let r := logarithmicHiddenRank R n
  have hexp : 0 ≤ (Real.log (n : ℝ)) ^ lambda := Real.rpow_nonneg hn.le _
  have hupper : Real.sqrt (r : ℝ) * (Real.log (n : ℝ)) ^ p +
      Real.sqrt (r : ℝ) * |(Real.log (n : ℝ)) ^ lambda| *
        (3 * (Real.log (n : ℝ)) ^ K) ≤
      2 * Real.sqrt (r : ℝ) * (Real.log (n : ℝ)) ^ lambda *
        (Real.log (n : ℝ)) ^ Ksh := by
    rw [abs_of_nonneg hexp]
    have hinit' : (Real.log (n : ℝ)) ^ p ≤
        (Real.log (n : ℝ)) ^ lambda * (Real.log (n : ℝ)) ^ Ksh := by
      simpa only [one_mul, Real.rpow_add hn] using hinit
    nlinarith [mul_le_mul_of_nonneg_left hinit' (Real.sqrt_nonneg (r : ℝ)),
      mul_le_mul_of_nonneg_left hscore (mul_nonneg (Real.sqrt_nonneg (r : ℝ)) hexp)]
  apply (measureReal_mono (s₂ :=
    (initializationPostFirstKickCompactifiedChordUniformNormUpperEvent n r target
      ((Real.log (n : ℝ)) ^ lambda)
      (Real.sqrt (r : ℝ) * (Real.log (n : ℝ)) ^ p +
        Real.sqrt (r : ℝ) * |(Real.log (n : ℝ)) ^ lambda| *
          (3 * (Real.log (n : ℝ)) ^ K)))ᶜ) ?_).trans htail
  intro z hz hsmall
  apply hz
  intro k
  exact (hsmall k).trans hupper

/-- The sharp actual upper shell transfers to the literal exposed strict-high
reference at the manuscript radius, with every failure charge supplied by
the canonical initialization schedule. -/
theorem eventually_measureReal_exactKickPointH10_strictReferenceUpper_compl_le
    {R D K Ksh lambda : ℝ} (hR : 2 ≤ R) (hD : 0 < D) (hK : 0 < K)
    (hgap : K < Ksh) (hdominance : (1 / 2 : ℝ) < lambda + Ksh)
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let W := fullEntryGaussianOuterThreshold n r q
      let M := generalDeltaStrictTailDegree n r (q / 4) 1 (1 / (n : ℝ) ^ 20)
      let tau := renewalScalePositiveStrictCutoff n r M
      let t := initializationOuterWeightProjectedEnergyNetThreshold n r ((n : ℝ) ^ (-D))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        ((initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau) ⁻¹'
          initializationPostKickStrictProjectionUpperReferenceShell target
            ((Real.log (n : ℝ)) ^ lambda) t
            (3 * Real.sqrt (r : ℝ) * (Real.log (n : ℝ)) ^ lambda *
              (Real.log (n : ℝ)) ^ Ksh))ᶜ ≤
        100 * (D + 20) * logarithmicTailTolerance n D +
          2 * ((n : ℝ) ^ D)⁻¹ + 3 * logarithmicTailTolerance n D + (n : ℝ) ^ (-D) := by
  filter_upwards [eventually_measureReal_exactKickPointH10_postKickUpper_scaled_compl_le
      hR hD hK hgap hdominance target htarget,
    eventually_measureReal_strictProjectionUpperReferenceGoodEvent_compl_le hR hD,
    eventually_strictReferenceChordComparison_normalized_le_one target hR hD.le,
    (tendsto_logarithmicHiddenRank_atTop (by linarith : 0 < R)).eventually
      (eventually_ge_atTop 1),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (1 : ℝ)), eventually_gt_atTop (1 : ℕ)]
    with n hactual hgood hcomparison hr hlog hn
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 5)
  let B := fullEntryGaussianTrainableThreshold n r q
  let W := fullEntryGaussianOuterThreshold n r q
  let M := generalDeltaStrictTailDegree n r (q / 4) 1 (1 / (n : ℝ) ^ 20)
  let tau := renewalScalePositiveStrictCutoff n r M
  let H := initializationStrictHighFiniteRankGaussianSourceRadius r M W (q / 4)
  let C := (n : ℝ) ^ (-(1 : ℝ) / 10)
  let t := initializationOuterWeightProjectedEnergyNetThreshold n r ((n : ℝ) ^ (-D))
  let Λ := (Real.log (n : ℝ)) ^ lambda
  let ell := (Real.log (n : ℝ)) ^ Ksh
  let S := Real.sqrt (r : ℝ) * Λ * ell
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have hH0 : 0 ≤ H := by
    dsimp only [H, initializationStrictHighFiniteRankGaussianSourceRadius]
    exact add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by norm_num)
  have hC0 : 0 ≤ C := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hΛ : 0 ≤ Λ := Real.rpow_nonneg (by change 1 ≤ Real.log (n : ℝ) at hlog; linarith) _
  have hell : 1 ≤ ell := Real.one_le_rpow hlog (by linarith : 0 ≤ Ksh)
  have hroot : 1 ≤ Real.sqrt (r : ℝ) := by
    have hrreal : 1 ≤ (r : ℝ) := by exact_mod_cast hr
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hrreal
  have hS : |Λ| ≤ S := by
    rw [abs_of_nonneg hΛ]
    dsimp [S]
    nlinarith [mul_nonneg (by linarith : 0 ≤ Real.sqrt (r : ℝ) - 1) hΛ,
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg (r : ℝ)) hΛ) (by linarith : 0 ≤ ell - 1)]
  have herror : (r : ℝ) * |Λ| *
      (C * (B + target.coefficientSum + 2 * H + C)) ≤ S := by
    calc
      _ = |Λ| * ((r : ℝ) * C * (B + target.coefficientSum + 2 * H + C)) := by ring
      _ ≤ |Λ| := by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hcomparison (abs_nonneg Λ)
      _ ≤ S := hS
  have htransfer := measureReal_strictProjectionUpperReferenceShell_compl_le_of_chordUpper
    (n := n) (r := r) (M := M) (B := B) (A := B) (W := W) (entryH := B) (tau := tau)
    (highRadius := H) (complementRadius := C) (rowThreshold := t)
    (actualUpper := 2 * S) (upper := 3 * S) target (by omega) Λ hB0 hH0 hC0
    (by have := abs_nonneg Λ; linarith [hS]) (by linarith [herror])
  have htransfer' :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        ((initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau) ⁻¹'
          initializationPostKickStrictProjectionUpperReferenceShell target Λ t
            (3 * Real.sqrt (r : ℝ) * Λ * ell))ᶜ ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostKickStrictProjectionUpperReferenceGoodEvent
          n r M B B W B tau H C t)ᶜ +
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostFirstKickCompactifiedChordUniformNormUpperEvent n r target Λ
          (2 * Real.sqrt (r : ℝ) * Λ * ell))ᶜ := by
    simpa only [S, mul_assoc] using htransfer
  exact htransfer'.trans ((add_le_add hgood hactual).trans_eq (by ring))

/-- The calibrated finite-net reference shell has the same sharp H10 chord
charge and one extra finite-net row charge. No fourfold row-scale premise
is needed to use this shell's readable local trace. -/
theorem eventually_measureReal_exactKickPointH10_finiteNetReferenceUpper_compl_le
    {R D K Ksh lambda : ℝ} (hR : 2 ≤ R) (hD : 0 < D) (hK : 0 < K)
    (hgap : K < Ksh) (hdominance : (1 / 2 : ℝ) < lambda + Ksh)
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let M := generalDeltaStrictTailDegree n r (q / 4) 1 (1 / (n : ℝ) ^ 20)
      let tau := renewalScalePositiveStrictCutoff n r M
      let t := initializationOuterWeightProjectedEnergyNetThreshold n r ((n : ℝ) ^ (-D))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        ((initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau) ⁻¹'
          initializationPostKickFiniteNetUpperReferenceShell target
            ((Real.log (n : ℝ)) ^ lambda) t
            (3 * Real.sqrt (r : ℝ) * (Real.log (n : ℝ)) ^ lambda *
              (Real.log (n : ℝ)) ^ Ksh))ᶜ ≤
        (100 * (D + 20) * logarithmicTailTolerance n D +
          2 * ((n : ℝ) ^ D)⁻¹ + 3 * logarithmicTailTolerance n D + (n : ℝ) ^ (-D)) +
            (n : ℝ) ^ (-D) := by
  have hupper := eventually_measureReal_exactKickPointH10_strictReferenceUpper_compl_le
    hR hD hK hgap hdominance target htarget
  have hrank := (tendsto_logarithmicHiddenRank_atTop
    (by linarith : 0 < R)).eventually (eventually_gt_atTop 0)
  filter_upwards [hupper, hrank, eventually_gt_atTop (0 : ℕ)] with n hupper hr hn
  dsimp only at hupper ⊢
  have hrow := initializationOuterWeightProjectedEnergy_finiteNetBadEvent_measureReal_le
    n (logarithmicHiddenRank R n) hr
    (Real.rpow_pos_of_pos (by exact_mod_cast hn : 0 < (n : ℝ)) (-D))
  exact (measureReal_finiteNetUpperReferenceShell_compl_le_oldShell_add_net
    target ((Real.log (n : ℝ)) ^ lambda) _ _ _).trans (add_le_add hupper hrow)

#print axioms eventually_measureReal_exactKickPointH10_finiteNetReferenceUpper_compl_le

/-- The actual lower-shell probability ledger accepts any nonnegative
margin below the literal kick-scaled score floor minus the initialized
chord envelope. No weakening to a fixed logarithmic floor is required. -/
theorem eventually_measureReal_actualPostKickChordLower_compl_le_of_margin
    {R D lambda : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D)
    (target : RealTrigPolynomial) (margin : ℕ → ℝ)
    (hmargin : ∀ᶠ n : ℕ in atTop, 0 ≤ margin n ∧
      margin n ≤ (Real.log (n : ℝ)) ^ (lambda - ((D + 1) / 3 + 3 / 8)) / 40 -
        Real.log (n : ℝ)) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent n r target
          ((Real.log (n : ℝ)) ^ lambda)
          ((r : ℝ) * (margin n) ^ 2))ᶜ ≤
        10 * logarithmicTailTolerance n (D + 1) := by
  obtain ⟨_, _, _, _, hscoreTail⟩ :=
    exists_eventually_compactifiedExactScoreEndpointSmallEvent_le_paperKickSlackRadius
      hR (by linarith : 0 ≤ D + 1) target
  have hinitialTail := eventually_measureReal_initializedCompactifiedChord_norm_bad_le_of_half_lt
    (R := R) (D := D + 1) (p := 1) (by linarith) (by linarith) (by norm_num)
  let a : ℝ := (D + 1) / 3 + 3 / 8
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (1 : ℝ))
  filter_upwards [hscoreTail, hinitialTail, hmargin, hlog, eventually_gt_atTop (1 : ℕ)]
    with n hscoreTail hinitialTail hmargin hlog hn
  change 1 ≤ Real.log (n : ℝ) at hlog
  let r := logarithmicHiddenRank R n
  let ell := Real.log (n : ℝ)
  let expansion := ell ^ lambda
  let u := logarithmicTailTolerance n a / 40
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let scoreBad := compactifiedExactScoreEndpointSmallEvent (n := n) (r := r) target u
  let initialBad : Set (InitializationCoordinate n r → ℝ) := {z | ∃ k : CompactifiedChordEndpoint,
    Real.sqrt (r : ℝ) * ell <
      ‖hiddenCurveCompactifiedDividedDifferenceEuclideanVector (decodeInitialization z).1
        (decodeInitialization z).2 k.1.1 k.1.2‖}
  let frequencyBad := (allInnerFrequencyUnitEvent n r)ᶜ
  have hell : 0 < ell := by dsimp [ell]; linarith
  have hexpansion : 0 ≤ expansion := Real.rpow_nonneg hell.le _
  have hproduct : |expansion| * u = ell ^ (lambda - a) / 40 := by
    dsimp only [expansion, u, logarithmicTailTolerance]
    rw [abs_of_nonneg hexpansion, ← mul_div_assoc, ← Real.rpow_add hell]
    congr 1
  have hscalar : margin n ≤ |expansion| * u - ell := by
    rw [hproduct]
    simpa only [ell, a] using hmargin.2
  have hsub : (initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent n r target
      expansion ((r : ℝ) * (margin n) ^ 2))ᶜ ⊆
      (frequencyBad ∪ scoreBad) ∪ initialBad := by
    intro z hz
    by_contra hbad
    have hfrequency := decodeInitialization_innerFrequency_abs_le_one_of_mem_allInnerFrequencyUnitEvent
      z (show z ∈ allInnerFrequencyUnitEvent n r from
        not_not.mp fun h ↦ hbad (Or.inl (Or.inl h)))
    have hinitial : ∀ k : CompactifiedChordEndpoint,
        ‖hiddenCurveCompactifiedDividedDifferenceEuclideanVector (decodeInitialization z).1
          (decodeInitialization z).2 k.1.1 k.1.2‖ ≤ Real.sqrt (r : ℝ) * ell :=
      fun k ↦ le_of_not_gt fun hk ↦ hbad (Or.inr ⟨k, hk⟩)
    have hscore : ∀ k : CompactifiedChordEndpoint, u ≤
        ‖initialHiddenKickCompactifiedChordScoreEuclideanVector
          (nonAmplitudeEnvironmentTuple n r z) target.eval
          (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
          k.1.1 k.1.2‖ :=
      fun k ↦ (lt_of_not_ge fun hk ↦ hbad (Or.inl (Or.inr ⟨k, hk⟩))).le
    have hscaled := mul_le_mul_of_nonneg_left hscalar (Real.sqrt_nonneg (r : ℝ))
    have hnormMargin : Real.sqrt (r : ℝ) * margin n ≤
        Real.sqrt (r : ℝ) * |expansion| * u - Real.sqrt (r : ℝ) * ell := by
      nlinarith [hscaled]
    have hchordMargin : 0 ≤ Real.sqrt (r : ℝ) * |expansion| * u -
        Real.sqrt (r : ℝ) * ell :=
      (mul_nonneg (Real.sqrt_nonneg _) hmargin.1).trans hnormMargin
    have hgood := postFirstKickCompactifiedChordUniformEnergyLower_of_initial_and_score
      z target (by omega : n ≠ 0) expansion (Real.sqrt (r : ℝ) * ell) u
        hfrequency hinitial hscore hchordMargin
    apply hz
    intro k
    have hsq := (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) hmargin.1)
      hchordMargin).2 hnormMargin
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg r)] at hsq
    exact hsq.trans (hgood k)
  have hfrequencyTail : μ.real frequencyBad = 0 := by
    have hzero : μ frequencyBad = 0 := ae_iff.mp (ae_mem_allInnerFrequencyUnitEvent n r)
    simp only [measureReal_def, hzero, ENNReal.toReal_zero]
  have hscoreTail' : μ.real scoreBad ≤ 9 * logarithmicTailTolerance n (D + 1) := by
    have htail : μ scoreBad ≤ ENNReal.ofReal (9 * logarithmicTailTolerance n (D + 1)) := by
      simpa only [μ, scoreBad, r, u, a] using hscoreTail
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top htail).trans_eq
      (ENNReal.toReal_ofReal (by positivity [logarithmicTailTolerance_pos hn (D + 1)]))
  have hinitialTail' : μ.real initialBad ≤ logarithmicTailTolerance n (D + 1) := by
    simpa only [μ, initialBad, r, ell, Real.rpow_one] using hinitialTail
  exact (measureReal_mono hsub).trans
    (((measureReal_union_le _ _).trans
      (add_le_add (measureReal_union_le _ _) le_rfl)).trans (by
        rw [hfrequencyTail]
        linarith))

#print axioms eventually_measureReal_actualPostKickChordLower_compl_le_of_margin

/-- The existing paper-scale continuum score tail and sharp initialized-chord
envelope give the actual post-kick lower shell, without an entrywise weight
loss. The only kick restriction is a strict logarithmic exponent gap. -/
theorem eventually_measureReal_actualPostKickChordLower_compl_le
    {R D lambda : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D)
    (hlambda : (D + 1) / 3 + 3 / 8 + 2 < lambda) (target : RealTrigPolynomial) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent n r target
          ((Real.log (n : ℝ)) ^ lambda)
          ((r : ℝ) * ((Real.log (n : ℝ)) ^ 2 / 4) ^ 2))ᶜ ≤
        10 * logarithmicTailTolerance n (D + 1) := by
  apply eventually_measureReal_actualPostKickChordLower_compl_le_of_margin hR hD target
    (fun n ↦ (Real.log (n : ℝ)) ^ 2 / 4)
  let a : ℝ := (D + 1) / 3 + 3 / 8
  have hscale := eventually_const_mul_log_rpow_le_log_rpow 80 2 (lambda - a)
    (by dsimp [a]; linarith)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (1 : ℝ))
  filter_upwards [hscale, hlog] with n hscale hell
  change 1 ≤ Real.log (n : ℝ) at hell
  refine ⟨by positivity, ?_⟩
  have hscale' : 80 * (Real.log (n : ℝ)) ^ (2 : ℕ) ≤
      (Real.log (n : ℝ)) ^ (lambda - a) := by
    simpa only [Real.rpow_two] using hscale
  have hellSq : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ (2 : ℕ) := by nlinarith
  dsimp only [a] at hscale'
  nlinarith only [hscale', hellSq, sq_nonneg (Real.log (n : ℝ))]

#print axioms eventually_measureReal_actualPostKickChordLower_compl_le

/-- The existing actual-score probability ledger supplies the normalized
kick-scaled chord floor used by the sharp physical parametrix. -/
theorem eventually_measureReal_actualPostKickChordLower_normalizedShell_compl_le
    {R D K lambda : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D)
    (hK : (D + 1) / 3 + 3 / 8 < 2 * K)
    (hlambda : (D + 1) / 3 + 3 / 8 + 1 < lambda)
    (target : RealTrigPolynomial) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let ell := Real.log (n : ℝ)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent n r target
          (ell ^ lambda)
          ((r : ℝ) * (ell ^ lambda) ^ 2 / (9 * (ell ^ (2 * K)) ^ 2)))ᶜ ≤
        10 * logarithmicTailTolerance n (D + 1) := by
  let a : ℝ := (D + 1) / 3 + 3 / 8
  have htargetMargin := eventually_const_mul_log_rpow_le_log_rpow
    (80 / 3) (lambda - 2 * K) (lambda - a) (by dsimp only [a]; linarith)
  have hinitialMargin := eventually_const_mul_log_rpow_le_log_rpow
    80 1 (lambda - a) (by dsimp only [a]; linarith)
  have hmargin : ∀ᶠ n : ℕ in atTop,
      0 ≤ (Real.log (n : ℝ)) ^ (lambda - 2 * K) / 3 ∧
      (Real.log (n : ℝ)) ^ (lambda - 2 * K) / 3 ≤
        (Real.log (n : ℝ)) ^ (lambda - ((D + 1) / 3 + 3 / 8)) / 40 -
          Real.log (n : ℝ) := by
    filter_upwards [htargetMargin, hinitialMargin] with n ht hi
    refine ⟨by positivity, ?_⟩
    simp only [Real.rpow_one] at hi
    dsimp only [a] at ht hi
    nlinarith only [ht, hi]
  have hprob := eventually_measureReal_actualPostKickChordLower_compl_le_of_margin
    hR hD target (fun n ↦ (Real.log (n : ℝ)) ^ (lambda - 2 * K) / 3) hmargin
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_gt_atTop (0 : ℝ))
  filter_upwards [hprob, hlog] with n hn hell
  change 0 < Real.log (n : ℝ) at hell
  have hfloor : (logarithmicHiddenRank R n : ℝ) *
      ((Real.log (n : ℝ)) ^ (lambda - 2 * K) / 3) ^ 2 =
        (logarithmicHiddenRank R n : ℝ) * ((Real.log (n : ℝ)) ^ lambda) ^ 2 /
          (9 * ((Real.log (n : ℝ)) ^ (2 * K)) ^ 2) := by
    rw [Real.rpow_sub hell]
    ring
  dsimp only at hn ⊢
  simpa only [hfloor] using hn

#print axioms eventually_measureReal_actualPostKickChordLower_normalizedShell_compl_le

/-- The previously proved actual upper shell covers the exact normalized
parametrix upper bound; only event monotonicity is needed. -/
theorem eventually_measureReal_actualPostKickChordUpper_normalizedShell_compl_le
    {R D K lambda : ℝ} (hR : 2 ≤ R) (hD : 0 < D) (hK : 0 < K)
    (hdominance : (1 / 2 : ℝ) < lambda + 2 * K)
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let ell := Real.log (n : ℝ)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostFirstKickCompactifiedChordUniformNormUpperEvent n r target
          (ell ^ lambda) (3 * Real.sqrt (r : ℝ) * ell ^ lambda * ell ^ (2 * K)))ᶜ ≤
        100 * (D + 20) * logarithmicTailTolerance n D +
          2 * ((n : ℝ) ^ D)⁻¹ + 2 * logarithmicTailTolerance n D := by
  have hprob := eventually_measureReal_exactKickPointH10_postKickUpper_scaled_compl_le
    hR hD hK (by linarith : K < 2 * K) hdominance target htarget
  filter_upwards [hprob] with n hn
  let r := logarithmicHiddenRank R n
  let ell := Real.log (n : ℝ)
  have hupper : 2 * Real.sqrt (r : ℝ) * ell ^ lambda * ell ^ (2 * K) ≤
      3 * Real.sqrt (r : ℝ) * ell ^ lambda * ell ^ (2 * K) := by
    have hell : 0 ≤ ell := Real.log_natCast_nonneg n
    have hp : 0 ≤ Real.sqrt (r : ℝ) * ell ^ lambda * ell ^ (2 * K) := by positivity
    nlinarith only [hp]
  have hsub :
      (initializationPostFirstKickCompactifiedChordUniformNormUpperEvent n r target
        (ell ^ lambda) (3 * Real.sqrt (r : ℝ) * ell ^ lambda * ell ^ (2 * K)))ᶜ ⊆
      (initializationPostFirstKickCompactifiedChordUniformNormUpperEvent n r target
        (ell ^ lambda) (2 * Real.sqrt (r : ℝ) * ell ^ lambda * ell ^ (2 * K)))ᶜ := by
    intro z hz hsmall
    apply hz
    intro k
    exact (hsmall k).trans hupper
  exact (measureReal_mono hsub).trans hn

#print axioms eventually_measureReal_actualPostKickChordUpper_normalizedShell_compl_le

/-- The actual lower chord shell survives the canonical strict-high
projection. Only the already proved source-tail ledger is added. -/
theorem eventually_measureReal_frozenPostKickChordLower_compl_le
    {R D lambda : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D)
    (hlambda : (D + 1) / 3 + 3 / 8 + 2 < lambda) (target : RealTrigPolynomial) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let M := generalDeltaStrictTailDegree n r (q / 4) 1 (1 / (n : ℝ) ^ 20)
      let tau := renewalScalePositiveStrictCutoff n r M
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        {z | initializationPostFirstKickStrictFrozenHighSample
          (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).1
          (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2 ∉
            initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent n r target
              ((Real.log (n : ℝ)) ^ lambda)
              ((r : ℝ) * ((Real.log (n : ℝ)) ^ 2 / 8) ^ 2)} ≤
        10 * logarithmicTailTolerance n (D + 1) +
          (3 * q + (4 / 3 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 20)) := by
  have hlower := eventually_measureReal_actualPostKickChordLower_compl_le hR hD hlambda target
  have hsource := eventually_measure_strictReferenceSourceGood_compl_le_canonicalLedger hR hD
  have herror := eventually_positiveCutoff_projectionChordError_le_one_of_highRadiusCap
    target R lambda (D + 5) (by linarith)
  have hhigh := eventually_positiveStrictLocalizedHighSourceRadius_le_fortiethPower hR hD
  have hrank := (tendsto_logarithmicHiddenRank_atTop (by linarith : 0 < R)).eventually
    (eventually_ge_atTop 1)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (4 : ℝ))
  filter_upwards [hlower, hsource, herror, hhigh, hrank, hlog, eventually_gt_atTop (1 : ℕ)]
    with n hlower hsource herror hhigh hrank hlog hn
  dsimp only at hlower hsource herror hhigh ⊢
  change 4 ≤ Real.log (n : ℝ) at hlog
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 5)
  let B := fullEntryGaussianTrainableThreshold n r q
  let W := fullEntryGaussianOuterThreshold n r q
  let M := generalDeltaStrictTailDegree n r (q / 4) 1 (1 / (n : ℝ) ^ 20)
  let tau := renewalScalePositiveStrictCutoff n r M
  let H := initializationStrictHighFiniteRankGaussianSourceRadius r M W (q / 4)
  let C := (n : ℝ) ^ (-(1 : ℝ) / 10)
  let ell := Real.log (n : ℝ)
  let expansion := ell ^ lambda
  let sourceGood := initializationPostKickStrictProjectionChordDistanceGoodEvent
    n r M B B W B tau H C
  let lowerGood := initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
    n r target expansion ((r : ℝ) * (ell ^ 2 / 4) ^ 2)
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have hH : 0 ≤ H := by
    dsimp [H, initializationStrictHighFiniteRankGaussianSourceRadius]
    exact add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by norm_num)
  have hC : 0 ≤ C := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have herror' : (r : ℝ) * |expansion| *
      (C * (B + target.coefficientSum + 2 * H + C)) ≤ 1 := herror H hH hhigh
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast hrank
  have hroot : 1 ≤ Real.sqrt (r : ℝ) := by simpa using Real.sqrt_le_sqrt hr
  have hmargin : Real.sqrt ((r : ℝ) * (ell ^ 2 / 8) ^ 2) + 1 ≤
      Real.sqrt ((r : ℝ) * (ell ^ 2 / 4) ^ 2) := by
    rw [Real.sqrt_mul (Nat.cast_nonneg r), Real.sqrt_mul (Nat.cast_nonneg r),
      Real.sqrt_sq (by positivity : 0 ≤ ell ^ 2 / 8),
      Real.sqrt_sq (by positivity : 0 ≤ ell ^ 2 / 4)]
    have hmul := mul_le_mul_of_nonneg_right hroot (sq_nonneg ell)
    have hell : 4 ≤ ell := hlog
    nlinarith
  have hsub : {z | initializationPostFirstKickStrictFrozenHighSample
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).1
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2 ∉
        initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent n r target
          expansion ((r : ℝ) * (ell ^ 2 / 8) ^ 2)} ⊆ sourceGoodᶜ ∪ lowerGoodᶜ := by
    intro z hz
    by_cases hs : z ∈ sourceGood
    · right
      intro hl
      apply hz
      apply strictProjectedFrozenSample_mem_compactifiedChordLower_of_original_of_chordDistance
        target expansion tau (by positivity) (by positivity) hmargin hl
      intro k
      exact (norm_postFirstKickCompactifiedChord_sub_actualStrictFrozenHigh_le_of_mem_distanceGoodEvent
        target (by omega : n ≠ 0) expansion (Real.sqrt_nonneg _) hH hC hs k.1.1 k.1.2).trans
          herror'
    · exact Or.inl hs
  have hsource' : μ.real sourceGoodᶜ ≤
      3 * q + (4 / 3 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 20) := by
    have htail : μ sourceGoodᶜ ≤ ENNReal.ofReal
        (3 * q + (4 / 3 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 20)) := by
      simpa only [μ, sourceGood, initializationPostKickStrictProjectionChordDistanceGoodEvent,
        r, q, B, W, M, tau, H, C] using hsource
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top htail).trans_eq
      (ENNReal.toReal_ofReal (by
        have := (logarithmicTailTolerance_pos hn (D + 5)).le
        dsimp [q]
        positivity))
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    (by have hl : μ.real lowerGoodᶜ ≤ 10 * logarithmicTailTolerance n (D + 1) := hlower
        linarith))

#print axioms eventually_measureReal_frozenPostKickChordLower_compl_le

/-- The projection-robust finite analytic net supplies inverse-square-log
empirical covariance accuracy for the same canonical frozen reference.
Adaptive selection is covered before taking the finite-net probability. -/
theorem eventually_measureReal_frozenReferenceCovarianceComparison_bad_le
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D)
    (target : RealTrigPolynomial) (Dnet : ℕ) (lambda : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let M := generalDeltaStrictTailDegree n r (q / 4) 1 (1 / (n : ℝ) ^ 20)
      let tau := renewalScalePositiveStrictCutoff n r M
      ∀ hr : r ≠ 0,
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        {z | let eh := initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z
          logarithmicTailTolerance n 2 / 128 <
            ‖finiteSourceFeatureCovariance
                (initializationPostFirstKickStrictReferenceCandidateFeatureMap target
                  (etaKick n r ((Real.log (n : ℝ)) ^ lambda)) eh.1 eh.2) -
              postKickPopulationGaussianCovarianceOperator hr
                (initializationPostFirstKickHiddenCurveContinuousMap target
                  ((Real.log (n : ℝ)) ^ lambda)
                  (initializationPostFirstKickStrictFrozenHighSample eh.1 eh.2))‖} ≤
        q + Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 5) / 4)) := by
  let expansion : ℕ → ℝ := fun n ↦ (Real.log (n : ℝ)) ^ lambda
  have hexpansion : ∀ᶠ n : ℕ in atTop, |expansion n| ≤ (n : ℝ) := by
    have hsmall := (isLittleO_log_rpow_rpow_atTop lambda
      (by norm_num : (0 : ℝ) < 1)).comp_tendsto tendsto_natCast_atTop_atTop
    filter_upwards [hsmall.eventuallyLE, eventually_gt_atTop (0 : ℕ)] with n hsmall hn
    simpa only [expansion, Function.comp_apply, Real.norm_eq_abs, Real.rpow_one,
      abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n : ℝ))] using hsmall
  have hfine := eventually_postKickProjectedAmplitudeFineNet_failure_and_operatorError
    target Dnet (R := R) (Dtail := D + 5) (by linarith) (by linarith) expansion hexpansion
  have haccuracy := eventually_postKickProjectedAmplitudeFineNetOperatorError_le_inverseLogSqShare
    target Dnet (R := R) (Dtail := D + 5) (by linarith) expansion hexpansion
  have hfull := eventually_fullEntryGaussianFailureBudget_sharedQuantile_logarithmicRank_le
    (R := R) (D := D + 5) (by linarith) (by linarith)
  filter_upwards [hfine, haccuracy, hfull, eventually_ge_atTop (2 : ℕ)]
    with n hfine haccuracy hfull hn
  dsimp only at hfine haccuracy hfull ⊢
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 5)
  let B := fullEntryGaussianTrainableThreshold n r q
  let W := fullEntryGaussianOuterThreshold n r q
  let Aproj := Real.sqrt (n : ℝ) * B + 1
  let d := analyticCurveNetTaylorDegree (41 + Dnet) n
  let L := analyticCurveNetPolynomialGridParameter 40 n
  let N := n ^ 25 - 1
  let step := postKickMixedAnalyticCurveCanonicalStep target n r L B Aproj W B (expansion n)
  let epsilon := postKickMixedRenewalHoeffdingAccuracy n
  let M := generalDeltaStrictTailDegree n r (q / 4) 1 (1 / (n : ℝ) ^ 20)
  let tau := renewalScalePositiveStrictCutoff n r M
  let good := initializationPostKickStrictProjectionAnalyticKernelGoodEvent
    n r d L N M target B B Aproj W B step epsilon (expansion n) tau
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  intro hr
  have hn0 : n ≠ 0 := by omega
  have hN : 0 < N := by
    have hp : 1 < n ^ 25 := Nat.one_lt_pow (by omega) (by omega)
    dsimp [N]
    omega
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have hAproj : 0 ≤ Aproj := by dsimp [Aproj]; positivity
  have hL : 0 < L := analyticCurveNetPolynomialGridParameter_pos (by norm_num) hn
  have hstep : 0 < step := postKickMixedAnalyticCurveCanonicalStep_pos
    target hB hAproj hW hB hL
  have hreach := postKickMixedAnalyticCurve_newRadius_le_canonicalStep_mul
    target (n := n) (r := r) (L := L) (B := B) (A := Aproj) (W := W) (H := B)
    (expansion := expansion n) hL
  have hentry : μ.real (fullEntryEvent n r B B W B)ᶜ ≤ q := by
    have htail := (measure_fullEntryEvent_compl_le_gaussianBudget n r B B W B hB hB hW hB).trans
      (ENNReal.ofReal_le_ofReal hfull)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top htail).trans_eq
      (ENNReal.toReal_ofReal (logarithmicTailTolerance_pos (by omega) (D + 5)).le)
  have hsub : {z | let eh := initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z
      logarithmicTailTolerance n 2 / 128 <
        ‖finiteSourceFeatureCovariance
            (initializationPostFirstKickStrictReferenceCandidateFeatureMap target
              (etaKick n r (expansion n)) eh.1 eh.2) -
          postKickPopulationGaussianCovarianceOperator hr
            (initializationPostFirstKickHiddenCurveContinuousMap target (expansion n)
              (initializationPostFirstKickStrictFrozenHighSample eh.1 eh.2))‖} ⊆ goodᶜ := by
    intro z hz hg
    have hcomparison :=
      norm_finiteSourceFeatureCovariance_actualStrictReference_sub_population_le_of_projectionRobustEvent
        hn0 hr hN target (expansion n) hB hB hAproj hW hB hstep
        (Real.rpow_nonneg (Nat.cast_nonneg n) _) (by dsimp [Aproj]; linarith) hreach hg
    exact not_lt_of_ge (hcomparison.trans haccuracy) hz
  calc
    _ ≤ μ.real goodᶜ := measureReal_mono hsub
    _ ≤ q + Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 5) / 4)) := by
      dsimp only [good, initializationPostKickStrictProjectionAnalyticKernelGoodEvent,
        initializationPostKickAnalyticCurveNetGoodEvent]
      rw [compl_inter, compl_compl]
      exact (measureReal_union_le _ _).trans (add_le_add hentry hfine.1)

#print axioms eventually_measureReal_frozenReferenceCovarianceComparison_bad_le

/-- The literal frozen covariance has a shrinking operator norm with the
complete unconditional chord/source/net failure ledger. -/
theorem eventually_measureReal_frozenReferenceCovarianceNorm_bad_le
    {R D lambda : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D)
    (hlambda : (D + 1) / 3 + 3 / 8 + 2 < lambda)
    (target : RealTrigPolynomial) (Dnet : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let M := generalDeltaStrictTailDegree n r (q / 4) 1 (1 / (n : ℝ) ^ 20)
      let tau := renewalScalePositiveStrictCutoff n r M
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        {z | let eh := initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z
          (2 * Real.sqrt (6 * Real.pi) + 1) * logarithmicTailTolerance n 2 <
            ‖finiteSourceFeatureCovariance
              (initializationPostFirstKickStrictReferenceCandidateFeatureMap target
                (etaKick n r ((Real.log (n : ℝ)) ^ lambda)) eh.1 eh.2)‖} ≤
        10 * logarithmicTailTolerance n (D + 1) + 4 * q +
          (4 / 3 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 20) +
          Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 5) / 4)) := by
  have hlower := eventually_measureReal_frozenPostKickChordLower_compl_le hR hD hlambda target
  have hcomparison := eventually_measureReal_frozenReferenceCovarianceComparison_bad_le
    hR hD target Dnet lambda
  have hrank := (tendsto_logarithmicHiddenRank_atTop (by linarith : 0 < R)).eventually
    (eventually_gt_atTop 0)
  filter_upwards [hlower, hcomparison, hrank, eventually_gt_atTop (1 : ℕ)]
    with n hlower hcomparison hrank hn
  dsimp only at hlower hcomparison ⊢
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 5)
  let M := generalDeltaStrictTailDegree n r (q / 4) 1 (1 / (n : ℝ) ^ 20)
  let tau := renewalScalePositiveStrictCutoff n r M
  let expansion := (Real.log (n : ℝ)) ^ lambda
  let eh := initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau
  let lower := (r : ℝ) * ((Real.log (n : ℝ)) ^ 2 / 8) ^ 2
  let T := fun z ↦ finiteSourceFeatureCovariance
    (initializationPostFirstKickStrictReferenceCandidateFeatureMap target
      (etaKick n r expansion) (eh z).1 (eh z).2)
  have hr : r ≠ 0 := by dsimp [r]; omega
  let P := fun z ↦ postKickPopulationGaussianCovarianceOperator hr
    (initializationPostFirstKickHiddenCurveContinuousMap target expansion
      (initializationPostFirstKickStrictFrozenHighSample (eh z).1 (eh z).2))
  let lowerBad := {z | initializationPostFirstKickStrictFrozenHighSample (eh z).1 (eh z).2 ∉
    initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent n r target expansion lower}
  let comparisonBad := {z | logarithmicTailTolerance n 2 / 128 < ‖T z - P z‖}
  have hlowerPos : 0 < lower := by
    have : 0 < (r : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr)
    have : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    dsimp [lower]
    positivity
  have hsub : {z | (2 * Real.sqrt (6 * Real.pi) + 1) * logarithmicTailTolerance n 2 <
      ‖T z‖} ⊆ lowerBad ∪ comparisonBad := by
    intro z hz
    change (2 * Real.sqrt (6 * Real.pi) + 1) * logarithmicTailTolerance n 2 < ‖T z‖ at hz
    by_cases hl : z ∈ lowerBad
    · exact Or.inl hl
    · right
      by_contra hc
      have hP : ‖P z‖ ≤ postKickPopulationGaussianLocalizedSchurBound r lower :=
        norm_postKickPopulationGaussianCovarianceOperator_le_localizedSchur hr hlowerPos
          (not_not.mp hl)
      rw [show lower = (r : ℝ) * ((Real.log (n : ℝ)) ^ 2 / 8) ^ 2 by rfl,
        postKickPopulationGaussianLocalizedSchurBound_frozenLogChord hn hr] at hP
      have hC : ‖T z - P z‖ ≤ logarithmicTailTolerance n 2 / 128 := le_of_not_gt hc
      have hnorm : ‖T z‖ ≤ ‖T z - P z‖ + ‖P z‖ := norm_le_norm_sub_add _ _
      have hq := (logarithmicTailTolerance_pos hn 2).le
      linarith
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by
    have hl := hlower
    have hc := hcomparison hr
    change (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real lowerBad ≤ _ at hl
    change (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real comparisonBad ≤ _ at hc
    linarith))

#print axioms eventually_measureReal_frozenReferenceCovarianceNorm_bad_le

end

end MMNNTrain
