import MMNNTrain.Paper.ExactKickPointH10ChordTail
import MMNNTrain.Paper.ExactKickUpperMomentLogTail

/-!
## Mathematical correspondence

Role: Paper-specific moment, environment, or chord proof step.
Mathematical content: Coordinate moment bounds give a finite-union H10 failure estimate and then a
compactified-chord failure estimate.
Lean entry: `measure_iUnion_exactKickChord_abs_gt_scaled_logpow_le_of_H10Moments`.
Manuscript references (secondary): `lem: exact kick upper`.
A supporting module is not by itself a proof of the full referenced paper statement.
-/

/-!
# Coordinate union adapter for the exact point-score `H^10` chord bound

The deterministic chord estimate reduces every hidden-coordinate chord to
three times its point-score `H^10` norm. The probabilistic adapter applies
the existing scalar Markov schedule coordinatewise and unions over the
finite hidden row. Its hypotheses explicitly require each coordinate's
`r^(-1/2)`-scale moment; the aggregate row moment does not establish this.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The normalized interval `H^10` norm of one actual point-score coordinate. -/
def exactKickPointScoreH10Coordinate
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (a : Fin n → ℝ) (fixed : FixedParameters n r) (i : Fin r)
    (htarget : Continuous target) (hn : 0 < n)
    (hfrequency : ∀ k, |fixed.innerFrequency k| ≤ 1) : ℝ :=
  normalizedIntervalH10Norm
    (fun u ↦ initialHiddenKickPointScore e target a fixed u i)
    (contDiff_initialHiddenKickPointScore_ten
      e target a fixed i htarget hn hfrequency)

/-- Three times the point-score `H^10` norm, the deterministic envelope for
the corresponding compactified chord coordinate. -/
def exactKickPointScoreH10ChordEnvelope
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (a : Fin n → ℝ) (fixed : FixedParameters n r) (i : Fin r)
    (htarget : Continuous target) (hn : 0 < n)
    (hfrequency : ∀ k, |fixed.innerFrequency k| ≤ 1) : ℝ :=
  3 * exactKickPointScoreH10Coordinate e target a fixed i htarget hn hfrequency

/-- The preceding deterministic envelope evaluated at the initialization
amplitude vector. -/
def exactKickPointScoreH10ChordEnvelopeAtInitialization
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (fixed : FixedParameters n r) (htarget : Continuous target) (hn : 0 < n)
    (hfrequency : ∀ k, |fixed.innerFrequency k| ≤ 1) (i : Fin r)
    (z : InitializationCoordinate n r → ℝ) : ℝ :=
  exactKickPointScoreH10ChordEnvelope e target
    (initializationOutputAmplitudeVector n r z) fixed i htarget hn hfrequency

/-- The exact compactified chord coordinate is bounded by its point-score
`H^10` envelope at every pair of chart points. -/
theorem abs_initialHiddenKickCompactifiedChordScore_le_exactKickPointScoreH10ChordEnvelope
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (a : Fin n → ℝ) (fixed : FixedParameters n r) (i : Fin r)
    (htarget : Continuous target) (hn : 0 < n)
    (hfrequency : ∀ k, |fixed.innerFrequency k| ≤ 1)
    {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1) :
    |initialHiddenKickCompactifiedChordScore e target a fixed x y i| ≤
      exactKickPointScoreH10ChordEnvelope e target a fixed i htarget hn hfrequency := by
  simpa [exactKickPointScoreH10ChordEnvelope, exactKickPointScoreH10Coordinate] using
    abs_initialHiddenKickCompactifiedChordScore_le_three_mul_H10
      e target a fixed i htarget hn hfrequency hx hy

/-- Coordinatewise Markov followed by a finite union. This adapter does not
derive the coordinate moments: each one is an explicit premise at scale
`R / sqrt r`. -/
theorem measure_iUnion_exactKickCoordinate_abs_gt_scaled_logpow_le_of_moment
    {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι]
    (μ : Measure Ω) (f : ι → Ω → ℝ)
    (n r : ℕ) (D K R : ℝ) (m : ℕ)
    (hlog : 1 < Real.log (n : ℝ)) (hr : 0 < r)
    (hD : 0 < D) (hK : 0 < K) (hR : 0 < R)
    (hcharge :
      6 * (6 * R) ^ (m + 1) * ((m + 1).factorial : ℝ) ≤
        (Real.log (n : ℝ)) ^ (K * ((m + 1 : ℕ) : ℝ) - D))
    (hf : ∀ i, AEMeasurable
      (fun z ↦ ENNReal.ofReal (|f i z| ^ ((m + 1 : ℕ) : ℝ))) μ)
    (hmoment : ∀ i,
      ∫⁻ z, ENNReal.ofReal (|f i z| ^ ((m + 1 : ℕ) : ℝ)) ∂μ ≤
        ENNReal.ofReal (6 * ((m + 1 : ℕ) : ℝ) *
          (6 * R / Real.sqrt (r : ℝ)) ^ ((m + 1 : ℕ) : ℝ) *
          Real.Gamma ((m + 1 : ℕ) : ℝ))) :
    μ (⋃ i, {z | (Real.log (n : ℝ)) ^ K / Real.sqrt (r : ℝ) < |f i z|}) ≤
      (Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal (logarithmicTailTolerance n D) := by
  calc
    μ (⋃ i, {z | (Real.log (n : ℝ)) ^ K / Real.sqrt (r : ℝ) < |f i z|}) ≤
        ∑ i, μ {z | (Real.log (n : ℝ)) ^ K / Real.sqrt (r : ℝ) < |f i z|} :=
      measure_iUnion_fintype_le μ _
    _ ≤ ∑ _i : ι, ENNReal.ofReal (logarithmicTailTolerance n D) := by
      apply Finset.sum_le_sum
      intro i hi
      exact measure_exactKickCoordinate_abs_gt_scaled_logpow_le_of_moment
        μ (f i) n r D K R m hlog hr hD hK hR hcharge (hf i) (hmoment i)
    _ = (Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal
        (logarithmicTailTolerance n D) := by simp

/-- For a fixed chart pair, a union of chord failures is contained in the
union of the corresponding `3 * H^10` envelope failures. -/
theorem iUnion_initialHiddenKickCompactifiedChordScore_abs_gt_subset_H10Envelope
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (fixed : FixedParameters n r) (htarget : Continuous target) (hn : 0 < n)
    (hfrequency : ∀ k, |fixed.innerFrequency k| ≤ 1)
    {x y ε : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1) :
    (⋃ i : Fin r, {z | ε < |initialHiddenKickCompactifiedChordScore e target
      (initializationOutputAmplitudeVector n r z) fixed x y i|}) ⊆
    ⋃ i : Fin r, {z | ε < |exactKickPointScoreH10ChordEnvelopeAtInitialization
      e target fixed htarget hn hfrequency i z|} := by
  intro z hz
  rcases Set.mem_iUnion.mp hz with ⟨i, hi⟩
  apply Set.mem_iUnion.mpr
  refine ⟨i, ?_⟩
  have hbound := abs_initialHiddenKickCompactifiedChordScore_le_exactKickPointScoreH10ChordEnvelope
    e target (initializationOutputAmplitudeVector n r z) fixed i htarget hn
    hfrequency hx hy
  have hlarge : ε < exactKickPointScoreH10ChordEnvelopeAtInitialization
      e target fixed htarget hn hfrequency i z := by
    simpa [exactKickPointScoreH10ChordEnvelopeAtInitialization] using
      lt_of_lt_of_le hi hbound
  have hnonneg : 0 ≤ exactKickPointScoreH10ChordEnvelopeAtInitialization
      e target fixed htarget hn hfrequency i z := by
    simp only [exactKickPointScoreH10ChordEnvelopeAtInitialization,
      exactKickPointScoreH10ChordEnvelope, exactKickPointScoreH10Coordinate]
    exact mul_nonneg (by norm_num) (norm_nonneg _)
  change ε < |exactKickPointScoreH10ChordEnvelopeAtInitialization
    e target fixed htarget hn hfrequency i z|
  rw [abs_of_nonneg hnonneg]
  exact hlarge

/-- The fixed-pair exact chord tail follows from the explicit per-coordinate
moment inputs for the `3 * H^10` envelopes. The theorem does not infer a
coordinate-scale estimate from the aggregate row-moment bound. -/
theorem measure_iUnion_exactKickChord_abs_gt_scaled_logpow_le_of_H10Moments
    {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (fixed : FixedParameters n r) (htarget : Continuous target)
    (hfrequency : ∀ k, |fixed.innerFrequency k| ≤ 1)
    {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1)
    (D K R : ℝ) (m : ℕ)
    (hlog : 1 < Real.log (n : ℝ))
    (hD : 0 < D) (hK : 0 < K) (hR : 0 < R)
    (hcharge :
      6 * (6 * R) ^ (m + 1) * ((m + 1).factorial : ℝ) ≤
        (Real.log (n : ℝ)) ^ (K * ((m + 1 : ℕ) : ℝ) - D))
    (hf : ∀ i, AEMeasurable
      (fun z ↦ ENNReal.ofReal
        (|exactKickPointScoreH10ChordEnvelopeAtInitialization
          e target fixed htarget hn hfrequency i z| ^ ((m + 1 : ℕ) : ℝ)))
      (initializationProbabilitySpace n r))
    (hmoment : ∀ i,
      ∫⁻ z, ENNReal.ofReal
        (|exactKickPointScoreH10ChordEnvelopeAtInitialization
          e target fixed htarget hn hfrequency i z| ^ ((m + 1 : ℕ) : ℝ))
        ∂initializationProbabilitySpace n r ≤
        ENNReal.ofReal (6 * ((m + 1 : ℕ) : ℝ) *
          (6 * R / Real.sqrt (r : ℝ)) ^ ((m + 1 : ℕ) : ℝ) *
          Real.Gamma ((m + 1 : ℕ) : ℝ))) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
      (⋃ i : Fin r, {z | (Real.log (n : ℝ)) ^ K / Real.sqrt (r : ℝ) <
        |initialHiddenKickCompactifiedChordScore e target
          (initializationOutputAmplitudeVector n r z) fixed x y i|}) ≤
        (r : ℝ≥0∞) * ENNReal.ofReal (logarithmicTailTolerance n D) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let f : Fin r → (InitializationCoordinate n r → ℝ) → ℝ := fun i z ↦
    exactKickPointScoreH10ChordEnvelopeAtInitialization
      e target fixed htarget hn hfrequency i z
  have hf' : ∀ i, AEMeasurable
      (fun z ↦ ENNReal.ofReal (|f i z| ^ ((m + 1 : ℕ) : ℝ))) μ := by
    intro i
    simpa [f, μ] using hf i
  have hmoment' : ∀ i,
      ∫⁻ z, ENNReal.ofReal (|f i z| ^ ((m + 1 : ℕ) : ℝ)) ∂μ ≤
        ENNReal.ofReal (6 * ((m + 1 : ℕ) : ℝ) *
          (6 * R / Real.sqrt (r : ℝ)) ^ ((m + 1 : ℕ) : ℝ) *
          Real.Gamma ((m + 1 : ℕ) : ℝ)) := by
    intro i
    simpa [f, μ] using hmoment i
  have htail := measure_iUnion_exactKickCoordinate_abs_gt_scaled_logpow_le_of_moment
    μ f n r D K R m hlog hr hD hK hR hcharge hf' hmoment'
  have hsubset := iUnion_initialHiddenKickCompactifiedChordScore_abs_gt_subset_H10Envelope
    (ε := (Real.log (n : ℝ)) ^ K / Real.sqrt (r : ℝ))
    e target fixed htarget hn hfrequency hx hy
  calc
    (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))
        (⋃ i : Fin r, {z | (Real.log (n : ℝ)) ^ K / Real.sqrt (r : ℝ) <
          |initialHiddenKickCompactifiedChordScore e target
            (initializationOutputAmplitudeVector n r z) fixed x y i|})
      ≤ μ (⋃ i : Fin r, {z | (Real.log (n : ℝ)) ^ K / Real.sqrt (r : ℝ) <
          |f i z|}) := by
        apply measure_mono
        simpa [f] using hsubset
    _ ≤ (r : ℝ≥0∞) * ENNReal.ofReal (logarithmicTailTolerance n D) := by
      simpa [μ, Fintype.card_fin] using htail

end

end MMNNTrain
