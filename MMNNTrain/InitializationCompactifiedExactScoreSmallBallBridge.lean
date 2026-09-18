import MMNNTrain.InitializationCompactifiedChordRemainderAmplitudeBound
import MMNNTrain.InitializationCompactifiedChordScoreEnergySplice

/-!
The deterministic nonlinear small-ball bridge for one compactified score.

The source-linear compactified score is Gaussian after the non-amplitude
environment is frozen, whereas the literal score has a quadratic amplitude
remainder.  These lemmas retain the remainder explicitly and provide the
event inclusion direction needed to transfer a source-linear small-ball tail
to the actual nonlinear score.
-/

namespace MMNNTrain

noncomputable section

/-- A norm bound for the compactified quadratic remainder transfers an exact
score small ball to a source-linear small ball at the enlarged radius. -/
theorem norm_initialHiddenKickCompactifiedChordSourceLinear_le_score_add_of_remainder_norm
    {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (a : Fin n → ℝ) (fixed : FixedParameters n r) (x y R : ℝ) (htarget : Continuous target)
    (hremainder :
      ‖initialHiddenKickCompactifiedChordQuadraticRemainderEuclideanVector e fixed x y a‖ ≤ R) :
    ‖initialHiddenKickCompactifiedChordSourceLinearEuclideanVector e target a fixed x y htarget‖ ≤
      ‖initialHiddenKickCompactifiedChordScoreEuclideanVector e target a fixed x y‖ + R := by
  let source := initialHiddenKickCompactifiedChordSourceLinearEuclideanVector
    e target a fixed x y htarget
  let score := initialHiddenKickCompactifiedChordScoreEuclideanVector e target a fixed x y
  let remainder := initialHiddenKickCompactifiedChordQuadraticRemainderEuclideanVector
    e fixed x y a
  have hsplit : score = source + remainder := by
    simpa only [score, source, remainder] using
      initialHiddenKickCompactifiedChordScoreEuclideanVector_eq_sourceLinear_add_remainder
        hn e target a fixed x y htarget
  have hremainder' : ‖remainder‖ ≤ R := by
    simpa only [remainder] using hremainder
  calc
    ‖source‖ = ‖source + remainder - remainder‖ := by rw [add_sub_cancel]
    _ = ‖score - remainder‖ := by rw [hsplit]
    _ ≤ ‖score‖ + ‖remainder‖ := norm_sub_le _ _
    _ ≤ ‖score‖ + R := add_le_add_left hremainder' _

/-- Coordinatewise amplitude and frozen outer-weight bounds supply the
explicit nonlinear small-ball radius inflation. -/
theorem norm_initialHiddenKickCompactifiedChordSourceLinear_le_score_add_of_amplitude_bound
    {n r : ℕ} (hn : 0 < n) (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (a : Fin n → ℝ) (fixed : FixedParameters n r) (x y A W : ℝ)
    (htarget : Continuous target) (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (hA : 0 ≤ A) (hweight : ∀ l i, |initialOuterWeightFromEnvironment e l i| ≤ W)
    (hamplitude : ∀ k, |a k| ≤ A) :
    ‖initialHiddenKickCompactifiedChordSourceLinearEuclideanVector e target a fixed x y htarget‖ ≤
      ‖initialHiddenKickCompactifiedChordScoreEuclideanVector e target a fixed x y‖ +
        Real.sqrt ((r : ℝ) * ((n : ℝ) ^ 2 * A ^ 2 * W) ^ 2) := by
  have hsum := sum_sq_initialHiddenKickCompactifiedChordQuadraticRemainder_le_of_amplitude_bound
    hn e fixed x y A W hfrequency hA hweight a hamplitude
  have hremainder :
      ‖initialHiddenKickCompactifiedChordQuadraticRemainderEuclideanVector e fixed x y a‖ ≤
        Real.sqrt ((r : ℝ) * ((n : ℝ) ^ 2 * A ^ 2 * W) ^ 2) := by
    rw [norm_initialHiddenKickCompactifiedChordQuadraticRemainderEuclideanVector]
    exact Real.sqrt_le_sqrt hsum
  exact
    norm_initialHiddenKickCompactifiedChordSourceLinear_le_score_add_of_remainder_norm
      (Nat.ne_of_gt hn) e target a fixed x y
      (Real.sqrt ((r : ℝ) * ((n : ℝ) ^ 2 * A ^ 2 * W) ^ 2)) htarget hremainder

/-- For a full-entry frozen environment, every output-amplitude sample
outside the named tail has the same explicit nonlinear small-ball inflation. -/
theorem
    fullEntryEvent_norm_compactifiedSourceLinear_le_score_add_of_not_mem_allOutputTail
    {n r : ℕ} (hn : 0 < n) (B A W H : ℝ) (hA : 0 ≤ A)
    (z ζ : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (hζ : ζ ∉ allOutputAmplitudeAbsTailEvent n r A) (target : ℝ → ℝ)
    (htarget : Continuous target) (x y : ℝ) :
    ‖initialHiddenKickCompactifiedChordSourceLinearEuclideanVector
        (nonAmplitudeEnvironmentTuple n r z) target
        (initializationOutputAmplitudeVector n r ζ) (decodeInitialization z).1 x y htarget‖ ≤
      ‖initialHiddenKickCompactifiedChordScoreEuclideanVector
          (nonAmplitudeEnvironmentTuple n r z) target
          (initializationOutputAmplitudeVector n r ζ) (decodeInitialization z).1 x y‖ +
        Real.sqrt ((r : ℝ) * ((n : ℝ) ^ 2 * A ^ 2 * W) ^ 2) := by
  have hfrequency : ∀ j, |(decodeInitialization z).1.innerFrequency j| ≤ 1 := by
    apply decodeInitialization_innerFrequency_abs_le_one_of_mem_allInnerFrequencyUnitEvent z
    exact basicEntryUniformSupportEvent_mem_allInnerFrequencyUnitEvent B A W z
      (fullEntryEvent_mem_basicEntryUniformSupportEvent B A W H z hz)
  have hweight : ∀ l i,
      |initialOuterWeightFromEnvironment (nonAmplitudeEnvironmentTuple n r z) l i| ≤ W := by
    intro l i
    rw [initialOuterWeightFromEnvironment_nonAmplitudeEnvironmentTuple]
    exact fullEntryEvent_decoded_outerWeight_bounds B A W H z hz l i
  have hamplitude : ∀ k, |initializationOutputAmplitudeVector n r ζ k| ≤ A := by
    intro k
    apply le_of_lt
    apply lt_of_not_ge
    intro hk
    apply hζ
    exact (mem_allOutputAmplitudeAbsTailEvent_iff n r A ζ).2 ⟨k, hk⟩
  exact norm_initialHiddenKickCompactifiedChordSourceLinear_le_score_add_of_amplitude_bound
    hn (nonAmplitudeEnvironmentTuple n r z) target (initializationOutputAmplitudeVector n r ζ)
    (decodeInitialization z).1 x y A W htarget hfrequency hA hweight hamplitude

end

end MMNNTrain
