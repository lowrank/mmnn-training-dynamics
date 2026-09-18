import MMNNTrain.InitializationCompactifiedExactScoreSmallBallBridge
import MMNNTrain.InitializationFullEntryCompactifiedFiniteNetTail
import MMNNTrain.InitializationSourceAmplitudeFiveMinorRestrictedFiniteNetOnGood
import MMNNTrain.InitializationTargetProjectionSourceStandardization

/-!
Finite-net small-ball transport from the Gaussian source-linear compactified
score to the literal nonlinear compactified score on full entry.

The output-amplitude tail-complement is used once for both the quadratic
remainder control and the finite mesh cover.  The only remaining analytic
input is the supplied finite five-minor covariance certificate.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real

noncomputable section

/-- The source-linear compactified endpoint small ball, restricted to the
output-amplitude tail-complement, needs only its finite five-minor charge. -/
theorem fullEntryEvent_measure_inter_compactifiedChordEndpoint_sourceAmplitude_smallBall_le
    {n r N : ℕ} (B A W H T : ℝ) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H) (target : ℝ → ℝ) (htarget : Continuous target)
    (htargetBound : ∀ x, |target x| ≤ T) (hn : 0 < n) (hN : 0 < N) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (a : {p : ℝ × ℝ // p ∈ compactifiedChordEndpointGrid N} → Fin 5 → EuclideanSpace ℝ (Fin r))
    (d : {p : ℝ × ℝ // p ∈ compactifiedChordEndpointGrid N} → Fin 5 → ℝ)
    (ha_norm : ∀ p i, ‖a p i‖ ≤ 1)
    (hminor : ∀ p, fiveAdjointCovarianceMinor
      (Real.sqrt (1 / 3 : ℝ) •
        (sourceAmplitudeHiddenResponseSectionEuclideanPostcompose
          (fullEntryCompactifiedChordEndpointSection z target htarget
            (compactifiedChordEndpointGridPoint hN p))).comp
          (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
            (nonAmplitudeEnvironmentTuple n r z))).toLinearMap (a p) = Matrix.diagonal (d p))
    {σ u : ℝ} (hσ : 0 < σ) (hlower : ∀ p i, σ ^ 2 ≤ d p i) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      ({ζ | ∃ k : CompactifiedChordEndpoint,
        ‖sourceAmplitudeHiddenResponseSectionEuclideanPostcompose
            (fullEntryCompactifiedChordEndpointSection z target htarget k)
            (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
              (nonAmplitudeEnvironmentTuple n r z)
              (initializationStandardizedOutputAmplitudeEuclideanVector n r ζ))‖ ≤ u} ∩
        (allOutputAmplitudeAbsTailEvent n r A)ᶜ) ≤
      ∑ _ : {p : ℝ × ℝ // p ∈ compactifiedChordEndpointGrid N},
        (ENNReal.ofReal ((√(2 * Real.pi) * σ)⁻¹) *
          ENNReal.ofReal
            (2 * (u + Real.sqrt (r : ℝ) * ((n : ℝ) * A * W) * (B + T) * (4 / N)))) ^ 5 := by
  have hn_ne : n ≠ 0 := Nat.ne_of_gt hn
  have hC : 0 ≤ (n : ℝ) * A * W := by positivity
  have hresponse : ∀ ζ, ζ ∈ (allOutputAmplitudeAbsTailEvent n r A)ᶜ → ∀ i,
      ‖(sourceInitialAmplitudeL2HilbertContinuousLinearMap (nonAmplitudeEnvironmentTuple n r z)
          (initializationStandardizedOutputAmplitudeEuclideanVector n r ζ)) (some i)‖ ≤
        (n : ℝ) * A * W := by
    intro ζ hζ i
    have hξ : ‖initializationStandardizedOutputAmplitudeEuclideanVector n r ζ‖ ≤
        (n : ℝ) * A :=
      norm_standardizedAmplitudeEuclidean_le_of_not_mem_allOutputTail ζ hA
        (by simpa only [mem_compl_iff] using hζ)
    have hrow :=
      fullEntryEvent_norm_sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_apply_some_le
        hn_ne B A W H z hz (initializationStandardizedOutputAmplitudeEuclideanVector n r ζ) i hW
    calc
      ‖(sourceInitialAmplitudeL2HilbertContinuousLinearMap
          (nonAmplitudeEnvironmentTuple n r z)
          (initializationStandardizedOutputAmplitudeEuclideanVector n r ζ)) (some i)‖ ≤
          W * ‖initializationStandardizedOutputAmplitudeEuclideanVector n r ζ‖ :=
        hrow
      _ ≤ W * ((n : ℝ) * A) := mul_le_mul_of_nonneg_left hξ hW
      _ = (n : ℝ) * A * W := by ring
  simpa only [compl_compl] using
    (measure_inter_exists_norm_le_of_restricted_sourceAmplitude_fiveMinor_finite_net
      hn_ne (nonAmplitudeEnvironmentTuple n r z)
      (fullEntryCompactifiedChordEndpointSection z target htarget)
      (compactifiedChordEndpointGridPoint hN) a d ha_norm hminor (σ := σ) (u := u)
      (δ := Real.sqrt (r : ℝ) * ((n : ℝ) * A * W) * (B + T) * (4 / N)) hσ hlower
      (allOutputAmplitudeAbsTailEvent n r A)ᶜ (by
        intro k ζ hζ
        exact fullEntryEvent_compactifiedChordEndpointGrid_response_cover
          B A W H ((n : ℝ) * A * W) T z hz target htarget htargetBound hn hN
          (sourceInitialAmplitudeL2HilbertContinuousLinearMap
            (nonAmplitudeEnvironmentTuple n r z)
            (initializationStandardizedOutputAmplitudeEuclideanVector n r ζ)) hC
          (hresponse ζ hζ) k))

/-- On full entry, a literal nonlinear compactified-score endpoint small ball
is bounded by one output-amplitude tail and the source finite-net five-minor
sum at the explicit quadratic-remainder-inflated radius. -/
theorem fullEntryEvent_measure_compactifiedChordEndpoint_exactScore_smallBall_le
    {n r N : ℕ} (B A W H T : ℝ) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H) (target : ℝ → ℝ) (htarget : Continuous target)
    (htargetBound : ∀ x, |target x| ≤ T) (hn : 0 < n) (hN : 0 < N) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (a : {p : ℝ × ℝ // p ∈ compactifiedChordEndpointGrid N} → Fin 5 → EuclideanSpace ℝ (Fin r))
    (d : {p : ℝ × ℝ // p ∈ compactifiedChordEndpointGrid N} → Fin 5 → ℝ)
    (ha_norm : ∀ p i, ‖a p i‖ ≤ 1)
    (hminor : ∀ p, fiveAdjointCovarianceMinor
      (Real.sqrt (1 / 3 : ℝ) •
        (sourceAmplitudeHiddenResponseSectionEuclideanPostcompose
          (fullEntryCompactifiedChordEndpointSection z target htarget
            (compactifiedChordEndpointGridPoint hN p))).comp
          (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
            (nonAmplitudeEnvironmentTuple n r z))).toLinearMap (a p) = Matrix.diagonal (d p))
    {σ u : ℝ} (hσ : 0 < σ) (hlower : ∀ p i, σ ^ 2 ≤ d p i) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {ζ | ∃ k : CompactifiedChordEndpoint,
        ‖initialHiddenKickCompactifiedChordScoreEuclideanVector
            (nonAmplitudeEnvironmentTuple n r z) target
            (initializationOutputAmplitudeVector n r ζ) (decodeInitialization z).1
            k.1.1 k.1.2‖ ≤ u} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (allOutputAmplitudeAbsTailEvent n r A) +
        ∑ _ : {p : ℝ × ℝ // p ∈ compactifiedChordEndpointGrid N},
          (ENNReal.ofReal ((√(2 * Real.pi) * σ)⁻¹) * ENNReal.ofReal
            (2 * (u + Real.sqrt ((r : ℝ) * ((n : ℝ) ^ 2 * A ^ 2 * W) ^ 2) +
              Real.sqrt (r : ℝ) * ((n : ℝ) * A * W) * (B + T) * (4 / N)))) ^ 5 := by
  let P : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let E : Set (InitializationCoordinate n r → ℝ) := allOutputAmplitudeAbsTailEvent n r A
  let R : ℝ := Real.sqrt ((r : ℝ) * ((n : ℝ) ^ 2 * A ^ 2 * W) ^ 2)
  let S : Set (InitializationCoordinate n r → ℝ) :=
    {ζ | ∃ k : CompactifiedChordEndpoint,
      ‖initialHiddenKickCompactifiedChordScoreEuclideanVector
          (nonAmplitudeEnvironmentTuple n r z) target
          (initializationOutputAmplitudeVector n r ζ) (decodeInitialization z).1 k.1.1 k.1.2‖ ≤ u}
  let L : Set (InitializationCoordinate n r → ℝ) :=
    {ζ | ∃ k : CompactifiedChordEndpoint,
      ‖sourceAmplitudeHiddenResponseSectionEuclideanPostcompose
          (fullEntryCompactifiedChordEndpointSection z target htarget k)
          (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
            (nonAmplitudeEnvironmentTuple n r z)
            (initializationStandardizedOutputAmplitudeEuclideanVector n r ζ))‖ ≤ u + R}
  have hsource : P (L ∩ Eᶜ) ≤
      ∑ _ : {p : ℝ × ℝ // p ∈ compactifiedChordEndpointGrid N},
        (ENNReal.ofReal ((√(2 * Real.pi) * σ)⁻¹) * ENNReal.ofReal
          (2 * (u + R + Real.sqrt (r : ℝ) * ((n : ℝ) * A * W) * (B + T) * (4 / N)))) ^ 5 := by
    simpa only [P, L, E] using
      fullEntryEvent_measure_inter_compactifiedChordEndpoint_sourceAmplitude_smallBall_le
        B A W H T z hz target htarget htargetBound hn hN hA hW a d ha_norm hminor hσ hlower
  have hsubset : S ⊆ E ∪ (L ∩ Eᶜ) := by
    intro ζ hζ
    by_cases htail : ζ ∈ E
    · exact Or.inl htail
    · right
      refine ⟨?_, htail⟩
      rcases hζ with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [initializationStandardizedOutputAmplitudeEuclideanVector_eq_sqrt_smul]
      change ‖initialHiddenKickCompactifiedChordSourceLinearEuclideanVector
          (nonAmplitudeEnvironmentTuple n r z) target
          (initializationOutputAmplitudeVector n r ζ) (decodeInitialization z).1 k.1.1 k.1.2
          htarget‖ ≤ u + R
      calc
        ‖initialHiddenKickCompactifiedChordSourceLinearEuclideanVector
            (nonAmplitudeEnvironmentTuple n r z) target
            (initializationOutputAmplitudeVector n r ζ) (decodeInitialization z).1 k.1.1 k.1.2
            htarget‖ ≤
            ‖initialHiddenKickCompactifiedChordScoreEuclideanVector
                (nonAmplitudeEnvironmentTuple n r z) target
                (initializationOutputAmplitudeVector n r ζ) (decodeInitialization z).1
                k.1.1 k.1.2‖ + R := by
              exact
                fullEntryEvent_norm_compactifiedSourceLinear_le_score_add_of_not_mem_allOutputTail
                  hn B A W H hA z ζ hz htail target htarget k.1.1 k.1.2
        _ ≤ u + R := add_le_add_right hk _
  calc
    P S ≤ P (E ∪ (L ∩ Eᶜ)) := measure_mono hsubset
    _ ≤ P E + P (L ∩ Eᶜ) := measure_union_le _ _
    _ ≤ P E +
        ∑ _ : {p : ℝ × ℝ // p ∈ compactifiedChordEndpointGrid N},
          (ENNReal.ofReal ((√(2 * Real.pi) * σ)⁻¹) * ENNReal.ofReal
            (2 * (u + R + Real.sqrt (r : ℝ) * ((n : ℝ) * A * W) *
              (B + T) * (4 / N)))) ^ 5 := add_le_add_left hsource _
    _ = _ := by rfl

end

end MMNNTrain
