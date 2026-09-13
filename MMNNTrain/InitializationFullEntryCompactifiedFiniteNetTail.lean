import MMNNTrain.InitializationFullEntryCompactifiedFiniteNet
import MMNNTrain.InitializationSourceAmplitudeFiveMinorRestrictedFiniteNet
import MMNNTrain.InitializationSourceHiddenResponseContraction
import MMNNTrain.InitializationStandardizedAmplitudeNormBound

/-!
The actual amplitude-tail-restricted finite-net reduction on a fixed
full-entry environment.

The deterministic mesh cover is used only off the output-amplitude tail.  The
tail itself stays as a separate measure term, while every covariance-minor
certificate is stated explicitly at a finite compactified-chord grid node.
No conditional, adaptive, or probability simplification is asserted here.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real

noncomputable section

/-- On a fixed full-entry environment, the compactified endpoint source
small-ball event is reduced to the output-amplitude tail and the grid
five-minor sum.  The mesh increment is exactly
`√r * (n * A * W) * (B + T) * (4 / N)`.  This does not supply the assumed
five-minor certificates or assert a uniform entry-shell bound. -/
theorem fullEntryEvent_measure_compactifiedChordEndpoint_sourceAmplitude_smallBall_le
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
        ‖sourceAmplitudeHiddenResponseSectionEuclideanPostcompose
            (fullEntryCompactifiedChordEndpointSection z target htarget k)
            (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
              (nonAmplitudeEnvironmentTuple n r z)
              (initializationStandardizedOutputAmplitudeEuclideanVector n r ζ))‖ ≤ u} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (allOutputAmplitudeAbsTailEvent n r A) +
        ∑ _ : {p : ℝ × ℝ // p ∈ compactifiedChordEndpointGrid N},
          (ENNReal.ofReal ((√(2 * Real.pi) * σ)⁻¹) *
            ENNReal.ofReal
              (2 * (u + Real.sqrt (r : ℝ) * ((n : ℝ) * A * W) * (B + T) * (4 / N)))) ^
            5 := by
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
      ‖(sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
          (nonAmplitudeEnvironmentTuple n r z)
          (initializationStandardizedOutputAmplitudeEuclideanVector n r ζ)) (some i)‖ ≤
          W * ‖initializationStandardizedOutputAmplitudeEuclideanVector n r ζ‖ :=
        hrow
      _ ≤ W * ((n : ℝ) * A) := mul_le_mul_of_nonneg_left hξ hW
      _ = (n : ℝ) * A * W := by ring
  simpa only [compl_compl] using
    (measure_exists_norm_le_of_restricted_sourceAmplitude_fiveMinor_finite_net
      hn_ne (nonAmplitudeEnvironmentTuple n r z)
      (fullEntryCompactifiedChordEndpointSection z target htarget)
      (compactifiedChordEndpointGridPoint hN) a d ha_norm hminor
      (σ := σ) (u := u)
      (δ := Real.sqrt (r : ℝ) * ((n : ℝ) * A * W) * (B + T) * (4 / N)) hσ hlower
      (allOutputAmplitudeAbsTailEvent n r A)ᶜ (by
        intro k ζ hζ
        exact fullEntryEvent_compactifiedChordEndpointGrid_response_cover
          B A W H ((n : ℝ) * A * W) T z hz target htarget htargetBound hn hN
          (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
            (nonAmplitudeEnvironmentTuple n r z)
            (initializationStandardizedOutputAmplitudeEuclideanVector n r ζ)) hC
          (hresponse ζ hζ) k))

end

end MMNNTrain
