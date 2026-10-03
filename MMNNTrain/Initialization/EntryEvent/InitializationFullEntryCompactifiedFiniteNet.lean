import MMNNTrain.Model.MathematicalAdapters.CompactifiedChordFiniteGrid
import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedChordResponseMesh
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryCompactifiedSectionMesh

/-!
The explicit compactified-chord finite net on the full-entry event.

The endpoint grid has exactly `(N + 1)^2` nodes and covers the source square
at `ℓ¹` radius `4 / N`.  The deterministic section and source-response mesh
bounds therefore give the corresponding Euclidean response radius.  This is
only a pathwise covering statement; covariance-minor and probability inputs
remain external certificates.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The compactified chord endpoints in the actual source square. -/
abbrev CompactifiedChordEndpoint : Type :=
  {p : ℝ × ℝ // p.1 ∈ Icc (-1 : ℝ) 1 ∧ p.2 ∈ Icc (-1 : ℝ) 1}

/-- A grid node, regarded as a point of the compactified chord endpoint square. -/
noncomputable def compactifiedChordEndpointGridPoint {N : ℕ} (hN : 0 < N) :
    {p : ℝ × ℝ // p ∈ compactifiedChordEndpointGrid N} → CompactifiedChordEndpoint := fun p ↦
  ⟨p.1, by
    rcases Finset.mem_product.mp p.2 with ⟨hp₁, hp₂⟩
    exact ⟨mem_Icc_of_mem_compactifiedChordSourceGrid hN hp₁,
      mem_Icc_of_mem_compactifiedChordSourceGrid hN hp₂⟩⟩

/-- The actual residual-weighted compactified source section on the endpoint square. -/
noncomputable def fullEntryCompactifiedChordEndpointSection {n r : ℕ}
    (z : InitializationCoordinate n r → ℝ) (target : ℝ → ℝ) (htarget : Continuous target) :
    CompactifiedChordEndpoint → Lp ℝ 2 normalizedIntervalMeasure := fun p ↦
  initialHiddenKickResidualWeightedCompactifiedChordSectionL2
    (nonAmplitudeEnvironmentTuple n r z) target (decodeInitialization z).1 p.1.1 p.1.2 htarget

/-- The endpoint grid has the literal cardinality used by the finite-union
small-ball bound. -/
theorem card_compactifiedChordEndpointFiniteNet {N : ℕ} (hN : 0 < N) :
    Fintype.card {p : ℝ × ℝ // p ∈ compactifiedChordEndpointGrid N} = (N + 1) ^ 2 := by
  exact Fintype.card_coe _ |>.trans (card_compactifiedChordEndpointGrid hN)

/-- On full entry, an arbitrary response field satisfying the pathwise
component envelope `C` is covered by the explicit endpoint grid at radius
`√r * C * (B + T) * (4 / N)`. -/
theorem fullEntryEvent_compactifiedChordEndpointGrid_response_cover
    {n r N : ℕ} (B A W H C T : ℝ) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H) (target : ℝ → ℝ) (htarget : Continuous target)
    (htargetBound : ∀ u, |target u| ≤ T) (hn : 0 < n) (hN : 0 < N)
    (f : InitialAmplitudeL2HilbertField r) (hC : 0 ≤ C) (hresponse : ∀ i, ‖f (some i)‖ ≤ C) :
    ∀ k : CompactifiedChordEndpoint, ∃ i : {p : ℝ × ℝ // p ∈ compactifiedChordEndpointGrid N},
      ‖sourceAmplitudeHiddenResponseSectionEuclideanPostcompose
          (fullEntryCompactifiedChordEndpointSection z target htarget k) f -
        sourceAmplitudeHiddenResponseSectionEuclideanPostcompose
          (fullEntryCompactifiedChordEndpointSection z target htarget
            (compactifiedChordEndpointGridPoint hN i)) f‖ ≤
        Real.sqrt (r : ℝ) * C * (B + T) * (4 / N) := by
  intro k
  have houtput := fullEntryEvent_decoded_outputBlock_bounds B A W H z hz
  have hB : 0 ≤ B := (abs_nonneg (decodeInitialization z).2.outputBias).trans houtput.1
  have hT : 0 ≤ T := (abs_nonneg (target 0)).trans (htargetBound 0)
  rcases compactifiedChordEndpointGrid_covers hN k.1.1 k.2.1 k.1.2 k.2.2 with
    ⟨q, hq, hq₁, hq₂, hqbound⟩
  let i : {p : ℝ × ℝ // p ∈ compactifiedChordEndpointGrid N} := ⟨q, hq⟩
  refine ⟨i, ?_⟩
  have hsection :
      ‖fullEntryCompactifiedChordEndpointSection z target htarget k -
          fullEntryCompactifiedChordEndpointSection z target htarget
            (compactifiedChordEndpointGridPoint hN i)‖ ≤
        (B + T) * (|k.1.1 - i.1.1| + |k.1.2 - i.1.2|) := by
    exact fullEntryEvent_norm_sub_initialHiddenKickResidualWeightedCompactifiedChordSectionL2_le
      B A W H z hz target htarget htargetBound hn k.1.1 k.1.2 i.1.1 i.1.2
  calc
    ‖sourceAmplitudeHiddenResponseSectionEuclideanPostcompose
          (fullEntryCompactifiedChordEndpointSection z target htarget k) f -
        sourceAmplitudeHiddenResponseSectionEuclideanPostcompose
          (fullEntryCompactifiedChordEndpointSection z target htarget
            (compactifiedChordEndpointGridPoint hN i)) f‖ ≤
        Real.sqrt (r : ℝ) * C *
          ‖fullEntryCompactifiedChordEndpointSection z target htarget k -
            fullEntryCompactifiedChordEndpointSection z target htarget
              (compactifiedChordEndpointGridPoint hN i)‖ :=
      norm_sub_sourceAmplitudeHiddenResponseSectionEuclideanPostcompose_le _ _ f hC hresponse
    _ ≤ Real.sqrt (r : ℝ) * C *
          ((B + T) * (|k.1.1 - i.1.1| + |k.1.2 - i.1.2|)) := by
      exact mul_le_mul_of_nonneg_left hsection (mul_nonneg (Real.sqrt_nonneg _) hC)
    _ ≤ Real.sqrt (r : ℝ) * C * ((B + T) * (4 / N)) := by
      apply mul_le_mul_of_nonneg_left
      · exact mul_le_mul_of_nonneg_left hqbound (add_nonneg hB hT)
      · exact mul_nonneg (Real.sqrt_nonneg _) hC
    _ = Real.sqrt (r : ℝ) * C * (B + T) * (4 / N) := by ring

/-- The preceding grid cover has exactly the `∀ k z, ∃ i` form required by the
existing five-minor finite-net theorem, provided the source hidden-response
field has a common pathwise envelope over the amplitude coordinates.  This
does not assert that such an envelope holds under the unconditioned Gaussian
law. -/
theorem fullEntryEvent_compactifiedChordEndpointGrid_sourceAmplitude_cover
    {n r N : ℕ} (B A W H C T : ℝ) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H) (target : ℝ → ℝ) (htarget : Continuous target)
    (htargetBound : ∀ u, |target u| ≤ T) (hn : 0 < n) (hN : 0 < N) (hC : 0 ≤ C)
    (hresponse : ∀ ζ i,
      ‖(sourceInitialAmplitudeL2HilbertContinuousLinearMap (nonAmplitudeEnvironmentTuple n r z)
        (initializationStandardizedOutputAmplitudeEuclideanVector n r ζ)) (some i)‖ ≤ C) :
    ∀ k : CompactifiedChordEndpoint, ∀ ζ : InitializationCoordinate n r → ℝ,
      ∃ i : {p : ℝ × ℝ // p ∈ compactifiedChordEndpointGrid N},
        ‖sourceAmplitudeHiddenResponseSectionEuclideanPostcompose
            (fullEntryCompactifiedChordEndpointSection z target htarget k)
            (sourceInitialAmplitudeL2HilbertContinuousLinearMap (nonAmplitudeEnvironmentTuple n r z)
              (initializationStandardizedOutputAmplitudeEuclideanVector n r ζ)) -
          sourceAmplitudeHiddenResponseSectionEuclideanPostcompose
            (fullEntryCompactifiedChordEndpointSection z target htarget
              (compactifiedChordEndpointGridPoint hN i))
            (sourceInitialAmplitudeL2HilbertContinuousLinearMap (nonAmplitudeEnvironmentTuple n r z)
              (initializationStandardizedOutputAmplitudeEuclideanVector n r ζ))‖ ≤
          Real.sqrt (r : ℝ) * C * (B + T) * (4 / N) := by
  intro k ζ
  exact fullEntryEvent_compactifiedChordEndpointGrid_response_cover
    B A W H C T z hz target htarget htargetBound hn hN
    (sourceInitialAmplitudeL2HilbertContinuousLinearMap (nonAmplitudeEnvironmentTuple n r z)
      (initializationStandardizedOutputAmplitudeEuclideanVector n r ζ)) hC (hresponse ζ) k

end

end MMNNTrain
