import MMNNTrain.Initialization.Compression.Spectral.InitializationZeroCutoffSmallFieldProbability
import MMNNTrain.Initialization.Compression.Spectral.InitializationZeroCutoffNullFieldProbability
import MMNNTrain.Initialization.Compression.Spectral.InitializationZeroCutoffActualMapGoodEventBound

/-!
# Literal strict-complement three-way union ledger at cutoff zero

The strict-reference condition remains an explicit input. This module only
transfers the exact deterministic split to the three already-defined tail
events; it makes no assertion that such a condition exists.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- Exceeding the sum of the three radii forces at least one of the literal
zero-cutoff component events. -/
theorem initializationStrictComplementFieldError_tail_subset_zeroCutoff_threeWay
    {n r M : ℕ} (target : RealTrigPolynomial) (expansion tau : ℝ)
    {mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)}
    {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target (etaKick n r expansion) M tau mu hmu shell dimensionBound covarianceError)
    (hreference : condition.referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap
        target (etaKick n r expansion))
    (smallRadius nullRadius actualRadius : ℝ) :
    {z | smallRadius + nullRadius + actualRadius <
      ‖initializationPostFirstKickStrictComplementFieldError condition z‖} ⊆
      initializationAdaptiveCutoffBandSmallTailEvent
        n r M target expansion tau 0 smallRadius ∪
      initializationAdaptiveCutoffBandNullTailEvent
        n r M target expansion tau 0 nullRadius ∪
      initializationZeroCutoffActualMapTailEvent
        n r M target expansion tau actualRadius := by
  intro z hz
  have hnorm := norm_initializationPostFirstKickStrictComplementFieldError_le_cutoffBand_threeWay
    condition hreference z 0
  have hband (e : NonAmplitudeEnvironment n r)
      (x : InitialAmplitudeEuclideanSpace n) :
      sourceActualCompressionStrictCutoffBandVector (M := M) e tau 0 x =
        (sourceActualCompressionStrictHighProjectionMatrix (M := M) e 0).toEuclideanLin x -
          (sourceActualCompressionStrictHighProjectionMatrix (M := M) e tau).toEuclideanLin x := by
    simp only [sourceActualCompressionStrictCutoffBandVector,
      sourceActualCompressionStrictHighProjectionMatrix, zero_pow (by omega : 2 ≠ 0)]
  by_contra hbad
  have hsmall :
      ‖initializationPostFirstKickHighSmallSmallErrorField target
        (etaKick n r expansion) (nonAmplitudeEnvironmentTuple n r z)
        ((sourceActualCompressionStrictHighProjectionMatrix (M := M)
          (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z))
        (sourceActualCompressionStrictCutoffBandVector (M := M)
          (nonAmplitudeEnvironmentTuple n r z) tau 0
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z))‖ ≤
        smallRadius := by
    have h : z ∉ initializationAdaptiveCutoffBandSmallTailEvent
        n r M target expansion tau 0 smallRadius := by
      intro hz'; exact hbad (Or.inl (Or.inl hz'))
    simp only [initializationAdaptiveCutoffBandSmallTailEvent,
      mem_ofPred_eq, not_lt, zero_pow (by omega : 2 ≠ 0)] at h
    exact h
  have hnull :
      ‖initializationPostFirstKickHighSmallNullErrorField target
        (etaKick n r expansion) (nonAmplitudeEnvironmentTuple n r z)
        ((sourceActualCompressionStrictHighProjectionMatrix (M := M)
          (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z))
        (sourceActualCompressionStrictCutoffBandVector (M := M)
          (nonAmplitudeEnvironmentTuple n r z) tau 0
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z))
        (sourceActualCompressionLowerCutoffComplementVector (M := M)
          (nonAmplitudeEnvironmentTuple n r z) 0
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z))‖ <
        nullRadius := by
    have h : z ∉ initializationAdaptiveCutoffBandNullTailEvent
        n r M target expansion tau 0 nullRadius := by
      intro hz'; exact hbad (Or.inl (Or.inr hz'))
    simp only [initializationAdaptiveCutoffBandNullTailEvent,
      mem_ofPred_eq, not_le, zero_pow (by omega : 2 ≠ 0)] at h
    exact h
  have hactual :
      ‖initializationPostFirstKickActualHighSmallComplementErrorField target
        (etaKick n r expansion) z
        ((sourceActualCompressionStrictHighProjectionMatrix (M := M)
          (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z))
        (sourceActualCompressionStrictCutoffBandVector (M := M)
          (nonAmplitudeEnvironmentTuple n r z) tau 0
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z))
        ((sourceActualCompressionStrictHighComplementMatrix (M := M)
          (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z))‖ ≤
        actualRadius := by
    have h : z ∉ initializationZeroCutoffActualMapTailEvent
        n r M target expansion tau actualRadius := by
      intro hz'; exact hbad (Or.inr hz')
    simp only [initializationZeroCutoffActualMapTailEvent,
      mem_ofPred_eq, not_lt] at h
    simpa only [hband] using h
  exact (not_lt_of_ge (hnorm.trans (by linarith))) hz

/-- The real-measure failure probability is bounded by the sum of the three
component failure probabilities. -/
theorem measureReal_initializationStrictComplementFieldError_tail_le_zeroCutoff_threeWay
    {n r M : ℕ} (target : RealTrigPolynomial) (expansion tau : ℝ)
    {mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)}
    {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target (etaKick n r expansion) M tau mu hmu shell dimensionBound covarianceError)
    (hreference : condition.referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap
        target (etaKick n r expansion))
    (smallRadius nullRadius actualRadius : ℝ) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      {z | smallRadius + nullRadius + actualRadius <
        ‖initializationPostFirstKickStrictComplementFieldError condition z‖} ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
          (initializationAdaptiveCutoffBandSmallTailEvent
            n r M target expansion tau 0 smallRadius) +
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
          (initializationAdaptiveCutoffBandNullTailEvent
            n r M target expansion tau 0 nullRadius) +
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
          (initializationZeroCutoffActualMapTailEvent
            n r M target expansion tau actualRadius) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  calc
    μ.real {z | smallRadius + nullRadius + actualRadius <
        ‖initializationPostFirstKickStrictComplementFieldError condition z‖} ≤
      μ.real (initializationAdaptiveCutoffBandSmallTailEvent
        n r M target expansion tau 0 smallRadius ∪
        initializationAdaptiveCutoffBandNullTailEvent
          n r M target expansion tau 0 nullRadius ∪
        initializationZeroCutoffActualMapTailEvent
          n r M target expansion tau actualRadius) :=
      measureReal_mono (initializationStrictComplementFieldError_tail_subset_zeroCutoff_threeWay
        target expansion tau condition hreference smallRadius nullRadius actualRadius)
    _ ≤ _ := by
      calc
        _ ≤ μ.real (initializationAdaptiveCutoffBandSmallTailEvent
            n r M target expansion tau 0 smallRadius ∪
            initializationAdaptiveCutoffBandNullTailEvent
              n r M target expansion tau 0 nullRadius) +
            μ.real (initializationZeroCutoffActualMapTailEvent
              n r M target expansion tau actualRadius) := measureReal_union_le _ _
        _ ≤ _ := by
          gcongr
          exact measureReal_union_le _ _

#print axioms measureReal_initializationStrictComplementFieldError_tail_le_zeroCutoff_threeWay

end

end MMNNTrain
