import MMNNTrain.Initialization.Compression.Spectral.InitializationZeroCutoffActualMapPowerRadius
import MMNNTrain.Initialization.Compression.Spectral.InitializationRenewalCutoffCanonicalCauchyExposureScale
import MMNNTrain.Initialization.EntryKick.Reference.InitializationPostKickStrictReferenceHilbertGoodEvent

/-!
# Concrete good-event inputs for the zero-cutoff actual-map field

The radius-seven Cauchy event, full-entry event, cubic full-source tail, and
ambient amplitude shell provide every non-scalar input to the ninth-power
actual-map estimate. The two remaining scalar envelopes are explicit below.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The literal actual-map field is ninth-power small on the existing four
good events, provided the deliberately coarse row/kick and stack envelopes
hold. -/
theorem norm_initializationPostFirstKickActualZeroCutoffComplementErrorField_le_of_goodEvents
    (target : RealTrigPolynomial) {n r M N : ℕ} (hn : n ≠ 0)
    (hwidth : 2 ≤ (n : ℝ)) (hN : 0 < N) (hM : 10 ≤ M)
    (expansion tau B A W H nodeBound energyBound biasBound meshError : ℝ)
    (z : InitializationCoordinate n r → ℝ)
    (hfull : z ∈ fullEntryEvent n r B A W H)
    (hcauchy : z ∈ initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent
      n r 7 N nodeBound energyBound biasBound meshError W)
    (hsource : z ∉ initializationSourceInitialAmplitudeL2HilbertTailEvent
      n r ((n : ℝ) ^ 3))
    (hamplitude : ‖initializationStandardizedOutputAmplitudeEuclideanVector n r z‖ ≤
      (n : ℝ))
    (hW : 0 ≤ W)
    (henvelope : initializationDirectTaylorH10CauchyRemainderEnvelope
      n r N energyBound meshError W M ≤ 1 / (n : ℝ) ^ 20)
    (hrowKick : ((r : ℝ) * W) * (Real.sqrt (r : ℝ) * |expansion|) ≤
      (n : ℝ) ^ 4)
    (hstack : (B + target.coefficientSum) +
      2 * ((n : ℝ) ^ 3 + (n : ℝ) * (1 / (n : ℝ) ^ 20)) +
        (n : ℝ) * (1 / (n : ℝ) ^ 20) ≤ (n : ℝ) ^ 4) :
    let e := nonAmplitudeEnvironmentTuple n r z
    let xi := initializationStandardizedOutputAmplitudeEuclideanVector n r z
    let high := (sourceActualCompressionStrictHighProjectionMatrix (M := M)
      e tau).toEuclideanLin xi
    let small := (sourceActualCompressionStrictHighProjectionMatrix (M := M)
      e 0).toEuclideanLin xi - high
    ‖initializationPostFirstKickActualHighSmallComplementErrorField target
      (etaKick n r expansion) z high small
      ((sourceActualCompressionStrictHighComplementMatrix (M := M)
        e tau).toEuclideanLin xi)‖ ≤ 1 / (n : ℝ) ^ 9 := by
  let e := nonAmplitudeEnvironmentTuple n r z
  have hcauchyEnvironment : e ∈ initializationDirectTaylorH10CauchyEnvironmentEvent
      n r N nodeBound energyBound biasBound meshError W :=
    mem_initializationDirectTaylorH10CauchyEnvironmentEvent_of_rawGoodEvent
      N nodeBound energyBound biasBound meshError W z hcauchy
  have hTail : euclideanBasisHilbertSchmidtNorm
      (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e -
        sourceShiftedLegendreL2HilbertEuclideanCompressionAmbient e M) ≤
      1 / (n : ℝ) ^ 20 := by
    calc
      _ ≤ sourceInitialAmplitudeDirectTaylorRemainderH10JetHSNorm
          (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
          (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 M hM :=
        euclideanBasisHilbertSchmidtNorm_sourceInitialAmplitude_sub_compression_le_H10JetHSNorm
          e M hM
      _ = sourceInitialAmplitudeDirectTaylorRemainderH10JetOperatorHSNorm e M hM :=
        (sourceInitialAmplitudeDirectTaylorRemainderH10JetOperatorHSNorm_eq e M hM).symm
      _ ≤ initializationDirectTaylorH10CauchyRemainderEnvelope
          n r N energyBound meshError W M :=
        initializationDirectTaylorH10CauchyEnvironmentEvent_remainderHSNorm_le
          N nodeBound energyBound biasBound meshError W e hN hcauchyEnvironment M hM
      _ ≤ 1 / (n : ℝ) ^ 20 := henvelope
  have hresidual : ‖initialResidualOffsetL2 e target.eval
      target.continuous_eval‖ ≤ B + target.coefficientSum :=
    target.norm_initialResidualOffsetL2_le_fullEntry B A W H z hfull
  have hsourceBound : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ≤
      (n : ℝ) ^ 3 := le_of_lt (not_le.mp hsource)
  have hrow (k : Fin n) :
      ∑ i, |(decodeInitialization z).1.outerWeight k i| ≤ (r : ℝ) * W :=
    fullEntryEvent_decoded_outerWeight_row_sum_le B A W H z hfull k
  exact norm_initializationPostFirstKickActualZeroCutoffComplementErrorField_le_inverseNinth
    target hn (n : ℝ) expansion tau z (B + target.coefficientSum)
      ((n : ℝ) ^ 3) ((r : ℝ) * W) hwidth hTail hamplitude hresidual
      hsourceBound (mul_nonneg (Nat.cast_nonneg r) hW) hrow hrowKick hstack

/-- The literal zero-cutoff actual-map exceedance event. -/
def initializationZeroCutoffActualMapTailEvent
    (n r M : ℕ) (target : RealTrigPolynomial) (expansion tau radius : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  {z | radius < ‖initializationPostFirstKickActualHighSmallComplementErrorField
    target (etaKick n r expansion) z
    ((sourceActualCompressionStrictHighProjectionMatrix (M := M)
      (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z))
    ((sourceActualCompressionStrictHighProjectionMatrix (M := M)
      (nonAmplitudeEnvironmentTuple n r z) 0).toEuclideanLin
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z) -
        (sourceActualCompressionStrictHighProjectionMatrix (M := M)
          (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z))
    ((sourceActualCompressionStrictHighComplementMatrix (M := M)
      (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z))‖}

/-- The ninth-power map-field failure is charged only to the four existing
good-event failures. The scalar row/kick and source-stack caps are uniform
deterministic inputs, not extra random events. -/
theorem measureReal_initializationZeroCutoffActualMapTailEvent_le_rawFailures
    (target : RealTrigPolynomial) {n r M N : ℕ} (hn : n ≠ 0)
    (hwidth : 2 ≤ (n : ℝ)) (hN : 0 < N) (hM : 10 ≤ M)
    (expansion tau B A W H nodeBound energyBound biasBound meshError : ℝ)
    (hW : 0 ≤ W)
    (henvelope : initializationDirectTaylorH10CauchyRemainderEnvelope
      n r N energyBound meshError W M ≤ 1 / (n : ℝ) ^ 20)
    (hrowKick : ((r : ℝ) * W) * (Real.sqrt (r : ℝ) * |expansion|) ≤
      (n : ℝ) ^ 4)
    (hstack : (B + target.coefficientSum) +
      2 * ((n : ℝ) ^ 3 + (n : ℝ) * (1 / (n : ℝ) ^ 20)) +
        (n : ℝ) * (1 / (n : ℝ) ^ 20) ≤ (n : ℝ) ^ 4) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      (initializationZeroCutoffActualMapTailEvent n r M target expansion tau
        (1 / (n : ℝ) ^ 9)) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (fullEntryEvent n r B A W H)ᶜ +
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent
          n r 7 N nodeBound energyBound biasBound meshError W)ᶜ +
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationSourceInitialAmplitudeL2HilbertTailEvent n r ((n : ℝ) ^ 3)) +
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        {z | (n : ℝ) < ‖initializationStandardizedOutputAmplitudeEuclideanVector n r z‖} := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let F := fullEntryEvent n r B A W H
  let C := initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent
    n r 7 N nodeBound energyBound biasBound meshError W
  let S := initializationSourceInitialAmplitudeL2HilbertTailEvent n r ((n : ℝ) ^ 3)
  let E : Set (InitializationCoordinate n r → ℝ) :=
    {z | (n : ℝ) < ‖initializationStandardizedOutputAmplitudeEuclideanVector n r z‖}
  let T := initializationZeroCutoffActualMapTailEvent n r M target expansion tau
    (1 / (n : ℝ) ^ 9)
  have hcover : T ⊆ Fᶜ ∪ (Cᶜ ∪ (S ∪ E)) := by
    intro z hz
    by_cases hf : z ∈ F
    · by_cases hc : z ∈ C
      · by_cases hs : z ∈ S
        · exact Or.inr (Or.inr (Or.inl hs))
        · by_cases he : z ∈ E
          · exact Or.inr (Or.inr (Or.inr he))
          · have ha : ‖initializationStandardizedOutputAmplitudeEuclideanVector n r z‖ ≤
                (n : ℝ) := le_of_not_gt he
            have hbound :=
              norm_initializationPostFirstKickActualZeroCutoffComplementErrorField_le_of_goodEvents
                target hn hwidth hN hM expansion tau B A W H nodeBound energyBound
                  biasBound meshError z hf hc hs ha hW henvelope hrowKick hstack
            exact False.elim ((not_lt_of_ge hbound) hz)
      · exact Or.inr (Or.inl hc)
    · exact Or.inl hf
  change μ.real T ≤ μ.real Fᶜ + μ.real Cᶜ + μ.real S + μ.real E
  calc
    μ.real T ≤ μ.real (Fᶜ ∪ (Cᶜ ∪ (S ∪ E))) := measureReal_mono hcover
    _ ≤ μ.real Fᶜ + μ.real (Cᶜ ∪ (S ∪ E)) := measureReal_union_le _ _
    _ ≤ μ.real Fᶜ + (μ.real Cᶜ + μ.real (S ∪ E)) := by
      gcongr
      exact measureReal_union_le _ _
    _ ≤ μ.real Fᶜ + (μ.real Cᶜ + (μ.real S + μ.real E)) := by
      gcongr
      exact measureReal_union_le _ _
    _ = μ.real Fᶜ + μ.real Cᶜ + μ.real S + μ.real E := by ring

#print axioms
  norm_initializationPostFirstKickActualZeroCutoffComplementErrorField_le_of_goodEvents
#print axioms measureReal_initializationZeroCutoffActualMapTailEvent_le_rawFailures

end

end MMNNTrain
