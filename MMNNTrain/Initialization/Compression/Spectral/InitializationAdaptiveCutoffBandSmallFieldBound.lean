import MMNNTrain.Initialization.Compression.Spectral.InitializationAdaptiveComplementErrorThreeWaySplit
import MMNNTrain.Initialization.Compression.Spectral.InitializationAdaptiveCutoffBandCoreHSEventSourceBound
import MMNNTrain.Initialization.Compression.Spectral.InitializationAdaptiveCutoffBandRankSizedHSEventTail

/-!
# Pointwise bound for the adaptive cutoff-band small field

The same finite-rank source and candidate bounds used for the cutoff-band
Hilbert--Schmidt event also bound the small field itself. The band vector is
the strict-high complement of the lower cutoff, so its Euclidean norm is no
larger than the exposed lower-cutoff amplitude radius.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- Source approximation, lower-amplitude, high-source, residual, and row
bounds control the actual small-sector field with the lower-cutoff radius. -/
theorem norm_initializationPostFirstKickHighSmallSmallErrorField_cutoffBand_le
    {n r M : ℕ} (target : RealTrigPolynomial) (hn : n ≠ 0)
    (expansion : ℝ) (e : NonAmplitudeEnvironment n r)
    (xi : InitialAmplitudeEuclideanSpace n) (sigma tau compressionError lowerRadius D H L : ℝ)
    (htau : 0 ≤ tau) (hcutoff : sigma ^ 2 ≤ tau ^ 2)
    (hTail : euclideanBasisHilbertSchmidtNorm
      (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e -
        sourceShiftedLegendreL2HilbertEuclideanCompressionAmbient e M) ≤ compressionError)
    (hlower : ‖(sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
      (M := M) e (sigma ^ 2)).toEuclideanLin xi‖ ≤ lowerRadius)
    (hD : ‖initialResidualOffsetL2 e target.eval target.continuous_eval‖ ≤ D)
    (hH : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
      ((sourceActualCompressionStrictHighProjectionMatrix (M := M) e tau).toEuclideanLin
        ((sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
          (M := M) e (sigma ^ 2)).toEuclideanLin xi))‖ ≤ H)
    (hL : 0 ≤ L)
    (hrow : ∀ k : Fin n,
      ∑ i, |(decodeInitialization
        (initializationPostFirstKickStrictFrozenHighSample e
          ((sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
            (M := M) e (sigma ^ 2)).toEuclideanLin xi))).1.outerWeight k i| ≤ L) :
    let high := (sourceActualCompressionStrictHighProjectionMatrix (M := M) e tau).toEuclideanLin xi
    let small := sourceActualCompressionStrictCutoffBandVector (M := M) e tau (sigma ^ 2) xi
    let E := (compressionError + tau) * lowerRadius
    let rho := L * (Real.sqrt (r : ℝ) * |expansion| * (2 * E * (D + 2 * H + E)))
    ‖initializationPostFirstKickHighSmallSmallErrorField target
      (etaKick n r expansion) e high small‖ ≤ lowerRadius * rho := by
  dsimp only
  let lower : InitialAmplitudeEuclideanSpace n :=
    (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
      (M := M) e (sigma ^ 2)).toEuclideanLin xi
  let high : InitialAmplitudeEuclideanSpace n :=
    (sourceActualCompressionStrictHighProjectionMatrix (M := M) e tau).toEuclideanLin xi
  let small : InitialAmplitudeEuclideanSpace n :=
    sourceActualCompressionStrictCutoffBandVector (M := M) e tau (sigma ^ 2) xi
  let E := (compressionError + tau) * lowerRadius
  let rho := L * (Real.sqrt (r : ℝ) * |expansion| * (2 * E * (D + 2 * H + E)))
  have hcompressionError : 0 ≤ compressionError := (norm_nonneg _).trans hTail
  have hlowerNonneg : 0 ≤ lowerRadius := (norm_nonneg _).trans hlower
  have hDnonneg : 0 ≤ D := (norm_nonneg _).trans hD
  have hHnonneg : 0 ≤ H := (norm_nonneg _).trans hH
  have hEnonneg : 0 ≤ E := mul_nonneg (add_nonneg hcompressionError htau) hlowerNonneg
  have hrho : 0 ≤ rho := by dsimp only [rho]; positivity
  have hhigh : high =
      (sourceActualCompressionStrictHighProjectionMatrix (M := M) e tau).toEuclideanLin
        lower := by
    dsimp only [high, lower]
    exact (sourceActualCompressionStrictHighProjection_apply_lowerCutoffProjection_eq
      (M := M) e hcutoff xi).symm
  have hsmall : small = lower - high := by
    dsimp only [small, lower, high, sourceActualCompressionStrictCutoffBandVector]
  have hsum : high + small = lower := by rw [hsmall]; abel
  have hsmallSource :
      ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e small‖ ≤ E := by
    have hband := norm_sourceInitialAmplitude_cutoffBand_le_add_tau_mul_lowerCutoff
      (M := M) e htau hcutoff hTail xi
    change ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e small‖ ≤
      (compressionError + tau) * ‖lower‖ at hband
    calc
      ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e small‖ ≤
          (compressionError + tau) * ‖lower‖ := hband
      _ ≤ E := mul_le_mul_of_nonneg_left hlower (add_nonneg hcompressionError htau)
  have hsmallNorm : ‖small‖ ≤ lowerRadius := by
    have hband := sourceActualCompressionCutoffBand_apply_eq_strictHighComplement_lowerCutoff
      (M := M) e hcutoff xi
    calc
      ‖small‖ = ‖(sourceActualCompressionStrictHighComplementMatrix
          (M := M) e tau).toEuclideanLin lower‖ := by
            rw [← hband]
            rfl
      _ ≤ ‖lower‖ := norm_sourceActualCompressionStrictHighComplement_apply_le e tau lower
      _ ≤ lowerRadius := hlower
  have hfeature : euclideanBasisHilbertSchmidtNorm
      (initializationPostFirstKickHighSmallFeatureMap target (etaKick n r expansion)
        e high small -
        initializationPostFirstKickStrictReferenceCandidateFeatureMap target
          (etaKick n r expansion) e high) ≤ rho := by
    apply postKickHighSmallFeatureMapHS_sub_candidate_le target hn expansion
      e high small D H E L hD
    · simpa only [hhigh, lower] using hH
    · exact hsmallSource
    · exact hL
    · simpa only [hsum, lower] using hrow
  calc
    ‖initializationPostFirstKickHighSmallSmallErrorField target
        (etaKick n r expansion) e high small‖ ≤ ‖small‖ * rho :=
      norm_initializationPostFirstKickHighSmallSmallErrorField_le_of_hs
        target (etaKick n r expansion) rho e high small hfeature
    _ ≤ lowerRadius * rho := mul_le_mul_of_nonneg_right hsmallNorm hrho

/-- On the same exposed Cauchy and four-bound event used by the null-field
tail, the small-sector field is bounded without an additional random event. -/
theorem norm_initializationPostFirstKickHighSmallSmallErrorField_le_of_cauchy_initialBounds
    {n r M : ℕ} (target : RealTrigPolynomial) (hn : n ≠ 0)
    (expansion : ℝ) (e : NonAmplitudeEnvironment n r)
    (xi : InitialAmplitudeEuclideanSpace n)
    (N : ℕ) (hN : 0 < N) (hM : 10 ≤ M)
    (nodeBound energyBound biasBound meshError W : ℝ)
    (sigma tau lowerRadius D H L : ℝ)
    (htau : 0 ≤ tau) (hcutoff : sigma ^ 2 ≤ tau ^ 2) (hL : 0 ≤ L)
    (hcauchy : e ∈ initializationDirectTaylorH10CauchyEnvironmentEvent
      n r N nodeBound energyBound biasBound meshError W)
    (hbounds :
      (e, (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
        (M := M) e (sigma ^ 2)).toEuclideanLin xi) ∈
      initializationAdaptiveCutoffBandInitialBoundsRowEvent n r M target.eval
        target.continuous_eval tau lowerRadius H D L) :
    let high := (sourceActualCompressionStrictHighProjectionMatrix (M := M) e tau).toEuclideanLin xi
    let small := sourceActualCompressionStrictCutoffBandVector (M := M) e tau (sigma ^ 2) xi
    let compressionError :=
      initializationDirectTaylorH10CauchyRemainderEnvelope n r N energyBound meshError W M
    let E := (compressionError + tau) * lowerRadius
    let rho := L * (Real.sqrt (r : ℝ) * |expansion| * (2 * E * (D + 2 * H + E)))
    ‖initializationPostFirstKickHighSmallSmallErrorField target
      (etaKick n r expansion) e high small‖ ≤ lowerRadius * rho := by
  rcases hbounds with ⟨⟨⟨hlower, hhigh⟩, hresidual⟩, hrow⟩
  apply norm_initializationPostFirstKickHighSmallSmallErrorField_cutoffBand_le
    target hn expansion e xi sigma tau
    (initializationDirectTaylorH10CauchyRemainderEnvelope n r N energyBound meshError W M)
    lowerRadius D H L htau hcutoff
  · calc
      euclideanBasisHilbertSchmidtNorm
          (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e -
            sourceShiftedLegendreL2HilbertEuclideanCompressionAmbient e M) ≤
          sourceInitialAmplitudeDirectTaylorRemainderH10JetHSNorm
            (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
            (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 M hM :=
        euclideanBasisHilbertSchmidtNorm_sourceInitialAmplitude_sub_compression_le_H10JetHSNorm
          e M hM
      _ = sourceInitialAmplitudeDirectTaylorRemainderH10JetOperatorHSNorm e M hM :=
        (sourceInitialAmplitudeDirectTaylorRemainderH10JetOperatorHSNorm_eq e M hM).symm
      _ ≤ initializationDirectTaylorH10CauchyRemainderEnvelope
          n r N energyBound meshError W M :=
        initializationDirectTaylorH10CauchyEnvironmentEvent_remainderHSNorm_le
          N nodeBound energyBound biasBound meshError W e hN hcauchy M hM
  · exact hlower
  · exact hresidual
  · exact hhigh
  · exact hL
  · exact hrow

/-- The literal small-field failure is covered by the same Cauchy and
exposed-bound failures already charged for the cutoff-band null field. -/
theorem measureReal_initializationPostFirstKickHighSmallSmallErrorField_cutoffBand_le
    {n r M : ℕ} (target : RealTrigPolynomial) (hn : n ≠ 0)
    (expansion : ℝ) (N : ℕ) (hN : 0 < N) (hM : 10 ≤ M)
    (nodeBound energyBound biasBound meshError W sigma tau lowerRadius D H L : ℝ)
    (htau : 0 ≤ tau) (hcutoff : sigma ^ 2 ≤ tau ^ 2) (hL : 0 ≤ L) :
    let X := initializationActualStrictEnvironmentHigh (n := n) (r := r) M sigma
    let G := initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent
      n r 7 N nodeBound energyBound biasBound meshError W
    let A := initializationAdaptiveCutoffBandInitialBoundsRowEvent n r M target.eval
      target.continuous_eval tau lowerRadius H D L
    let E := (initializationDirectTaylorH10CauchyRemainderEnvelope
      n r N energyBound meshError W M + tau) * lowerRadius
    let rho := L * (Real.sqrt (r : ℝ) * |expansion| * (2 * E * (D + 2 * H + E)))
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      {z | lowerRadius * rho < ‖initializationPostFirstKickHighSmallSmallErrorField
        target (etaKick n r expansion) (nonAmplitudeEnvironmentTuple n r z)
        ((sourceActualCompressionStrictHighProjectionMatrix (M := M)
          (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z))
        (sourceActualCompressionStrictCutoffBandVector (M := M)
          (nonAmplitudeEnvironmentTuple n r z) tau (sigma ^ 2)
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z))‖} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        Gᶜ +
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        X).real Aᶜ := by
  dsimp only
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := initializationActualStrictEnvironmentHigh (n := n) (r := r) M sigma
  let G := initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent
    n r 7 N nodeBound energyBound biasBound meshError W
  let A := initializationAdaptiveCutoffBandInitialBoundsRowEvent n r M target.eval
    target.continuous_eval tau lowerRadius H D L
  let E := (initializationDirectTaylorH10CauchyRemainderEnvelope
    n r N energyBound meshError W M + tau) * lowerRadius
  let rho := L * (Real.sqrt (r : ℝ) * |expansion| * (2 * E * (D + 2 * H + E)))
  let T : Set (InitializationCoordinate n r → ℝ) :=
    {z | lowerRadius * rho < ‖initializationPostFirstKickHighSmallSmallErrorField
      target (etaKick n r expansion) (nonAmplitudeEnvironmentTuple n r z)
      ((sourceActualCompressionStrictHighProjectionMatrix (M := M)
        (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z))
      (sourceActualCompressionStrictCutoffBandVector (M := M)
        (nonAmplitudeEnvironmentTuple n r z) tau (sigma ^ 2)
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z))‖}
  have hX : Measurable X := measurable_initializationActualStrictEnvironmentHigh n r M sigma
  have hA : MeasurableSet A :=
    measurableSet_initializationAdaptiveCutoffBandInitialBoundsRowEvent
      n r M target.eval target.continuous_eval tau lowerRadius H D L
  have hcover : T ⊆ Gᶜ ∪ X ⁻¹' Aᶜ := by
    intro z hz
    by_cases hG : z ∈ G
    · by_cases hAx : X z ∈ A
      · have hcauchy : nonAmplitudeEnvironmentTuple n r z ∈
            initializationDirectTaylorH10CauchyEnvironmentEvent
              n r N nodeBound energyBound biasBound meshError W :=
          mem_initializationDirectTaylorH10CauchyEnvironmentEvent_of_rawGoodEvent
            N nodeBound energyBound biasBound meshError W z hG
        have hbound :=
          norm_initializationPostFirstKickHighSmallSmallErrorField_le_of_cauchy_initialBounds
            target hn expansion (nonAmplitudeEnvironmentTuple n r z)
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z)
            N hN hM nodeBound energyBound biasBound meshError W
            sigma tau lowerRadius D H L htau hcutoff hL hcauchy
            (by simpa only [X, A, initializationActualStrictEnvironmentHigh,
              sourceActualCompressionStrictProjectedAmplitudePair_eq_toEuclideanLin,
              sourceActualCompressionStrictHighProjectionMatrix] using hAx)
        exact False.elim ((not_lt_of_ge (by simpa only [E, rho] using hbound)) hz)
      · exact Or.inr hAx
    · exact Or.inl hG
  change μ.real T ≤ μ.real Gᶜ + (μ.map X).real Aᶜ
  have hmap : (μ.map X).real Aᶜ = μ.real (X ⁻¹' Aᶜ) :=
    congrArg ENNReal.toReal (Measure.map_apply hX hA.compl)
  calc
    μ.real T ≤ μ.real (Gᶜ ∪ X ⁻¹' Aᶜ) := measureReal_mono hcover
    _ ≤ μ.real Gᶜ + μ.real (X ⁻¹' Aᶜ) := measureReal_union_le _ _
    _ = μ.real Gᶜ + (μ.map X).real Aᶜ := by
      rw [hmap]

#print axioms norm_initializationPostFirstKickHighSmallSmallErrorField_cutoffBand_le
#print axioms norm_initializationPostFirstKickHighSmallSmallErrorField_le_of_cauchy_initialBounds
#print axioms measureReal_initializationPostFirstKickHighSmallSmallErrorField_cutoffBand_le

end

end MMNNTrain
