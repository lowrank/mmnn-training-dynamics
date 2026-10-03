import MMNNTrain.Initialization.Compression.Spectral.InitializationAdaptiveCutoffBandCoreHSEventCauchyBound
import MMNNTrain.Initialization.Compression.Spectral.InitializationAdaptiveCutoffBandCoreHSEventMeasurable
import MMNNTrain.Initialization.Compression.Spectral.InitializationAdaptiveCutoffBandFiniteRankInitialBoundsTail
import MMNNTrain.Initialization.Compression.Spectral.InitializationAdaptiveCutoffBandRowEnvelope
import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationCauchyEnvironmentInvariance

/-!
# Cauchy-to-Hilbert--Schmidt event transport at a rank-sized exposure

The lower-cutoff exposure is evaluated on the actual sample, where its
projected amplitude has the needed fixed-point identity by construction.
The Cauchy environment event and the four exposed scalar/row bounds then
place that sample in the conditional Gaussian Hilbert--Schmidt event.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The actual lower-cutoff exposure satisfies the conditional Hilbert--Schmidt
event on the Cauchy environment and four-bound event. -/
theorem mem_initializationAdaptiveCutoffBandCoreHSEvent_of_actual_cauchy_bounds
    {n r M : ℕ} {target : RealTrigPolynomial} {tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (expansion : ℝ)
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target (etaKick n r expansion) M tau mu hmu shell dimensionBound covarianceError)
    (hreference : condition.referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target (etaKick n r expansion))
    (N : ℕ) (nodeBound energyBound biasBound meshError W : ℝ)
    (hN : 0 < N) (hM : 10 ≤ M) (hn : n ≠ 0) (hW : 0 ≤ W)
    (sigma lowerRadius D H L : ℝ) (htau : 0 ≤ tau) (hcutoff : sigma ^ 2 ≤ tau ^ 2)
    (z : InitializationCoordinate n r → ℝ)
    (hcauchy : nonAmplitudeEnvironmentTuple n r z ∈
      initializationDirectTaylorH10CauchyEnvironmentEvent
        n r N nodeBound energyBound biasBound meshError W)
    (hbounds :
      (nonAmplitudeEnvironmentTuple n r z,
        (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
          (M := M) (nonAmplitudeEnvironmentTuple n r z) (sigma ^ 2)).toEuclideanLin
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)) ∈
        initializationAdaptiveCutoffBandInitialBoundsRowEvent n r M target.eval
          target.continuous_eval tau lowerRadius H D L) :
    (nonAmplitudeEnvironmentTuple n r z,
      (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
        (M := M) (nonAmplitudeEnvironmentTuple n r z) (sigma ^ 2)).toEuclideanLin
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)) ∈
      initializationAdaptiveCutoffBandCoreHSEvent condition sigma
        (L * (Real.sqrt (r : ℝ) * |expansion| *
          (2 * ((initializationDirectTaylorH10CauchyRemainderEnvelope
            n r N energyBound meshError W M + tau) * lowerRadius) *
            (D + 2 * H +
              (initializationDirectTaylorH10CauchyRemainderEnvelope
                n r N energyBound meshError W M + tau) * lowerRadius)))) := by
  rcases hbounds with ⟨⟨⟨hlower, hhigh⟩, hresidual⟩, hrow⟩
  exact mem_initializationAdaptiveCutoffBandCoreHSEvent_of_cauchyEnvironment_candidate_bounds
    expansion condition hreference N nodeBound energyBound biasBound meshError W
    (nonAmplitudeEnvironmentTuple n r z) hN hcauchy hM hn hW
    sigma lowerRadius D H L htau hcutoff
    (initializationStandardizedOutputAmplitudeEuclideanVector n r z)
    hlower hresidual hhigh (by
      have hWrow : 0 ≤ L := by
        have hrow0 := hrow ⟨0, Nat.pos_of_ne_zero hn⟩
        exact (Finset.sum_nonneg fun i _ ↦ abs_nonneg _).trans hrow0
      exact hWrow) hrow

/-- The conditional Hilbert--Schmidt event can fail only if the Cauchy
environment or one of the four exposed scalar/row bounds fails. -/
theorem measure_map_initializationAdaptiveCutoffBandCoreHSEvent_compl_le_cauchy_bounds
    {n r M : ℕ} {target : RealTrigPolynomial} {tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (expansion : ℝ)
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target (etaKick n r expansion) M tau mu hmu shell dimensionBound covarianceError)
    (hreference : condition.referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target (etaKick n r expansion))
    (N : ℕ) (nodeBound energyBound biasBound meshError W : ℝ)
    (hN : 0 < N) (hM : 10 ≤ M) (hn : n ≠ 0) (hW : 0 ≤ W)
    (sigma lowerRadius D H L : ℝ) (htau : 0 ≤ tau) (hcutoff : sigma ^ 2 ≤ tau ^ 2)
    (hlower : 0 ≤ lowerRadius) (hD : 0 ≤ D) (hH : 0 ≤ H) (hL : 0 ≤ L) :
    let rho := L * (Real.sqrt (r : ℝ) * |expansion| *
      (2 * ((initializationDirectTaylorH10CauchyRemainderEnvelope
        n r N energyBound meshError W M + tau) * lowerRadius) *
        (D + 2 * H +
          (initializationDirectTaylorH10CauchyRemainderEnvelope
            n r N energyBound meshError W M + tau) * lowerRadius)))
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M sigma)
      (initializationAdaptiveCutoffBandCoreHSEvent condition sigma rho)ᶜ ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent
          n r 7 N nodeBound energyBound biasBound meshError W)ᶜ +
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationActualStrictEnvironmentHigh (n := n) (r := r) M sigma)
        (initializationAdaptiveCutoffBandInitialBoundsRowEvent n r M target.eval
          target.continuous_eval tau lowerRadius H D L)ᶜ := by
  dsimp only
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := initializationActualStrictEnvironmentHigh (n := n) (r := r) M sigma
  let G := initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent
    n r 7 N nodeBound energyBound biasBound meshError W
  let A := initializationAdaptiveCutoffBandInitialBoundsRowEvent n r M target.eval
    target.continuous_eval tau lowerRadius H D L
  let rho := L * (Real.sqrt (r : ℝ) * |expansion| *
    (2 * ((initializationDirectTaylorH10CauchyRemainderEnvelope
      n r N energyBound meshError W M + tau) * lowerRadius) *
      (D + 2 * H +
        (initializationDirectTaylorH10CauchyRemainderEnvelope
          n r N energyBound meshError W M + tau) * lowerRadius)))
  have hX : Measurable X := measurable_initializationActualStrictEnvironmentHigh n r M sigma
  have hHS : MeasurableSet (initializationAdaptiveCutoffBandCoreHSEvent condition sigma rho) :=
    measurableSet_initializationAdaptiveCutoffBandCoreHSEvent condition sigma rho
      (by
        have hrem : 0 ≤ initializationDirectTaylorH10CauchyRemainderEnvelope
            n r N energyBound meshError W M := by
          unfold initializationDirectTaylorH10CauchyRemainderEnvelope
          exact Real.sqrt_nonneg _
        unfold rho
        positivity)
  have hA : MeasurableSet A :=
    measurableSet_initializationAdaptiveCutoffBandInitialBoundsRowEvent
      n r M target.eval target.continuous_eval tau lowerRadius H D L
  have hsubset : X ⁻¹' (initializationAdaptiveCutoffBandCoreHSEvent condition sigma rho)ᶜ ⊆
      Gᶜ ∪ X ⁻¹' Aᶜ := by
    intro z hz
    by_cases hgood : z ∈ G
    · have hcauchy : nonAmplitudeEnvironmentTuple n r z ∈
          initializationDirectTaylorH10CauchyEnvironmentEvent
            n r N nodeBound energyBound biasBound meshError W :=
        mem_initializationDirectTaylorH10CauchyEnvironmentEvent_of_rawGoodEvent
          N nodeBound energyBound biasBound meshError W z hgood
      by_cases hbounds : X z ∈ A
      · exfalso
        apply hz
        exact mem_initializationAdaptiveCutoffBandCoreHSEvent_of_actual_cauchy_bounds
          expansion condition hreference N nodeBound energyBound biasBound meshError W
          hN hM hn hW sigma lowerRadius D H L htau hcutoff z hcauchy hbounds
      · exact Or.inr hbounds
    · exact Or.inl hgood
  calc
    (μ.map X) (initializationAdaptiveCutoffBandCoreHSEvent condition sigma rho)ᶜ =
        μ (X ⁻¹' (initializationAdaptiveCutoffBandCoreHSEvent condition sigma rho)ᶜ) :=
      Measure.map_apply hX hHS.compl
    _ ≤ μ (Gᶜ ∪ X ⁻¹' Aᶜ) :=
      measure_mono hsubset
    _ ≤ μ Gᶜ + μ (X ⁻¹' Aᶜ) :=
      measure_union_le _ _
    _ = μ Gᶜ + (μ.map X) Aᶜ := by
      rw [Measure.map_apply hX hA.compl]

#print axioms mem_initializationAdaptiveCutoffBandCoreHSEvent_of_actual_cauchy_bounds
#print axioms measure_map_initializationAdaptiveCutoffBandCoreHSEvent_compl_le_cauchy_bounds

/-- At the finite-rank lower radius, the conditional Hilbert--Schmidt event
has a raw failure ledger consisting only of the Cauchy event, the allocated
lower-amplitude failure, and the literal high-source, bias, and row tails. -/
theorem measureReal_map_initializationAdaptiveCutoffBandCoreHSEvent_compl_le_rankSizedRawTails
    {n r M : ℕ} {target : RealTrigPolynomial} {tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (expansion : ℝ)
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target (etaKick n r expansion) M tau mu hmu shell dimensionBound covarianceError)
    (hreference : condition.referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target (etaKick n r expansion))
    (N : ℕ) (nodeBound energyBound biasBound meshError W : ℝ)
    (hN : 0 < N) (hM : 10 ≤ M) (hn : n ≠ 0) (hW : 0 ≤ W)
    (sigma B highRadius rowRadius entryRadius : ℝ)
    (htau : 0 ≤ tau) (hcutoff : sigma ^ 2 ≤ tau ^ 2)
    (hB : 0 ≤ B) (hhigh : 0 ≤ highRadius) (hrow : 0 ≤ rowRadius)
    (hrowRadius : (r : ℝ) * entryRadius ≤ rowRadius)
    {delta : ℝ} (hdelta : 0 < delta) (hdeltaOne : delta ≤ 1) :
    let lowerRadius := initializationLowerCutoffFiniteRankGaussianRadius r M delta
    let D := B + ‖continuousTargetL2 target.eval target.continuous_eval‖
    let rho := rowRadius * (Real.sqrt (r : ℝ) * |expansion| *
      (2 * ((initializationDirectTaylorH10CauchyRemainderEnvelope
        n r N energyBound meshError W M + tau) * lowerRadius) *
        (D + 2 * highRadius +
          (initializationDirectTaylorH10CauchyRemainderEnvelope
            n r N energyBound meshError W M + tau) * lowerRadius)))
    ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M sigma)).real
      (initializationAdaptiveCutoffBandCoreHSEvent condition sigma rho)ᶜ ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent
          n r 7 N nodeBound energyBound biasBound meshError W)ᶜ +
        delta +
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          (initializationActualStrictHighSourceTailEvent n r M tau highRadius) +
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          (outputBiasAbsTailEvent n r B) +
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          (outerWeightMatrixAbsTailEvent n r entryRadius) := by
  dsimp only
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let ν : Measure (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) :=
    μ.map (initializationActualStrictEnvironmentHigh (n := n) (r := r) M sigma)
  let G := initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent
    n r 7 N nodeBound energyBound biasBound meshError W
  let lowerRadius := initializationLowerCutoffFiniteRankGaussianRadius r M delta
  let D := B + ‖continuousTargetL2 target.eval target.continuous_eval‖
  let initial := initializationAdaptiveCutoffBandInitialBoundsEvent n r M target.eval
    target.continuous_eval tau lowerRadius highRadius D
  let row := initializationAdaptiveCutoffBandRowEnvelopeEvent n r rowRadius
  let joint := initializationAdaptiveCutoffBandInitialBoundsRowEvent n r M target.eval
    target.continuous_eval tau lowerRadius highRadius D rowRadius
  let rho := rowRadius * (Real.sqrt (r : ℝ) * |expansion| *
    (2 * ((initializationDirectTaylorH10CauchyRemainderEnvelope
      n r N energyBound meshError W M + tau) * lowerRadius) *
      (D + 2 * highRadius +
        (initializationDirectTaylorH10CauchyRemainderEnvelope
          n r N energyBound meshError W M + tau) * lowerRadius)))
  have hlower : 0 ≤ lowerRadius := by
    unfold lowerRadius initializationLowerCutoffFiniteRankGaussianRadius
    positivity
  have hD : 0 ≤ D := by
    dsimp only [D]
    positivity
  have hHSenn : ν (initializationAdaptiveCutoffBandCoreHSEvent condition sigma rho)ᶜ ≤
      μ Gᶜ + ν jointᶜ := by
    simpa only [μ, ν, G, joint, rho, lowerRadius, D] using
      measure_map_initializationAdaptiveCutoffBandCoreHSEvent_compl_le_cauchy_bounds
        expansion condition hreference N nodeBound energyBound biasBound meshError W
        hN hM hn hW sigma lowerRadius D highRadius rowRadius htau hcutoff
        hlower hD hhigh hrow
  have hHSreal : ν.real (initializationAdaptiveCutoffBandCoreHSEvent condition sigma rho)ᶜ ≤
      μ.real Gᶜ + ν.real jointᶜ := by
    have h := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hHSenn
    change (ν (initializationAdaptiveCutoffBandCoreHSEvent condition sigma rho)ᶜ).toReal ≤
      (μ Gᶜ + ν jointᶜ).toReal at h
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h
    exact h
  have hJointENN : ν jointᶜ ≤ ν initialᶜ + ν rowᶜ := by
    simpa only [joint, initial, row] using
      measure_initializationAdaptiveCutoffBandInitialBoundsRowEvent_compl_le
        ν target.eval target.continuous_eval tau lowerRadius highRadius D rowRadius
  have hJointReal : ν.real jointᶜ ≤ ν.real initialᶜ + ν.real rowᶜ := by
    have h := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hJointENN
    change (ν jointᶜ).toReal ≤ (ν initialᶜ + ν rowᶜ).toReal at h
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h
    exact h
  have hInitial : ν.real initialᶜ ≤
      delta + μ.real (initializationActualStrictHighSourceTailEvent
        n r M tau highRadius) + μ.real (outputBiasAbsTailEvent n r B) := by
    simpa only [ν, μ, initial, lowerRadius, D] using
      measureReal_map_initializationAdaptiveCutoffBandInitialBoundsEvent_compl_le_finiteRank
        hn sigma tau highRadius B hdelta hdeltaOne hcutoff
        target.eval target.continuous_eval
  have hRowENN : ν rowᶜ ≤ μ (outerWeightMatrixAbsTailEvent n r entryRadius) := by
    simpa only [ν, μ, row] using
      measure_map_initializationAdaptiveCutoffBandRowEnvelopeEvent_compl_le_outerWeightMatrixTail
        (M := M) sigma rowRadius entryRadius hrowRadius
  have hRow : ν.real rowᶜ ≤ μ.real (outerWeightMatrixAbsTailEvent n r entryRadius) := by
    have h := ENNReal.toReal_mono (measure_ne_top _ _) hRowENN
    exact h
  linarith

#print axioms measureReal_map_initializationAdaptiveCutoffBandCoreHSEvent_compl_le_rankSizedRawTails

end

end MMNNTrain
