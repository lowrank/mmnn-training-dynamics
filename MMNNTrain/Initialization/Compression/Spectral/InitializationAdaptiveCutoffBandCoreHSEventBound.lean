import MMNNTrain.Initialization.Compression.Spectral.InitializationAdaptiveCutoffBandCoreFiberMarkovTail
import MMNNTrain.Initialization.Compression.Spectral.InitializationAdaptiveFeatureMapThreeWaySplit

/-!
The deterministic Hilbert--Schmidt good-event bound for the continuous cutoff
band.  The conditional Gaussian transport is already available; this module
identifies an economical source/high/small hypothesis that supplies its named
fiber event when the strict reference is the literal frozen candidate.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- Source, high/small, and row-envelope bounds place a lower-cutoff fiber in
the Hilbert--Schmidt event used by the cutoff-band conditional tail.  Right
composition by the lower-cutoff complement is contractive, so the existing
high-plus-small feature-map estimate is used without a new dimension factor. -/
theorem mem_initializationAdaptiveCutoffBandCoreHSEvent_of_candidate_bounds
    {n r M : ℕ} {target : RealTrigPolynomial} {tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (expansion : ℝ)
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target (etaKick n r expansion) M tau mu hmu shell dimensionBound covarianceError)
    (hreference : condition.referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target (etaKick n r expansion))
    (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r) (lower : InitialAmplitudeEuclideanSpace n)
    (sigma : ℝ) (D H E L : ℝ)
    (hD : ‖initialResidualOffsetL2 e target.eval target.continuous_eval‖ ≤ D)
    (hH : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
      ((sourceActualCompressionStrictHighProjectionMatrix
        (M := M) e tau).toEuclideanLin lower)‖ ≤ H)
    (hE : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
      (lower - (sourceActualCompressionStrictHighProjectionMatrix
        (M := M) e tau).toEuclideanLin lower)‖ ≤ E)
    (hL : 0 ≤ L)
    (hrow : ∀ k : Fin n,
      ∑ i, |(decodeInitialization
        (initializationPostFirstKickStrictFrozenHighSample e lower)).1.outerWeight k i| ≤ L) :
    (e, lower) ∈ initializationAdaptiveCutoffBandCoreHSEvent condition sigma
      (L * (Real.sqrt (r : ℝ) * |expansion| * (2 * E * (D + 2 * H + E)))) := by
  let high : InitialAmplitudeEuclideanSpace n :=
    (sourceActualCompressionStrictHighProjectionMatrix (M := M) e tau).toEuclideanLin lower
  let small : InitialAmplitudeEuclideanSpace n := lower - high
  have hsum : high + small = lower := by
    dsimp only [small]
    abel
  have hfeature : euclideanBasisHilbertSchmidtNorm
      (initializationPostFirstKickStrictReferenceCandidateFeatureMap target
        (etaKick n r expansion) e (high + small) -
        initializationPostFirstKickStrictReferenceCandidateFeatureMap target
          (etaKick n r expansion) e high) ≤
      L * (Real.sqrt (r : ℝ) * |expansion| * (2 * E * (D + 2 * H + E))) := by
    apply postKickHighSmallFeatureMapHS_sub_candidate_le target hn expansion e high small
      D H E L hD
    · simpa only [high] using hH
    · simpa only [small, high] using hE
    · exact hL
    · simpa only [hsum] using hrow
  have hcore : initializationAdaptiveCutoffBandCoreLinearMap condition (e, lower) =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target
        (etaKick n r expansion) e (high + small) -
        initializationPostFirstKickStrictReferenceCandidateFeatureMap target
          (etaKick n r expansion) e high := by
    change condition.referenceFeatureMap e lower - condition.referenceFeatureMap e high = _
    rw [hreference, ← hsum]
  change euclideanBasisHilbertSchmidtNorm
      ((initializationAdaptiveCutoffBandCoreLinearMap condition (e, lower)).comp
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
          (sourceActualCompressionStrictHighComplementMatrix (M := M) e sigma))) ≤ _
  rw [hcore]
  apply (euclideanBasisHilbertSchmidtNorm_comp_le_of_forall_norm_le _ _ ?_).trans hfeature
  intro x
  change ‖(sourceActualCompressionStrictHighComplementMatrix (M := M) e sigma).toEuclideanLin x‖ ≤
    ‖x‖
  exact norm_sourceActualCompressionStrictHighComplement_apply_le e sigma x

/-- Uniform candidate bounds on a measurable exposed-pair event give the
literal cutoff-band field tail.  Its sole non-Markov charge is exactly the
failure probability of that event under the lower-cutoff exposure law. -/
theorem measure_initializationAdaptiveCutoffBandCoreField_norm_ge_le_of_candidate_bounds_on
    {n r M : ℕ} {target : RealTrigPolynomial} {tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (expansion : ℝ)
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target (etaKick n r expansion) M tau mu hmu shell dimensionBound covarianceError)
    (hreference : condition.referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target (etaKick n r expansion))
    (hn : n ≠ 0) (sigma D H E L : ℝ)
    (A : Set (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n))
    (hA : MeasurableSet A)
    (hD : ∀ x ∈ A, ‖initialResidualOffsetL2 x.1 target.eval target.continuous_eval‖ ≤ D)
    (hH : ∀ x ∈ A, ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap x.1
      ((sourceActualCompressionStrictHighProjectionMatrix
        (M := M) x.1 tau).toEuclideanLin x.2)‖ ≤ H)
    (hE : ∀ x ∈ A, ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap x.1
      (x.2 - (sourceActualCompressionStrictHighProjectionMatrix
        (M := M) x.1 tau).toEuclideanLin x.2)‖ ≤ E)
    (hL : 0 ≤ L)
    (hrow : ∀ x ∈ A, ∀ k : Fin n,
      ∑ i, |(decodeInitialization
        (initializationPostFirstKickStrictFrozenHighSample x.1 x.2)).1.outerWeight k i| ≤ L)
    {radius : ℝ} (hradius : 0 < radius) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | radius ≤ ‖initializationAdaptiveCutoffBandCoreField condition sigma z‖} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (fun z : InitializationCoordinate n r → ℝ ↦
          (nonAmplitudeEnvironmentTuple n r z,
            (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
              (M := M) (nonAmplitudeEnvironmentTuple n r z) (sigma ^ 2)).toEuclideanLin
                (initializationStandardizedOutputAmplitudeEuclideanVector n r z))) Aᶜ +
        ENNReal.ofReal
          ((1 / 3 : ℝ) *
            (L * (Real.sqrt (r : ℝ) * |expansion| * (2 * E * (D + 2 * H + E)))) ^ 2 /
              radius ^ 2) := by
  apply measure_initializationAdaptiveCutoffBandCoreField_norm_ge_le_of_kernel_on
    condition hn sigma radius A hA
    (ENNReal.ofReal ((1 / 3 : ℝ) *
      (L * (Real.sqrt (r : ℝ) * |expansion| * (2 * E * (D + 2 * H + E)))) ^ 2 / radius ^ 2))
  intro x hx
  apply initialization_adaptiveCutoffBandCore_fiber_markov_tail_of_mem_hsEvent
    condition hn x.1 x.2 sigma
      (L * (Real.sqrt (r : ℝ) * |expansion| * (2 * E * (D + 2 * H + E)))) hradius
  exact mem_initializationAdaptiveCutoffBandCoreHSEvent_of_candidate_bounds expansion condition
    hreference hn x.1 x.2 sigma D H E L (hD x hx) (hH x hx) (hE x hx) hL (hrow x hx)

end

end MMNNTrain
