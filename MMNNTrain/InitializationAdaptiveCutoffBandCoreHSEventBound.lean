import MMNNTrain.InitializationAdaptiveCutoffBandConditionalTail
import MMNNTrain.InitializationAdaptiveFeatureMapThreeWaySplit

/-!
The deterministic Hilbert--Schmidt good-event bound for the continuous cutoff
band.  The conditional Gaussian transport is already available; this module
identifies an economical source/high/small hypothesis that supplies its named
fiber event when the strict reference is the literal frozen candidate.
-/

namespace MMNNTrain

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

end

end MMNNTrain
