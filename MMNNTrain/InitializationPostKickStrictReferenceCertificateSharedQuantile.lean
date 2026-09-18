import MMNNTrain.InitializationPostKickStrictReferenceCertificateZeroCutoff
import MMNNTrain.InitializationPostKickStrictReferenceGoodEventSharedQuantile

/-!
The fully calibrated zero-cutoff strict-reference certificate.

This composes the normalized effective-dimension bound, zero-cutoff tail
reduction, and shared full-entry Gaussian quantile.  The remaining inputs are
only the Taylor-tolerance scale and the later target-aligned covariance margin.
-/

namespace MMNNTrain

noncomputable section

/-- The literal strict-reference certificate with a named full-entry failure
budget, zero cutoff, and no rank/degree scale premise. -/
noncomputable def generalDelta_logDegree_strictReferenceCertificate_sharedQuantile_zeroCutoff
    (target : RealTrigPolynomial) (n r : ℕ) (hn : n ≠ 0) (hr : r ≠ 0)
    {entryδ δ meshD tolerance scaleA sourceD tailD mu expansion : ℝ}
    (hentryδ : 0 < entryδ)
    (hentryBudget : entryδ ≤ 2 * (fullEntryGaussianCoordinateCount n r : ℝ))
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hmeshD : 0 < meshD)
    (htolerance : 0 < tolerance) (hsourceD : 0 ≤ sourceD) (htailD : 0 ≤ tailD)
    (hlog : 1 < Real.log (n : ℝ)) (hmu : 0 < mu)
    (hscale : tolerance ≤ (Real.log (n : ℝ)) ^ scaleA) :
    InitializationPostKickStrictReferenceCertificate target (etaKick n r expansion)
      (generalDeltaStrictTailDegree n r δ meshD tolerance) 0 mu hmu
      (initializationPostKickStrictReferenceGoodEvent n r
        (generalDeltaStrictTailDegree n r δ meshD tolerance)
        (fullEntryGaussianTrainableThreshold n r entryδ)
        (fullEntryGaussianTrainableThreshold n r entryδ)
        (fullEntryGaussianOuterThreshold n r entryδ)
        (fullEntryGaussianTrainableThreshold n r entryδ)
        0
        (sourceOutputMarkovRadius n sourceD)
        (strictComplementMarkovRadius n scaleA tailD))
      ((1 : ℝ) ^ 2 / mu)
      (initializationPostKickStrictReferenceCovarianceError target r expansion
        (fullEntryGaussianTrainableThreshold n r entryδ)
        (fullEntryGaussianOuterThreshold n r entryδ)
        (sourceOutputMarkovRadius n sourceD)
        (strictComplementMarkovRadius n scaleA tailD))
      (entryδ + logarithmicTailTolerance n sourceD +
        (2 * δ + logarithmicTailTolerance n tailD)) := by
  refine
    { condition := ?_
      good_probability := ?_ }
  · exact
      (generalDelta_logDegree_strictReferenceCertificate_zeroCutoff
        (B := fullEntryGaussianTrainableThreshold n r entryδ)
        (A := fullEntryGaussianTrainableThreshold n r entryδ)
        (W := fullEntryGaussianOuterThreshold n r entryδ)
        (H := fullEntryGaussianTrainableThreshold n r entryδ)
        target n r hn hr
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        hδ hδone hmeshD htolerance hsourceD htailD hlog hmu hscale).condition
  · exact generalDelta_logDegree_strictReferenceGoodEvent_lower_sharedQuantile_zeroCutoff
      n r hn hr hentryδ hentryBudget hδ hδone hmeshD htolerance hsourceD htailD hlog hscale

end

end MMNNTrain
