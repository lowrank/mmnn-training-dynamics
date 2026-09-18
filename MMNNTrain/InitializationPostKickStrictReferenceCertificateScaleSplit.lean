import MMNNTrain.InitializationGeneralDeltaStrictComplementGlobalTailScaleSplit
import MMNNTrain.InitializationPostKickStrictReferenceCertificateNormalized

/-!
The fully split scale specialization of the literal strict-reference
certificate.

All conditional-Gaussian and effective-dimension bookkeeping is now internal.
The strict-complement tail scale reduces to four concrete logarithmic schedule
bounds; the separate full-entry calibration remains visible in the result.
-/

namespace MMNNTrain

noncomputable section

/-- The literal general-`δ` strict-reference certificate follows once the
Taylor tolerance, cutoff, rank, and degree schedule inequalities are supplied. -/
noncomputable def generalDelta_logDegree_strictReferenceCertificate_of_rankDegreeBudgets
    (target : RealTrigPolynomial) (n r : ℕ) (hn : n ≠ 0) (hr : r ≠ 0)
    {B A W H δ meshD tolerance tau scaleA cutoffA rankA degreeA sourceD tailD mu expansion : ℝ}
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hmeshD : 0 < meshD)
    (htolerance : 0 < tolerance) (htau : 0 ≤ tau)
    (hsourceD : 0 ≤ sourceD) (htailD : 0 ≤ tailD)
    (hlog : 1 < Real.log (n : ℝ)) (hmu : 0 < mu)
    (hscaleTolerance : tolerance ≤ (Real.log (n : ℝ)) ^ scaleA / 2)
    (hscaleCutoff : tau ≤ (Real.log (n : ℝ)) ^ cutoffA / 2)
    (hrank : ((r + 1 : ℕ) : ℝ) ≤ (Real.log (n : ℝ)) ^ rankA)
    (hdegree : ((generalDeltaStrictTailDegree n r δ meshD tolerance + 1 : ℕ) : ℝ) ≤
      (Real.log (n : ℝ)) ^ degreeA)
    (hexponents : cutoffA + (rankA + degreeA) / 2 ≤ scaleA) :=
  generalDelta_logDegree_strictReferenceCertificate_of_normalizedFeatures
    target n r hn hr hB hA hW hH hδ hδone hmeshD htolerance htau hsourceD htailD
    hlog hmu
    (strictComplement_hsScale_le_of_split hscaleTolerance
      (strictComplement_cutoffTerm_le_of_logBudgets hlog hscaleCutoff
        (strictComplement_sqrtRankDegree_le_of_logBudgets hlog hrank hdegree)
        hexponents))

end

end MMNNTrain
