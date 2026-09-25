import MMNNTrain.FiniteSourceRidgeQuadraticSpectral

/-!
# Small covariance does not give a small half-ridge target energy

This deterministic lower bound records a scale obstruction for an entry
strategy that chooses a ridge much larger than the frozen reference
covariance. It does not assert that a particular random covariance satisfies
the operator-norm hypothesis.
-/

namespace MMNNTrain

noncomputable section

/-- If the covariance norm is at most `mu²`, the half-ridge target energy is
at least the target's full squared norm whenever `mu ≤ 1/2`. Consequently
an upper bound for this term cannot tend to zero for a fixed nonzero target
on such a schedule. -/
theorem norm_sq_le_smallCovariance_halfRidge_targetEnergy
    {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : InitialAmplitudeEuclideanSpace n →L[ℝ] H)
    {mu : ℝ} (hmu : 0 < mu) (hmuSmall : mu ≤ 1 / 2)
    (hcovariance : ‖T.comp (ContinuousLinearMap.adjoint T)‖ ≤ mu ^ 2)
    (y : H) :
    ‖y‖ ^ 2 ≤ mu *
      inner ℝ (finiteRankCovarianceResolvent T (mu / 2) (by linarith) y) y := by
  have hhalf : 0 < mu / 2 := by linarith
  have hresolvent :=
    norm_sq_le_covarianceBound_add_mul_finiteRankCovarianceResolvent_quadratic
      T hhalf hcovariance y
  have hquad : 0 ≤
      inner ℝ (finiteRankCovarianceResolvent T (mu / 2) hhalf y) y :=
    finiteRankCovarianceResolvent_quadratic_nonneg T hhalf y
  have hscale : mu ^ 2 + mu / 2 ≤ mu := by
    nlinarith [mul_nonneg hmu.le (sub_nonneg.mpr hmuSmall)]
  exact hresolvent.trans (mul_le_mul_of_nonneg_right hscale hquad)

#print axioms norm_sq_le_smallCovariance_halfRidge_targetEnergy

end

end MMNNTrain
