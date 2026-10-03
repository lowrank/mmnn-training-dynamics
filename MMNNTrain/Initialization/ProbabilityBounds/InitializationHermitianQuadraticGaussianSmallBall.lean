import MMNNTrain.Initialization.ProbabilityBounds.InitializationSignedQuadraticMatrixGaussianTail
import MMNNTrain.Scaffold.Probability.SmallBall.GaussianScalarSmallBall

/-!
# Gaussian small-ball control for an affine perturbation of a full quadratic form

This combines a one-dimensional Gaussian density bound with the signed spectral Chernoff bound
for an arbitrary centered symmetric quadratic form. No independence between the affine and
quadratic terms is assumed. It is a conditional-amplitude theorem: in the exact-score application
the non-amplitude environment is frozen, while matrix spectral schedules and the linear variance
margin remain explicit hypotheses.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real

noncomputable section

/-- A Gaussian scalar perturbed by a centered Hermitian quadratic polynomial has a dimension-free
small-ball bound. The two signed Chernoff budgets are stated for `Q` and `-Q` separately, so the
result makes no positivity assumption and no assumption of independence. -/
theorem measure_initializationGaussian_plus_HermitianCenteredQuadratic_abs_le
    {n r : ℕ} (hn : n ≠ 0) (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.IsHermitian)
    (g : (InitializationCoordinate n r → ℝ) → ℝ)
    (hg : HasGaussianLaw g (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)))
    {sigma u delta tau : ℝ} (hsigma : 0 < sigma)
    (hvariance : sigma ^ 2 ≤ Var[g; (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))])
    (htau : 0 ≤ tau)
    (hhalfPos : ∀ k, tau * |sourceInitialHiddenSignedQuadraticEigenvalue Q hQ k| / 3 ≤ 1 / 2)
    (hhalfNeg : ∀ k, tau * |sourceInitialHiddenSignedQuadraticEigenvalue (-Q) hQ.neg k| / 3 ≤ 1 / 2) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | |g z + sourceInitialHiddenQuadraticHermitianCenteredForm Q
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)| ≤ u} ≤
      ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * (u + delta)) +
        ENNReal.ofReal (Real.exp (-(tau * delta / 2) + (tau ^ 2 / 9) *
          ∑ k, sourceInitialHiddenSignedQuadraticEigenvalue Q hQ k ^ 2) +
          Real.exp (-(tau * delta / 2) + (tau ^ 2 / 9) *
          ∑ k, sourceInitialHiddenSignedQuadraticEigenvalue (-Q) hQ.neg k ^ 2)) := by
  let P : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let q : (InitializationCoordinate n r → ℝ) → ℝ := fun z ↦
    sourceInitialHiddenQuadraticHermitianCenteredForm Q
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z)
  let tailPos : ℝ := Real.exp (-(tau * delta / 2) + (tau ^ 2 / 9) *
    ∑ k, sourceInitialHiddenSignedQuadraticEigenvalue Q hQ k ^ 2)
  let tailNeg : ℝ := Real.exp (-(tau * delta / 2) + (tau ^ 2 / 9) *
    ∑ k, sourceInitialHiddenSignedQuadraticEigenvalue (-Q) hQ.neg k ^ 2)
  have hprob : IsProbabilityMeasure P := by
    dsimp [P]
    infer_instance
  let _ : IsProbabilityMeasure P := hprob
  have hlinearSmall : P {z | |g z| ≤ u + delta} ≤
      ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * (u + delta)) :=
    measure_abs_le_of_hasGaussianLaw_of_sq_le_variance hg hsigma hvariance
  have hquadraticTail : P.real {z | delta < |q z|} ≤ tailPos + tailNeg := by
    simpa only [P, q, tailPos, tailNeg] using
      measureReal_sourceInitialHiddenQuadraticHermitianCenteredForm_abs_gt_le
        (r := r) hn Q hQ (threshold := delta) htau hhalfPos hhalfNeg
  have hquadraticBad : P {z | delta < |q z|} ≤ ENNReal.ofReal (tailPos + tailNeg) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
    exact ENNReal.ofReal_le_ofReal (by simpa only [Measure.real] using hquadraticTail)
  have hsubset :
      {z | |g z + q z| ≤ u} ⊆
        {z | delta < |q z|} ∪ {z | |g z| ≤ u + delta} := by
    intro z hz
    by_cases hbad : delta < |q z|
    · exact Or.inl hbad
    · right
      have hq : |q z| ≤ delta := le_of_not_gt hbad
      have hmove : g z = (g z + q z) - q z := by ring
      have htriangle : |g z| ≤ |g z + q z| + |q z| := by
        rw [hmove]
        simpa using (abs_sub_le (g z + q z) 0 (q z))
      exact htriangle.trans (add_le_add hz hq)
  calc
    P {z | |g z + q z| ≤ u} ≤
        P ({z | delta < |q z|} ∪ {z | |g z| ≤ u + delta}) := measure_mono hsubset
    _ ≤ P {z | delta < |q z|} + P {z | |g z| ≤ u + delta} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (tailPos + tailNeg) +
        ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * (u + delta)) :=
      add_le_add hquadraticBad hlinearSmall
    _ = _ := by
      rw [add_comm]

#print axioms measure_initializationGaussian_plus_HermitianCenteredQuadratic_abs_le

end

end MMNNTrain
