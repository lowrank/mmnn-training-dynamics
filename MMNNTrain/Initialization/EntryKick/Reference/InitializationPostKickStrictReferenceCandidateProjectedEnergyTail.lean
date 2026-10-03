import MMNNTrain.Model.Operators.FiniteSourceRidgeQuadraticSpectral
import MMNNTrain.Initialization.Reference.InitializationActualStrictComplementCovarianceResolventFiber
import MMNNTrain.Initialization.EntryKick.Reference.InitializationPostKickStrictReferenceCandidateHilbertSchmidtBound

/-!
The trace-effective strict-complement energy tail for the literal frozen-high
reference candidate.  The candidate has Hilbert--Schmidt norm at most one,
so the generic projected ridge quadratic has trace at most `mu⁻¹`.

This is a conditional-fiber result only.  It does not prove the shellwise
actual/reference covariance comparison, integrate over a shell, or construct
the first-kick parametrix.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The strict-complement covariance-resolvent quadratic of the literal
frozen-high reference candidate has trace at most the inverse ridge. -/
theorem initializationPostFirstKickStrictReferenceCandidate_strictComplement_trace_le_inv
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0) (eta : ℝ)
    (e : NonAmplitudeEnvironment n r) (high : InitialAmplitudeEuclideanSpace n) (tau : ℝ)
    {mu : ℝ} (hmu : 0 < mu) :
    (finiteSourceCovarianceResolventQuadraticMatrix
      (initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e high)
      ((initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e high).comp
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
          (sourceActualCompressionStrictHighComplementMatrix (M := M) e tau)))
      mu hmu).trace ≤ mu⁻¹ := by
  let T := initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e high
  have hhs : euclideanBasisHilbertSchmidtNorm T ≤ 1 := by
    simpa only [T] using
      initializationPostFirstKickStrictReferenceCandidate_hilbertSchmidt_le_one
        target hn eta e high
  have hTnonneg : 0 ≤ euclideanBasisHilbertSchmidtNorm T := by
    unfold euclideanBasisHilbertSchmidtNorm
    exact norm_nonneg _
  have hsq : euclideanBasisHilbertSchmidtNorm T ^ 2 ≤ 1 := by
    simpa only [one_pow] using (sq_le_sq₀ hTnonneg zero_le_one).mpr hhs
  calc
    (finiteSourceCovarianceResolventQuadraticMatrix T
      (T.comp (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        (sourceActualCompressionStrictHighComplementMatrix (M := M) e tau))) mu hmu).trace ≤
        euclideanBasisHilbertSchmidtNorm T ^ 2 / mu :=
      finiteSourceCovarianceQuadratic_strictComplement_trace_le_hilbertSchmidt_sq_div
        T e tau hmu
    _ ≤ 1 / mu := div_le_div_of_nonneg_right hsq hmu.le
    _ = mu⁻¹ := by rw [one_div]

/-- At Chernoff parameter `mu`, the inverse-ridge trace budget lies in the
uniform spectral half-domain. -/
theorem initializationPostFirstKickStrictReferenceCandidate_inv_trace_half_domain
    {mu : ℝ} (hmu : 0 < mu) :
    mu * mu⁻¹ / 3 ≤ 1 / 2 := by
  have hmu_ne : mu ≠ 0 := ne_of_gt hmu
  calc
    mu * mu⁻¹ / 3 = 1 / 3 := by rw [mul_inv_cancel₀ hmu_ne]
    _ ≤ 1 / 2 := by norm_num

/-- Every frozen environment/high-amplitude fiber of the literal candidate
has the width-independent strict-complement ridge-energy tail. -/
theorem initialization_actualStrictComplement_candidateEnergy_fiber_exp_tail
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0) (eta : ℝ)
    (e : NonAmplitudeEnvironment n r) (high : InitialAmplitudeEuclideanSpace n) (tau : ℝ)
    {mu : ℝ} (hmu : 0 < mu) (threshold : ℝ) :
    initializationActualStrictEnvironmentHighComplementKernel n r M tau (e, high)
      {u | threshold ≤ inner ℝ
        (finiteRankCovarianceResolvent
          (initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e high)
          mu hmu
          ((initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e high) u))
        ((initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e high) u)} ≤
      ENNReal.ofReal (Real.exp (-(mu * threshold / 2) + mu * mu⁻¹ / 3)) := by
  let T := initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e high
  change initializationActualStrictComplementFiberEnergyKernelMass (M := M) T e high tau hmu threshold ≤ _
  have htrace :
      (finiteSourceCovarianceResolventQuadraticMatrix T
        (T.comp (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
          (sourceActualCompressionStrictHighComplementMatrix (M := M) e tau))) mu hmu).trace ≤
        mu⁻¹ := by
    simpa only [T] using
      initializationPostFirstKickStrictReferenceCandidate_strictComplement_trace_le_inv
        target hn eta e high tau hmu
  simpa only [T] using
    initialization_actualStrictComplement_covarianceResolventEnergy_fiber_exp_trace
      T e high tau hmu threshold mu mu⁻¹ hn hmu.le htrace
      (initializationPostFirstKickStrictReferenceCandidate_inv_trace_half_domain hmu)

end

end MMNNTrain
