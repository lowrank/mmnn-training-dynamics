import MMNNTrain.InitializationDirectTaylorH10SpectralCutoff
import MMNNTrain.InitializationStrictComplementHilbertSchmidtReduction

/-!
Hilbert--Schmidt strict-complement control for the direct-Taylor `H^10` core.

The measurable direct-Taylor cutoff gives a pointwise operator contraction.
This file turns it into the rank-effective Hilbert--Schmidt estimate needed
by conditional Gaussian tail arguments.  The output rank is the literal
polynomial-jet rank `(r + 1) * (M + 1)`; no inverse-Legendre estimate enters.
-/

namespace MMNNTrain

noncomputable section

/-- The direct-Taylor smooth-core map on its strict spectral complement has
Hilbert--Schmidt norm at most the cutoff threshold times the square root of
its explicit polynomial-jet rank budget. -/
theorem directTaylorH10Compression_strictComplement_hs_le
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (tau : ℝ) (htau : 0 ≤ tau) :
    euclideanBasisHilbertSchmidtNorm
      ((sourceInitialAmplitudeDirectTaylorH10JetEuclideanCompression e M).toContinuousLinearMap.comp
        (Matrix.toEuclideanCLM (sourceDirectTaylorH10StrictHighComplementMatrix e M tau))) ≤
      tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) := by
  let _ : FiniteDimensional ℝ (directTaylorH10HilbertSubspace r M) :=
    finiteDimensional_directTaylorH10HilbertSubspace r M
  apply euclideanBasisHilbertSchmidtNorm_le_mul_sqrt_of_forall_norm_le _ htau
  · intro x
    simpa only [ContinuousLinearMap.comp_apply,
      Matrix.coe_toEuclideanCLM_eq_toEuclideanLin] using
      (norm_sourceDirectTaylorH10Compression_strictHighComplement_le e M htau x)
  · exact finrank_directTaylorH10HilbertSubspace_le r M

end

end MMNNTrain
