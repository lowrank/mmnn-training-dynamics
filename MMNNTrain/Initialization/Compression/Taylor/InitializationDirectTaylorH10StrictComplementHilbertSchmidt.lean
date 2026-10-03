import MMNNTrain.Initialization.Compression.Taylor.InitializationDirectTaylorH10SpectralCutoff
import MMNNTrain.Initialization.Reference.InitializationStrictComplementHilbertSchmidtReduction

/-!
Hilbert--Schmidt strict-complement control for the direct-Taylor `H^10` core.

The measurable direct-Taylor cutoff gives a pointwise operator contraction.
This file turns it into the rank-effective Hilbert--Schmidt estimate needed
by conditional Gaussian tail arguments.  The output rank is the literal
polynomial-jet rank `(r + 1) * (M + 1)`; no inverse-Legendre estimate enters.
-/

namespace MMNNTrain

noncomputable section

noncomputable def directTaylorH10StrictComplementCompressionCLM
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (tau : ℝ) :
    InitialAmplitudeEuclideanSpace n →L[ℝ] directTaylorH10HilbertSubspace r M :=
  (sourceInitialAmplitudeDirectTaylorH10JetEuclideanCompression e M).toContinuousLinearMap.comp
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
      (sourceDirectTaylorH10StrictHighComplementMatrix e M tau))

theorem directTaylorH10StrictComplementCompressionCLM_apply
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (tau : ℝ)
    (x : InitialAmplitudeEuclideanSpace n) :
    directTaylorH10StrictComplementCompressionCLM (n := n) (r := r) (M := M) e tau x =
      sourceInitialAmplitudeDirectTaylorH10JetEuclideanCompression e M
        ((sourceDirectTaylorH10StrictHighComplementMatrix e M tau).toEuclideanLin x) := by
  rfl

set_option maxHeartbeats 500000 in
/-- The direct-Taylor smooth-core map on its strict spectral complement has
Hilbert--Schmidt norm at most the cutoff threshold times the square root of
its explicit polynomial-jet rank budget. -/
theorem directTaylorH10Compression_strictComplement_hs_le
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (tau : ℝ) (htau : 0 ≤ tau) :
    euclideanBasisHilbertSchmidtNorm
      (directTaylorH10StrictComplementCompressionCLM (n := n) (r := r) (M := M) e tau) ≤
    tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) := by
  have hT : ∀ x, ‖directTaylorH10StrictComplementCompressionCLM
      (n := n) (r := r) (M := M) e tau x‖ ≤ tau * ‖x‖ := by
    intro x
    change ‖sourceInitialAmplitudeDirectTaylorH10JetEuclideanCompression e M
      ((sourceDirectTaylorH10StrictHighComplementMatrix e M tau).toEuclideanLin x)‖ ≤
        tau * ‖x‖
    calc
      ‖sourceInitialAmplitudeDirectTaylorH10JetEuclideanCompression e M
          ((sourceDirectTaylorH10StrictHighComplementMatrix e M tau).toEuclideanLin x)‖ ≤
          tau * ‖(sourceDirectTaylorH10StrictHighComplementMatrix e M tau).toEuclideanLin x‖ :=
        norm_sourceDirectTaylorH10Compression_strictHighComplement_le e M htau x
      _ ≤ tau * ‖x‖ := mul_le_mul_of_nonneg_left
        (norm_sourceDirectTaylorH10StrictHighComplement_apply_le e M tau x) htau
  exact @euclideanBasisHilbertSchmidtNorm_le_mul_sqrt_of_forall_norm_le
    n ((r + 1) * (M + 1)) (directTaylorH10HilbertSubspace r M)
    (Submodule.normedAddCommGroup (directTaylorH10HilbertSubspace r M))
    (Submodule.innerProductSpace (directTaylorH10HilbertSubspace r M))
    (finiteDimensional_directTaylorH10HilbertSubspace r M)
    (directTaylorH10StrictComplementCompressionCLM (n := n) (r := r) (M := M) e tau)
    tau htau hT (finrank_directTaylorH10HilbertSubspace_le r M)

end

end MMNNTrain
