import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedBlockGaussianChordReferenceRadiusDecay
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedBlockGaussianChordProfileLimit

/-!
The pointwise diagonal limit of the deterministic Gaussian-chord reference.

The uniform profile-centering estimate and the exact scalar Gaussian-factor
limit combine directly.  This is a genuine model limit for the reference
kernel; only the later source-integral and strict-determinant arguments remain.
-/

namespace MMNNTrain

open Filter Topology

noncomputable section

/-- The pointwise limiting diagonal Gaussian-chord kernel. -/
def diagonalGaussianChordReferenceLimitKernel (x y : ℝ) : ℝ :=
  Real.exp (-uniformSineChordSqMean x y / 18) / 2

/-- The difference between the deterministic diagonal reference and its
finite profile-factor center tends to zero at every source pair. -/
theorem tendsto_diagonalGaussianChordReferenceKernel_sub_profileMean_zero
    (x y : ℝ) :
    Tendsto (fun t : ℕ ↦
      initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t x y -
        initializationUniformFixedBlockGaussianChordProfileFactor t t
          (initializationUniformFixedBlockHiddenChordProfileMean t t x y))
      atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.2
  intro epsilon hepsilon
  rcases eventually_atTop.1
      (eventually_forall_abs_diagonalGaussianChordReferenceKernel_sub_profileMean_lt
        hepsilon) with ⟨N, hN⟩
  refine ⟨N, fun t ht => ?_⟩
  simpa only [Real.dist_eq, sub_zero] using hN t ht x y

/-- The actual deterministic diagonal Gaussian-chord reference kernel has the
explicit pointwise limiting kernel. -/
theorem tendsto_diagonalGaussianChordReferenceKernel
    (x y : ℝ) :
    Tendsto (fun t : ℕ ↦
      initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t x y)
      atTop (𝓝 (diagonalGaussianChordReferenceLimitKernel x y)) := by
  have hfactor := tendsto_initializationUniformFixedBlockGaussianChordProfileFactor_profileMean
    x y
  have herror := tendsto_diagonalGaussianChordReferenceKernel_sub_profileMean_zero x y
  have hsum := hfactor.add herror
  have hrewrite : (fun t : ℕ ↦
      initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t x y) =
      fun t ↦ initializationUniformFixedBlockGaussianChordProfileFactor t t
          (initializationUniformFixedBlockHiddenChordProfileMean t t x y) +
          (initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t x y -
            initializationUniformFixedBlockGaussianChordProfileFactor t t
            (initializationUniformFixedBlockHiddenChordProfileMean t t x y)) := by
        funext t
        ring
  rw [← hrewrite] at hsum
  simpa only [diagonalGaussianChordReferenceLimitKernel, add_zero] using hsum

end

end MMNNTrain
