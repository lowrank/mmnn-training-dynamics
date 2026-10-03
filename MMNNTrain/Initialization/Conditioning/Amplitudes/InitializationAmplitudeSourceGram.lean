import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationAmplitudeEuclideanDomain
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Positive

/-!
The positive self-adjoint Gram operator of the source-normalized finite
compression.  This is the finite Euclidean object whose spectral subspaces
will define the manuscript's threshold projectors.
-/

namespace MMNNTrain

noncomputable section

/-- The Euclidean Gram operator `S₀† S₀` of the source's finite Legendre
compression. -/
noncomputable def sourceShiftedLegendreL2HilbertEuclideanGram {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    InitialAmplitudeEuclideanSpace n →ₗ[ℝ] InitialAmplitudeEuclideanSpace n := by
  letI : FiniteDimensional ℝ (shiftedLegendreL2HilbertSubspace r M) :=
    finiteDimensional_shiftedLegendreL2HilbertSubspace r M
  exact LinearMap.adjoint
    (sourceShiftedLegendreL2HilbertEuclideanCompression e M).toLinearMap ∘ₗ
      (sourceShiftedLegendreL2HilbertEuclideanCompression e M).toLinearMap

/-- The source Gram operator is symmetric. -/
theorem sourceShiftedLegendreL2HilbertEuclideanGram_isSymmetric
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    (sourceShiftedLegendreL2HilbertEuclideanGram e M).IsSymmetric := by
  let _ : FiniteDimensional ℝ (shiftedLegendreL2HilbertSubspace r M) :=
    finiteDimensional_shiftedLegendreL2HilbertSubspace r M
  exact LinearMap.isSymmetric_adjoint_comp_self _

/-- The source Gram operator is positive. -/
theorem sourceShiftedLegendreL2HilbertEuclideanGram_isPositive
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    (sourceShiftedLegendreL2HilbertEuclideanGram e M).IsPositive := by
  let _ : FiniteDimensional ℝ (shiftedLegendreL2HilbertSubspace r M) :=
    finiteDimensional_shiftedLegendreL2HilbertSubspace r M
  change (LinearMap.adjoint
    (sourceShiftedLegendreL2HilbertEuclideanCompression e M).toLinearMap ∘ₗ
      (sourceShiftedLegendreL2HilbertEuclideanCompression e M).toLinearMap).IsPositive
  exact LinearMap.isPositive_adjoint_comp_self _

/-- The Gram quadratic form is the squared Hilbert norm of the compressed
source field and is therefore nonnegative. -/
theorem inner_sourceShiftedLegendreL2HilbertEuclideanGram_self
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ)
    (ξ : InitialAmplitudeEuclideanSpace n) :
    inner ℝ (sourceShiftedLegendreL2HilbertEuclideanGram e M ξ) ξ =
      ‖sourceShiftedLegendreL2HilbertEuclideanCompression e M ξ‖ ^ 2 := by
  let _ : FiniteDimensional ℝ (shiftedLegendreL2HilbertSubspace r M) :=
    finiteDimensional_shiftedLegendreL2HilbertSubspace r M
  change inner ℝ
    ((LinearMap.adjoint
      (sourceShiftedLegendreL2HilbertEuclideanCompression e M).toLinearMap ∘ₗ
        (sourceShiftedLegendreL2HilbertEuclideanCompression e M).toLinearMap) ξ) ξ = _
  simp only [LinearMap.comp_apply]
  rw [LinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
  rfl

/-- The Gram operator has exactly the kernel of the finite source
compression. -/
theorem ker_sourceShiftedLegendreL2HilbertEuclideanGram
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    (sourceShiftedLegendreL2HilbertEuclideanGram e M).ker =
      (sourceShiftedLegendreL2HilbertEuclideanCompression e M).toLinearMap.ker := by
  let _ : FiniteDimensional ℝ (shiftedLegendreL2HilbertSubspace r M) :=
    finiteDimensional_shiftedLegendreL2HilbertSubspace r M
  exact LinearMap.ker_adjoint_comp_self _

/-- The Gram range has the same finite rank as the source compression, hence
at most the shifted-Legendre coefficient count. -/
theorem finrank_range_sourceShiftedLegendreL2HilbertEuclideanGram_le
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    Module.finrank ℝ
        (sourceShiftedLegendreL2HilbertEuclideanGram e M).range ≤
      (r + 1) * (M + 1) := by
  let _ : FiniteDimensional ℝ (shiftedLegendreL2HilbertSubspace r M) :=
    finiteDimensional_shiftedLegendreL2HilbertSubspace r M
  calc
    Module.finrank ℝ
        (sourceShiftedLegendreL2HilbertEuclideanGram e M).range =
      Module.finrank ℝ
        (LinearMap.adjoint
          (sourceShiftedLegendreL2HilbertEuclideanCompression e M).toLinearMap).range := by
        rw [sourceShiftedLegendreL2HilbertEuclideanGram,
          LinearMap.range_adjoint_comp_self]
    _ = Module.finrank ℝ
        (sourceShiftedLegendreL2HilbertEuclideanCompression e M).toLinearMap.range :=
      LinearMap.finrank_range_adjoint _
    _ ≤ (r + 1) * (M + 1) :=
      finrank_range_sourceShiftedLegendreL2HilbertEuclideanCompression e M

end

end MMNNTrain
