import MMNNTrain.Initialization.Compression.Taylor.InitializationDirectTaylorEuclideanGram
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
Threshold spectral subspaces for the finite direct-Taylor Gram operator.

This is the deterministic finite-dimensional threshold layer for the direct
Taylor compression.  It intentionally makes no measurability claim and does
not identify this compression with the shifted-Legendre projector.
-/

namespace MMNNTrain

noncomputable section

/-- The direct-Taylor Gram eigenspaces whose squared singular values are at
least `τ²`. -/
noncomputable def sourceDirectTaylorHighSingularSubspace {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (τ : ℝ) :
    Submodule ℝ (InitialAmplitudeEuclideanSpace n) :=
  iSup fun s : ℝ => if τ ^ 2 ≤ s then
    Module.End.eigenspace (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanGram e M) s else ⊥

/-- The direct-Taylor Gram eigenspaces with eigenvalue strictly between zero
and `τ²`. -/
noncomputable def sourceDirectTaylorSmallSingularSubspace {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (τ : ℝ) :
    Submodule ℝ (InitialAmplitudeEuclideanSpace n) :=
  iSup fun s : ℝ => if 0 < s ∧ s < τ ^ 2 then
    Module.End.eigenspace (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanGram e M) s else ⊥

/-- The direct-Taylor Gram null subspace. -/
noncomputable def sourceDirectTaylorNullSingularSubspace {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    Submodule ℝ (InitialAmplitudeEuclideanSpace n) :=
  Module.End.eigenspace (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanGram e M) 0

/-- Every nonzero direct-Taylor Gram eigenspace lies in the Gram range. -/
theorem sourceDirectTaylorGram_eigenspace_le_range_of_ne_zero {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) {s : ℝ} (hs : s ≠ 0) :
    Module.End.eigenspace (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanGram e M) s ≤
      (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanGram e M).range := by
  intro x hx
  rw [Module.End.mem_eigenspace_iff] at hx
  refine ⟨s⁻¹ • x, ?_⟩
  rw [map_smul, hx, smul_smul, inv_mul_cancel₀ hs, one_smul]

/-- At a positive threshold, the high direct-Taylor subspace lies in the
Gram range. -/
theorem sourceDirectTaylorHighSingularSubspace_le_gram_range {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    sourceDirectTaylorHighSingularSubspace e M τ ≤
      (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanGram e M).range := by
  rw [sourceDirectTaylorHighSingularSubspace]
  refine iSup_le fun s => ?_
  by_cases hs : τ ^ 2 ≤ s
  · rw [ite_eq_left hs]
    apply sourceDirectTaylorGram_eigenspace_le_range_of_ne_zero e M
    exact ne_of_gt (lt_of_lt_of_le (sq_pos_of_pos hτ) hs)
  · simp [hs]

/-- The small direct-Taylor subspace lies in the Gram range. -/
theorem sourceDirectTaylorSmallSingularSubspace_le_gram_range {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (τ : ℝ) :
    sourceDirectTaylorSmallSingularSubspace e M τ ≤
      (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanGram e M).range := by
  rw [sourceDirectTaylorSmallSingularSubspace]
  refine iSup_le fun s => ?_
  by_cases hs : 0 < s ∧ s < τ ^ 2
  · rw [ite_eq_left hs]
    exact sourceDirectTaylorGram_eigenspace_le_range_of_ne_zero e M (ne_of_gt hs.1)
  · simp [hs]

/-- The active direct-Taylor threshold subspace has the polynomial rank
budget. -/
theorem finrank_sourceDirectTaylorHighSupSmallSingularSubspace_le {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    Module.finrank ℝ
        ↥(sourceDirectTaylorHighSingularSubspace e M τ ⊔
          sourceDirectTaylorSmallSingularSubspace e M τ) ≤
      (r + 1) * (M + 1) := by
  calc
    Module.finrank ℝ
        ↥(sourceDirectTaylorHighSingularSubspace e M τ ⊔
          sourceDirectTaylorSmallSingularSubspace e M τ) ≤
      Module.finrank ℝ
        (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanGram e M).range :=
      Submodule.finrank_mono (sup_le
        (sourceDirectTaylorHighSingularSubspace_le_gram_range e M hτ)
        (sourceDirectTaylorSmallSingularSubspace_le_gram_range e M τ))
    _ ≤ (r + 1) * (M + 1) :=
      finrank_range_sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanGram e M

/-- The eigenspaces of the direct-Taylor Gram operator span the Euclidean
amplitude space. -/
theorem iSup_sourceDirectTaylorGram_eigenspace_eq_top {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    (⨆ s : ℝ, Module.End.eigenspace
      (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanGram e M) s) = ⊤ := by
  exact Submodule.orthogonal_eq_bot_iff.mp
    (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanGram_isSymmetric e M).orthogonalComplement_iSup_eigenspaces_eq_bot

/-- Each direct-Taylor Gram eigenspace belongs to exactly one of the high,
small, and null threshold parts. -/
theorem sourceDirectTaylorGram_eigenspace_le_thresholdSubspaces {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) {τ s : ℝ} :
    Module.End.eigenspace (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanGram e M) s ≤
      sourceDirectTaylorHighSingularSubspace e M τ ⊔
        sourceDirectTaylorSmallSingularSubspace e M τ ⊔
          sourceDirectTaylorNullSingularSubspace e M := by
  intro x hx
  by_cases hx0 : x = 0
  · simp [hx0]
  have hs_nonneg : 0 ≤ s := by
    apply eigenvalue_nonneg_of_nonneg
      (Module.End.hasEigenvalue_of_hasEigenvector ⟨hx, hx0⟩)
    exact fun y =>
      (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanGram_isPositive e M).re_inner_nonneg_right y
  by_cases hs_high : τ ^ 2 ≤ s
  · have hx_high : x ∈ sourceDirectTaylorHighSingularSubspace e M τ := by
      rw [sourceDirectTaylorHighSingularSubspace]
      exact Submodule.mem_iSup_of_mem s (by simpa [hs_high] using hx)
    exact (show sourceDirectTaylorHighSingularSubspace e M τ ≤
        sourceDirectTaylorHighSingularSubspace e M τ ⊔
          sourceDirectTaylorSmallSingularSubspace e M τ ⊔
            sourceDirectTaylorNullSingularSubspace e M from le_sup_left.trans le_sup_left) hx_high
  have hs_lt : s < τ ^ 2 := lt_of_not_ge hs_high
  by_cases hs_zero : s = 0
  · have hx_null : x ∈ sourceDirectTaylorNullSingularSubspace e M := by
      simpa [sourceDirectTaylorNullSingularSubspace, hs_zero] using hx
    exact (show sourceDirectTaylorNullSingularSubspace e M ≤
        sourceDirectTaylorHighSingularSubspace e M τ ⊔
          sourceDirectTaylorSmallSingularSubspace e M τ ⊔
            sourceDirectTaylorNullSingularSubspace e M from le_sup_right) hx_null
  have hs_pos : 0 < s := lt_of_le_of_ne hs_nonneg (Ne.symm hs_zero)
  have hx_small : x ∈ sourceDirectTaylorSmallSingularSubspace e M τ := by
    rw [sourceDirectTaylorSmallSingularSubspace]
    exact Submodule.mem_iSup_of_mem s (by simpa [hs_pos, hs_lt] using hx)
  exact (show sourceDirectTaylorSmallSingularSubspace e M τ ≤
      sourceDirectTaylorHighSingularSubspace e M τ ⊔
        sourceDirectTaylorSmallSingularSubspace e M τ ⊔
          sourceDirectTaylorNullSingularSubspace e M from le_sup_right.trans le_sup_left) hx_small

/-- The high, small, and null direct-Taylor threshold spaces cover every
standardized amplitude coordinate. -/
theorem sourceDirectTaylorThresholdSubspaces_sup_eq_top {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (τ : ℝ) :
    sourceDirectTaylorHighSingularSubspace e M τ ⊔
      sourceDirectTaylorSmallSingularSubspace e M τ ⊔
        sourceDirectTaylorNullSingularSubspace e M = ⊤ := by
  apply top_unique
  rw [← iSup_sourceDirectTaylorGram_eigenspace_eq_top e M]
  exact iSup_le fun s => sourceDirectTaylorGram_eigenspace_le_thresholdSubspaces e M

/-- The direct-Taylor null subspace is exactly the kernel of its finite
compression. -/
theorem sourceDirectTaylorNullSingularSubspace_eq_ker_compression {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    sourceDirectTaylorNullSingularSubspace e M =
      (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompression e M).ker := by
  rw [sourceDirectTaylorNullSingularSubspace, Module.End.eigenspace_zero,
    ker_sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanGram]

/-- Orthogonal projector onto the high direct-Taylor threshold subspace. -/
noncomputable def sourceDirectTaylorHighSingularProjection {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (τ : ℝ) :
    InitialAmplitudeEuclideanSpace n →L[ℝ] InitialAmplitudeEuclideanSpace n := by
  letI : CompleteSpace (sourceDirectTaylorHighSingularSubspace e M τ) :=
    FiniteDimensional.complete ℝ (sourceDirectTaylorHighSingularSubspace e M τ)
  exact (sourceDirectTaylorHighSingularSubspace e M τ).starProjection

/-- Orthogonal projector onto the small direct-Taylor threshold subspace. -/
noncomputable def sourceDirectTaylorSmallSingularProjection {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (τ : ℝ) :
    InitialAmplitudeEuclideanSpace n →L[ℝ] InitialAmplitudeEuclideanSpace n := by
  letI : CompleteSpace (sourceDirectTaylorSmallSingularSubspace e M τ) :=
    FiniteDimensional.complete ℝ (sourceDirectTaylorSmallSingularSubspace e M τ)
  exact (sourceDirectTaylorSmallSingularSubspace e M τ).starProjection

/-- Orthogonal projector onto the direct-Taylor null subspace. -/
noncomputable def sourceDirectTaylorNullSingularProjection {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    InitialAmplitudeEuclideanSpace n →L[ℝ] InitialAmplitudeEuclideanSpace n := by
  letI : CompleteSpace (sourceDirectTaylorNullSingularSubspace e M) :=
    FiniteDimensional.complete ℝ (sourceDirectTaylorNullSingularSubspace e M)
  exact (sourceDirectTaylorNullSingularSubspace e M).starProjection

/-- The high direct-Taylor projector has its named threshold space as range. -/
theorem range_sourceDirectTaylorHighSingularProjection {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (τ : ℝ) :
    LinearMap.range (sourceDirectTaylorHighSingularProjection e M τ).toLinearMap =
      sourceDirectTaylorHighSingularSubspace e M τ := by
  let _ : CompleteSpace (sourceDirectTaylorHighSingularSubspace e M τ) :=
    FiniteDimensional.complete ℝ (sourceDirectTaylorHighSingularSubspace e M τ)
  exact Submodule.range_starProjection (sourceDirectTaylorHighSingularSubspace e M τ)

/-- The small direct-Taylor projector has its named threshold space as range. -/
theorem range_sourceDirectTaylorSmallSingularProjection {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (τ : ℝ) :
    LinearMap.range (sourceDirectTaylorSmallSingularProjection e M τ).toLinearMap =
      sourceDirectTaylorSmallSingularSubspace e M τ := by
  let _ : CompleteSpace (sourceDirectTaylorSmallSingularSubspace e M τ) :=
    FiniteDimensional.complete ℝ (sourceDirectTaylorSmallSingularSubspace e M τ)
  exact Submodule.range_starProjection (sourceDirectTaylorSmallSingularSubspace e M τ)

/-- The null direct-Taylor projector ranges precisely over the compression
kernel. -/
theorem range_sourceDirectTaylorNullSingularProjection {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    LinearMap.range (sourceDirectTaylorNullSingularProjection e M).toLinearMap =
      (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompression e M).ker := by
  rw [show LinearMap.range (sourceDirectTaylorNullSingularProjection e M).toLinearMap =
      sourceDirectTaylorNullSingularSubspace e M from by
        let _ : CompleteSpace (sourceDirectTaylorNullSingularSubspace e M) :=
          FiniteDimensional.complete ℝ (sourceDirectTaylorNullSingularSubspace e M)
        exact Submodule.range_starProjection (sourceDirectTaylorNullSingularSubspace e M),
    sourceDirectTaylorNullSingularSubspace_eq_ker_compression]

/-- The direct-Taylor compression annihilates its null spectral projector. -/
theorem sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompression_comp_nullProjection
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompression e M) ∘ₗ
      (sourceDirectTaylorNullSingularProjection e M).toLinearMap = 0 := by
  apply LinearMap.ext
  intro x
  change (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompression e M)
    (sourceDirectTaylorNullSingularProjection e M x) = 0
  rw [← LinearMap.mem_ker, ← sourceDirectTaylorNullSingularSubspace_eq_ker_compression]
  exact Submodule.starProjection_apply_mem _ _

end

end MMNNTrain
