import MMNNTrain.Initialization.Compression.Taylor.InitializationDirectTaylorThresholdSubspaces
import Mathlib.Analysis.InnerProductSpace.Subspace

/-!
The finite spectral calculation behind the direct-Taylor small-singular
contraction.

The direct Taylor compression is not identified with the shifted-Legendre
projection.  This proof instead uses only its own positive Euclidean Gram
operator, expands the small threshold space into eigenspaces, and applies
Pythagoras before and after that concrete compression.
-/

namespace MMNNTrain

noncomputable section

private noncomputable def sourceDirectTaylorSmallEigenspaceFamily {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (τ s : ℝ) :
    Submodule ℝ (InitialAmplitudeEuclideanSpace n) :=
  if 0 < s ∧ s < τ ^ 2 then
    Module.End.eigenspace (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanGram e M) s else ⊥

private theorem sourceDirectTaylorSmallSingularSubspace_eq_iSup_sourceDirectTaylorSmallEigenspaceFamily
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) (τ : ℝ) :
    sourceDirectTaylorSmallSingularSubspace e M τ =
      ⨆ s : ℝ, sourceDirectTaylorSmallEigenspaceFamily e M τ s := rfl

private theorem sourceDirectTaylorSmallEigenspaceFamily_orthogonal {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (τ : ℝ) :
    OrthogonalFamily ℝ (fun s => sourceDirectTaylorSmallEigenspaceFamily e M τ s)
      fun s => (sourceDirectTaylorSmallEigenspaceFamily e M τ s).subtypeₗᵢ := by
  apply OrthogonalFamily.of_pairwise
  intro s t hst
  change sourceDirectTaylorSmallEigenspaceFamily e M τ s ⟂
    sourceDirectTaylorSmallEigenspaceFamily e M τ t
  by_cases hs : 0 < s ∧ s < τ ^ 2
  · rw [sourceDirectTaylorSmallEigenspaceFamily, ite_eq_left hs]
    by_cases ht : 0 < t ∧ t < τ ^ 2
    · rw [sourceDirectTaylorSmallEigenspaceFamily, ite_eq_left ht]
      exact
        (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanGram_isSymmetric e M).orthogonalFamily_eigenspaces.isOrtho hst
    · rw [sourceDirectTaylorSmallEigenspaceFamily, ite_eq_right ht]
      exact Submodule.isOrtho_bot_right
  · rw [sourceDirectTaylorSmallEigenspaceFamily, ite_eq_right hs]
    exact Submodule.isOrtho_bot_left

private noncomputable def sourceDirectTaylorSmallImageFamily {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (τ s : ℝ) :
    Submodule ℝ (shiftedLegendreL2HilbertSubspace r M) :=
  (sourceDirectTaylorSmallEigenspaceFamily e M τ s).map
    (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompression e M)

private theorem sourceDirectTaylorSmallImageFamily_orthogonal {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (τ : ℝ) :
    OrthogonalFamily ℝ (fun s => sourceDirectTaylorSmallImageFamily e M τ s)
      fun s => (sourceDirectTaylorSmallImageFamily e M τ s).subtypeₗᵢ := by
  let _ : FiniteDimensional ℝ (shiftedLegendreL2HilbertSubspace r M) :=
    finiteDimensional_shiftedLegendreL2HilbertSubspace r M
  apply OrthogonalFamily.of_pairwise
  intro s t hst
  change sourceDirectTaylorSmallImageFamily e M τ s ⟂
    sourceDirectTaylorSmallImageFamily e M τ t
  rw [Submodule.isOrtho_iff_inner_eq]
  intro u hu v hv
  rcases hu with ⟨x, hx, rfl⟩
  rcases hv with ⟨y, hy, rfl⟩
  by_cases hs : 0 < s ∧ s < τ ^ 2
  · have hx' : x ∈ Module.End.eigenspace
        (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanGram e M) s := by
      simpa [sourceDirectTaylorSmallEigenspaceFamily, hs] using hx
    by_cases ht : 0 < t ∧ t < τ ^ 2
    · have hy' : y ∈ Module.End.eigenspace
          (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanGram e M) t := by
        simpa [sourceDirectTaylorSmallEigenspaceFamily, ht] using hy
      have hxy :=
        (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanGram_isSymmetric e M).orthogonalFamily_eigenspaces.isOrtho hst
      have hxeq := Module.End.mem_eigenspace_iff.mp hx'
      calc
        inner ℝ
            (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompression e M x)
            (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompression e M y) =
          inner ℝ (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanGram e M x) y := by
            rw [sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanGram, LinearMap.comp_apply]
            exact (LinearMap.adjoint_inner_left
              (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompression e M) y
              ((sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompression e M) x)).symm
        _ = inner ℝ (s • x) y := by rw [hxeq]
        _ = 0 := by rw [real_inner_smul_left, hxy.inner_eq hx' hy', mul_zero]
    · rw [sourceDirectTaylorSmallEigenspaceFamily, ite_eq_right ht] at hy
      have hy0 : y = 0 := by
        change y = 0 at hy
        exact hy
      subst y
      simp
  · rw [sourceDirectTaylorSmallEigenspaceFamily, ite_eq_right hs] at hx
    have hx0 : x = 0 := by
      change x = 0 at hx
      exact hx
    subst x
    simp

private theorem sq_norm_sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompression_le_small_threshold
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) (τ : ℝ)
    {y : InitialAmplitudeEuclideanSpace n}
    (hy : y ∈ sourceDirectTaylorSmallSingularSubspace e M τ) :
    ‖sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompression e M y‖ ^ 2 ≤
      τ ^ 2 * ‖y‖ ^ 2 := by
  rw [sourceDirectTaylorSmallSingularSubspace_eq_iSup_sourceDirectTaylorSmallEigenspaceFamily] at hy
  obtain ⟨f, hf, hsum⟩ :=
    (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hy
  let input : ∀ s : ℝ, sourceDirectTaylorSmallEigenspaceFamily e M τ s :=
    fun s => ⟨f s, hf s⟩
  have hnorm_input : ‖y‖ ^ 2 = ∑ s ∈ f.support, ‖f s‖ ^ 2 := by
    rw [← hsum]
    simpa [Finsupp.sum, input] using
      (sourceDirectTaylorSmallEigenspaceFamily_orthogonal e M τ).norm_sum input f.support
  let output : ∀ s : ℝ, sourceDirectTaylorSmallImageFamily e M τ s := fun s =>
    ⟨sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompression e M (f s),
      ⟨f s, hf s, rfl⟩⟩
  have hnorm_output :
      ‖sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompression e M y‖ ^ 2 =
        ∑ s ∈ f.support,
          ‖sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompression e M (f s)‖ ^ 2 := by
    rw [← hsum]
    simp_rw [map_finsuppSum]
    simpa [Finsupp.sum, output] using
      (@OrthogonalFamily.norm_sum ℝ (shiftedLegendreL2HilbertSubspace r M) _ _ _ ℝ
        (fun s => sourceDirectTaylorSmallImageFamily e M τ s)
        (fun s => inferInstance)
        (fun s => Submodule.innerProductSpace _)
        (fun s => (sourceDirectTaylorSmallImageFamily e M τ s).subtypeₗᵢ)
        (sourceDirectTaylorSmallImageFamily_orthogonal e M τ) output f.support)
  calc
    ‖sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompression e M y‖ ^ 2 =
        ∑ s ∈ f.support,
          ‖sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompression e M (f s)‖ ^ 2 := hnorm_output
    _ = ∑ s ∈ f.support, s * ‖f s‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro s hs
      have hfs : f s ≠ 0 := Finsupp.mem_support_iff.mp hs
      have hsmall : 0 < s ∧ s < τ ^ 2 := by
        by_contra hsmall
        have hsbot : f s ∈ (⊥ : Submodule ℝ (InitialAmplitudeEuclideanSpace n)) := by
          simpa [sourceDirectTaylorSmallEigenspaceFamily, hsmall] using hf s
        exact hfs (by simpa using hsbot)
      have hfeig : (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanGram e M) (f s) = s • f s :=
        Module.End.mem_eigenspace_iff.mp
          (by simpa [sourceDirectTaylorSmallEigenspaceFamily, hsmall] using hf s)
      rw [← inner_sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanGram_self, hfeig,
        real_inner_smul_left, real_inner_self_eq_norm_sq]
    _ ≤ ∑ s ∈ f.support, τ ^ 2 * ‖f s‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro s hs
      have hfs : f s ≠ 0 := Finsupp.mem_support_iff.mp hs
      have hsmall : 0 < s ∧ s < τ ^ 2 := by
        by_contra hsmall
        have hsbot : f s ∈ (⊥ : Submodule ℝ (InitialAmplitudeEuclideanSpace n)) := by
          simpa [sourceDirectTaylorSmallEigenspaceFamily, hsmall] using hf s
        exact hfs (by simpa using hsbot)
      exact mul_le_mul_of_nonneg_right hsmall.2.le (sq_nonneg ‖f s‖)
    _ = τ ^ 2 * ∑ s ∈ f.support, ‖f s‖ ^ 2 := by
      rw [Finset.mul_sum]
    _ = τ ^ 2 * ‖y‖ ^ 2 := by rw [hnorm_input]

/-- The direct-Taylor source compression contracts the small spectral
projector by its threshold. -/
theorem norm_sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompression_smallProjection_apply_le
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) {τ : ℝ} (hτ : 0 < τ)
    (x : InitialAmplitudeEuclideanSpace n) :
    ‖sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompression e M
        (sourceDirectTaylorSmallSingularProjection e M τ x)‖ ≤ τ * ‖x‖ := by
  have hmem : sourceDirectTaylorSmallSingularProjection e M τ x ∈
      sourceDirectTaylorSmallSingularSubspace e M τ := by
    rw [sourceDirectTaylorSmallSingularProjection]
    exact Submodule.starProjection_apply_mem _ _
  have hsq :=
    sq_norm_sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompression_le_small_threshold
      e M τ hmem
  have hsmall :
      ‖sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompression e M
          (sourceDirectTaylorSmallSingularProjection e M τ x)‖ ^ 2 ≤
        (τ * ‖sourceDirectTaylorSmallSingularProjection e M τ x‖) ^ 2 := by
    calc
      ‖sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompression e M
          (sourceDirectTaylorSmallSingularProjection e M τ x)‖ ^ 2 ≤
          τ ^ 2 * ‖sourceDirectTaylorSmallSingularProjection e M τ x‖ ^ 2 := hsq
      _ = (τ * ‖sourceDirectTaylorSmallSingularProjection e M τ x‖) ^ 2 := by ring
  have hcontraction :
      ‖sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompression e M
          (sourceDirectTaylorSmallSingularProjection e M τ x)‖ ≤
        τ * ‖sourceDirectTaylorSmallSingularProjection e M τ x‖ :=
    le_of_sq_le_sq hsmall (mul_nonneg hτ.le (norm_nonneg _))
  calc
    ‖sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompression e M
        (sourceDirectTaylorSmallSingularProjection e M τ x)‖ ≤
      τ * ‖sourceDirectTaylorSmallSingularProjection e M τ x‖ := hcontraction
    _ ≤ τ * ‖x‖ := by
      apply mul_le_mul_of_nonneg_left _ hτ.le
      rw [sourceDirectTaylorSmallSingularProjection]
      exact (sourceDirectTaylorSmallSingularSubspace e M τ).norm_starProjection_apply_le x

/-- The direct-Taylor source compression has operator norm at most the
threshold on its small spectral projector. -/
theorem opNorm_sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompression_comp_sourceDirectTaylorSmallSingularProjection_le
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    ‖(sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompression e M).toContinuousLinearMap.comp
        (sourceDirectTaylorSmallSingularProjection e M τ)‖ ≤ τ := by
  apply ContinuousLinearMap.opNorm_le_bound _ hτ.le
  intro x
  rw [ContinuousLinearMap.comp_apply]
  exact
    norm_sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompression_smallProjection_apply_le
      e M hτ x

end

end MMNNTrain
