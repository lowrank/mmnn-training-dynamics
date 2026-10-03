import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationAmplitudeThresholdSubspaces
import Mathlib.Analysis.InnerProductSpace.Subspace

/-!
The finite spectral calculation behind the small-singular contraction.

The threshold space is an `iSup` over real eigenvalues, so the proof expands
each of its vectors as a finite eigenspace sum and applies Pythagoras before
and after the source compression.
-/

namespace MMNNTrain

noncomputable section

private noncomputable def sourceSmallEigenspaceFamily {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (τ s : ℝ) :
    Submodule ℝ (InitialAmplitudeEuclideanSpace n) :=
  if 0 < s ∧ s < τ ^ 2 then
    Module.End.eigenspace (sourceShiftedLegendreL2HilbertEuclideanGram e M) s else ⊥

private theorem sourceSmallSingularSubspace_eq_iSup_sourceSmallEigenspaceFamily {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (τ : ℝ) :
    sourceSmallSingularSubspace e M τ =
      ⨆ s : ℝ, sourceSmallEigenspaceFamily e M τ s := rfl

private theorem sourceSmallEigenspaceFamily_orthogonal {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (τ : ℝ) :
    OrthogonalFamily ℝ (fun s => sourceSmallEigenspaceFamily e M τ s)
      fun s => (sourceSmallEigenspaceFamily e M τ s).subtypeₗᵢ := by
  apply OrthogonalFamily.of_pairwise
  intro s t hst
  change sourceSmallEigenspaceFamily e M τ s ⟂ sourceSmallEigenspaceFamily e M τ t
  by_cases hs : 0 < s ∧ s < τ ^ 2
  · rw [sourceSmallEigenspaceFamily, ite_eq_left hs]
    by_cases ht : 0 < t ∧ t < τ ^ 2
    · rw [sourceSmallEigenspaceFamily, ite_eq_left ht]
      exact
        (sourceShiftedLegendreL2HilbertEuclideanGram_isSymmetric e M).orthogonalFamily_eigenspaces.isOrtho hst
    · rw [sourceSmallEigenspaceFamily, ite_eq_right ht]
      exact Submodule.isOrtho_bot_right
  · rw [sourceSmallEigenspaceFamily, ite_eq_right hs]
    exact Submodule.isOrtho_bot_left

private noncomputable def sourceSmallImageFamily {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (τ s : ℝ) :
    Submodule ℝ (shiftedLegendreL2HilbertSubspace r M) :=
  (sourceSmallEigenspaceFamily e M τ s).map
    (sourceShiftedLegendreL2HilbertEuclideanCompression e M).toLinearMap

private theorem sourceSmallImageFamily_orthogonal {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (τ : ℝ) :
    OrthogonalFamily ℝ (fun s => sourceSmallImageFamily e M τ s)
      fun s => (sourceSmallImageFamily e M τ s).subtypeₗᵢ := by
  let _ : FiniteDimensional ℝ (shiftedLegendreL2HilbertSubspace r M) :=
    finiteDimensional_shiftedLegendreL2HilbertSubspace r M
  apply OrthogonalFamily.of_pairwise
  intro s t hst
  change sourceSmallImageFamily e M τ s ⟂ sourceSmallImageFamily e M τ t
  rw [Submodule.isOrtho_iff_inner_eq]
  intro u hu v hv
  rcases hu with ⟨x, hx, rfl⟩
  rcases hv with ⟨y, hy, rfl⟩
  by_cases hs : 0 < s ∧ s < τ ^ 2
  · have hx' : x ∈ Module.End.eigenspace
        (sourceShiftedLegendreL2HilbertEuclideanGram e M) s := by
      simpa [sourceSmallEigenspaceFamily, hs] using hx
    by_cases ht : 0 < t ∧ t < τ ^ 2
    · have hy' : y ∈ Module.End.eigenspace
          (sourceShiftedLegendreL2HilbertEuclideanGram e M) t := by
        simpa [sourceSmallEigenspaceFamily, ht] using hy
      have hxy :=
        (sourceShiftedLegendreL2HilbertEuclideanGram_isSymmetric e M).orthogonalFamily_eigenspaces.isOrtho hst
      have hxeq := Module.End.mem_eigenspace_iff.mp hx'
      calc
        inner ℝ
            (sourceShiftedLegendreL2HilbertEuclideanCompression e M x)
            (sourceShiftedLegendreL2HilbertEuclideanCompression e M y) =
          inner ℝ (sourceShiftedLegendreL2HilbertEuclideanGram e M x) y := by
            rw [sourceShiftedLegendreL2HilbertEuclideanGram, LinearMap.comp_apply]
            exact (LinearMap.adjoint_inner_left
              (sourceShiftedLegendreL2HilbertEuclideanCompression e M).toLinearMap y
              ((sourceShiftedLegendreL2HilbertEuclideanCompression e M).toLinearMap x)).symm
        _ = inner ℝ (s • x) y := by rw [hxeq]
        _ = 0 := by rw [real_inner_smul_left, hxy.inner_eq hx' hy', mul_zero]
    · rw [sourceSmallEigenspaceFamily, ite_eq_right ht] at hy
      have hy0 : y = 0 := by
        change y = 0 at hy
        exact hy
      subst y
      simp
  · rw [sourceSmallEigenspaceFamily, ite_eq_right hs] at hx
    have hx0 : x = 0 := by
      change x = 0 at hx
      exact hx
    subst x
    simp

private theorem sq_norm_sourceCompression_le_small_threshold {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (τ : ℝ)
    {y : InitialAmplitudeEuclideanSpace n} (hy : y ∈ sourceSmallSingularSubspace e M τ) :
    ‖sourceShiftedLegendreL2HilbertEuclideanCompression e M y‖ ^ 2 ≤
      τ ^ 2 * ‖y‖ ^ 2 := by
  rw [sourceSmallSingularSubspace_eq_iSup_sourceSmallEigenspaceFamily] at hy
  obtain ⟨f, hf, hsum⟩ :=
    (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hy
  let input : ∀ s : ℝ, sourceSmallEigenspaceFamily e M τ s :=
    fun s => ⟨f s, hf s⟩
  have hnorm_input : ‖y‖ ^ 2 = ∑ s ∈ f.support, ‖f s‖ ^ 2 := by
    rw [← hsum]
    simpa [Finsupp.sum, input] using
      (sourceSmallEigenspaceFamily_orthogonal e M τ).norm_sum input f.support
  let output : ∀ s : ℝ, sourceSmallImageFamily e M τ s := fun s =>
    ⟨sourceShiftedLegendreL2HilbertEuclideanCompression e M (f s),
      ⟨f s, hf s, rfl⟩⟩
  have hnorm_output :
      ‖sourceShiftedLegendreL2HilbertEuclideanCompression e M y‖ ^ 2 =
        ∑ s ∈ f.support,
          ‖sourceShiftedLegendreL2HilbertEuclideanCompression e M (f s)‖ ^ 2 := by
    rw [← hsum]
    simp_rw [map_finsuppSum]
    simpa [Finsupp.sum, output] using
      (@OrthogonalFamily.norm_sum ℝ (shiftedLegendreL2HilbertSubspace r M) _ _ _ ℝ
        (fun s => sourceSmallImageFamily e M τ s)
        (fun s => inferInstance)
        (fun s => Submodule.innerProductSpace _)
        (fun s => (sourceSmallImageFamily e M τ s).subtypeₗᵢ)
        (sourceSmallImageFamily_orthogonal e M τ) output f.support)
  calc
    ‖sourceShiftedLegendreL2HilbertEuclideanCompression e M y‖ ^ 2 =
        ∑ s ∈ f.support,
          ‖sourceShiftedLegendreL2HilbertEuclideanCompression e M (f s)‖ ^ 2 := hnorm_output
    _ = ∑ s ∈ f.support, s * ‖f s‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro s hs
      have hfs : f s ≠ 0 := Finsupp.mem_support_iff.mp hs
      have hsmall : 0 < s ∧ s < τ ^ 2 := by
        by_contra hsmall
        have hsbot : f s ∈ (⊥ : Submodule ℝ (InitialAmplitudeEuclideanSpace n)) := by
          simpa [sourceSmallEigenspaceFamily, hsmall] using hf s
        exact hfs (by simpa using hsbot)
      have hfeig : (sourceShiftedLegendreL2HilbertEuclideanGram e M) (f s) = s • f s :=
        Module.End.mem_eigenspace_iff.mp (by simpa [sourceSmallEigenspaceFamily, hsmall] using hf s)
      rw [← inner_sourceShiftedLegendreL2HilbertEuclideanGram_self, hfeig,
        real_inner_smul_left, real_inner_self_eq_norm_sq]
    _ ≤ ∑ s ∈ f.support, τ ^ 2 * ‖f s‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro s hs
      have hfs : f s ≠ 0 := Finsupp.mem_support_iff.mp hs
      have hsmall : 0 < s ∧ s < τ ^ 2 := by
        by_contra hsmall
        have hsbot : f s ∈ (⊥ : Submodule ℝ (InitialAmplitudeEuclideanSpace n)) := by
          simpa [sourceSmallEigenspaceFamily, hsmall] using hf s
        exact hfs (by simpa using hsbot)
      exact mul_le_mul_of_nonneg_right hsmall.2.le (sq_nonneg ‖f s‖)
    _ = τ ^ 2 * ∑ s ∈ f.support, ‖f s‖ ^ 2 := by
      rw [Finset.mul_sum]
    _ = τ ^ 2 * ‖y‖ ^ 2 := by rw [hnorm_input]

/-- The source compression contracts the small spectral projector by its
threshold. -/
theorem norm_sourceShiftedLegendreL2HilbertEuclideanCompression_smallProjection_apply_le
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) {τ : ℝ} (hτ : 0 < τ)
    (x : InitialAmplitudeEuclideanSpace n) :
    ‖sourceShiftedLegendreL2HilbertEuclideanCompression e M
        (sourceSmallSingularProjection e M τ x)‖ ≤ τ * ‖x‖ := by
  have hmem : sourceSmallSingularProjection e M τ x ∈ sourceSmallSingularSubspace e M τ := by
    rw [sourceSmallSingularProjection]
    exact Submodule.starProjection_apply_mem _ _
  have hsq := sq_norm_sourceCompression_le_small_threshold e M τ hmem
  have hsmall :
      ‖sourceShiftedLegendreL2HilbertEuclideanCompression e M
          (sourceSmallSingularProjection e M τ x)‖ ^ 2 ≤
        (τ * ‖sourceSmallSingularProjection e M τ x‖) ^ 2 := by
    convert hsq using 1 ; ring
  have hcontraction :
      ‖sourceShiftedLegendreL2HilbertEuclideanCompression e M
          (sourceSmallSingularProjection e M τ x)‖ ≤
        τ * ‖sourceSmallSingularProjection e M τ x‖ :=
    le_of_sq_le_sq hsmall (mul_nonneg hτ.le (norm_nonneg _))
  calc
    ‖sourceShiftedLegendreL2HilbertEuclideanCompression e M
        (sourceSmallSingularProjection e M τ x)‖ ≤
      τ * ‖sourceSmallSingularProjection e M τ x‖ := hcontraction
    _ ≤ τ * ‖x‖ := by
      apply mul_le_mul_of_nonneg_left _ hτ.le
      rw [sourceSmallSingularProjection]
      exact (sourceSmallSingularSubspace e M τ).norm_starProjection_apply_le x

/-- The operator norm of the source compression on the small spectral
projector is at most its threshold. -/
theorem opNorm_sourceShiftedLegendreL2HilbertEuclideanCompression_comp_sourceSmallSingularProjection_le
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    ‖(sourceShiftedLegendreL2HilbertEuclideanCompression e M).comp
        (sourceSmallSingularProjection e M τ)‖ ≤ τ := by
  apply ContinuousLinearMap.opNorm_le_bound _ hτ.le
  intro x
  rw [ContinuousLinearMap.comp_apply]
  exact
    norm_sourceShiftedLegendreL2HilbertEuclideanCompression_smallProjection_apply_le e M hτ x

end

end MMNNTrain
