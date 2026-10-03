import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationAmplitudeSourceGram
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
Threshold spectral subspaces for the positive Gram operator `S₀† S₀`.
The threshold is squared because the Gram eigenvalues are squared singular
values.  This file constructs the actual orthogonal projectors and their
sum-to-identity formula; the small-singular operator bound is proved in the
companion contraction module.
-/

namespace MMNNTrain

noncomputable section

/-- The eigenspaces whose squared singular values are at least `τ²`. -/
noncomputable def sourceHighSingularSubspace {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (τ : ℝ) :
    Submodule ℝ (InitialAmplitudeEuclideanSpace n) :=
  iSup fun s : ℝ => if τ ^ 2 ≤ s then
    Module.End.eigenspace (sourceShiftedLegendreL2HilbertEuclideanGram e M) s else ⊥

/-- The eigenspaces whose squared singular values lie strictly between zero
and `τ²`. -/
noncomputable def sourceSmallSingularSubspace {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (τ : ℝ) :
    Submodule ℝ (InitialAmplitudeEuclideanSpace n) :=
  iSup fun s : ℝ => if 0 < s ∧ s < τ ^ 2 then
    Module.End.eigenspace (sourceShiftedLegendreL2HilbertEuclideanGram e M) s else ⊥

/-- The null singular subspace of the source compression. -/
noncomputable def sourceNullSingularSubspace {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    Submodule ℝ (InitialAmplitudeEuclideanSpace n) :=
  Module.End.eigenspace (sourceShiftedLegendreL2HilbertEuclideanGram e M) 0

/-- Every nonzero eigenspace of the Gram operator lies in its range. -/
theorem sourceGram_eigenspace_le_range_of_ne_zero {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) {s : ℝ} (hs : s ≠ 0) :
    Module.End.eigenspace (sourceShiftedLegendreL2HilbertEuclideanGram e M) s ≤
      (sourceShiftedLegendreL2HilbertEuclideanGram e M).range := by
  intro x hx
  rw [Module.End.mem_eigenspace_iff] at hx
  refine ⟨s⁻¹ • x, ?_⟩
  rw [map_smul, hx, smul_smul, inv_mul_cancel₀ hs, one_smul]

/-- At positive threshold, the high-singular subspace lies in the Gram range. -/
theorem sourceHighSingularSubspace_le_gram_range {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    sourceHighSingularSubspace e M τ ≤
      (sourceShiftedLegendreL2HilbertEuclideanGram e M).range := by
  rw [sourceHighSingularSubspace]
  refine iSup_le fun s => ?_
  by_cases hs : τ ^ 2 ≤ s
  · rw [ite_eq_left hs]
    apply sourceGram_eigenspace_le_range_of_ne_zero e M
    exact ne_of_gt (lt_of_lt_of_le (sq_pos_of_pos hτ) hs)
  · simp [hs]

/-- The small-singular subspace lies in the Gram range without any condition
on the threshold. -/
theorem sourceSmallSingularSubspace_le_gram_range {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (τ : ℝ) :
    sourceSmallSingularSubspace e M τ ≤
      (sourceShiftedLegendreL2HilbertEuclideanGram e M).range := by
  rw [sourceSmallSingularSubspace]
  refine iSup_le fun s => ?_
  by_cases hs : 0 < s ∧ s < τ ^ 2
  · rw [ite_eq_left hs]
    exact sourceGram_eigenspace_le_range_of_ne_zero e M (ne_of_gt hs.1)
  · simp [hs]

/-- The active threshold subspace has rank at most the source compression
count. -/
theorem finrank_sourceHighSupSmallSingularSubspace_le {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    Module.finrank ℝ
        ↥(sourceHighSingularSubspace e M τ ⊔ sourceSmallSingularSubspace e M τ) ≤
      (r + 1) * (M + 1) := by
  calc
    Module.finrank ℝ
        ↥(sourceHighSingularSubspace e M τ ⊔ sourceSmallSingularSubspace e M τ) ≤
      Module.finrank ℝ
        (sourceShiftedLegendreL2HilbertEuclideanGram e M).range :=
      Submodule.finrank_mono (sup_le
        (sourceHighSingularSubspace_le_gram_range e M hτ)
        (sourceSmallSingularSubspace_le_gram_range e M τ))
    _ ≤ (r + 1) * (M + 1) :=
      finrank_range_sourceShiftedLegendreL2HilbertEuclideanGram_le e M

/-- The eigenspaces of the positive source Gram operator span the Euclidean
amplitude space. -/
theorem iSup_sourceGram_eigenspace_eq_top {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    (⨆ s : ℝ, Module.End.eigenspace
      (sourceShiftedLegendreL2HilbertEuclideanGram e M) s) = ⊤ := by
  exact Submodule.orthogonal_eq_bot_iff.mp
    (sourceShiftedLegendreL2HilbertEuclideanGram_isSymmetric e M).orthogonalComplement_iSup_eigenspaces_eq_bot

/-- Each Gram eigenspace belongs to the threshold subspace sum. -/
theorem sourceGram_eigenspace_le_thresholdSubspaces {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) {τ s : ℝ} :
    Module.End.eigenspace (sourceShiftedLegendreL2HilbertEuclideanGram e M) s ≤
      sourceHighSingularSubspace e M τ ⊔ sourceSmallSingularSubspace e M τ ⊔
        sourceNullSingularSubspace e M := by
  intro x hx
  by_cases hx0 : x = 0
  · simp [hx0]
  have hs_nonneg : 0 ≤ s := by
    apply eigenvalue_nonneg_of_nonneg
      (Module.End.hasEigenvalue_of_hasEigenvector ⟨hx, hx0⟩)
    exact fun y =>
      (sourceShiftedLegendreL2HilbertEuclideanGram_isPositive e M).re_inner_nonneg_right y
  by_cases hs_high : τ ^ 2 ≤ s
  · have hx_high : x ∈ sourceHighSingularSubspace e M τ := by
      rw [sourceHighSingularSubspace]
      exact Submodule.mem_iSup_of_mem s (by simpa [hs_high] using hx)
    exact (show sourceHighSingularSubspace e M τ ≤
        sourceHighSingularSubspace e M τ ⊔ sourceSmallSingularSubspace e M τ ⊔
          sourceNullSingularSubspace e M from le_sup_left.trans le_sup_left) hx_high
  have hs_lt : s < τ ^ 2 := lt_of_not_ge hs_high
  by_cases hs_zero : s = 0
  · have hx_null : x ∈ sourceNullSingularSubspace e M := by
      simpa [sourceNullSingularSubspace, hs_zero] using hx
    exact (show sourceNullSingularSubspace e M ≤
        sourceHighSingularSubspace e M τ ⊔ sourceSmallSingularSubspace e M τ ⊔
          sourceNullSingularSubspace e M from le_sup_right) hx_null
  have hs_pos : 0 < s := lt_of_le_of_ne hs_nonneg (Ne.symm hs_zero)
  have hx_small : x ∈ sourceSmallSingularSubspace e M τ := by
    rw [sourceSmallSingularSubspace]
    exact Submodule.mem_iSup_of_mem s (by simpa [hs_pos, hs_lt] using hx)
  exact (show sourceSmallSingularSubspace e M τ ≤
      sourceHighSingularSubspace e M τ ⊔ sourceSmallSingularSubspace e M τ ⊔
        sourceNullSingularSubspace e M from le_sup_right.trans le_sup_left) hx_small

/-- The three spectral threshold subspaces span all standardized amplitude
coordinates. -/
theorem sourceThresholdSubspaces_sup_eq_top {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (τ : ℝ) :
    sourceHighSingularSubspace e M τ ⊔ sourceSmallSingularSubspace e M τ ⊔
      sourceNullSingularSubspace e M = ⊤ := by
  apply top_unique
  rw [← iSup_sourceGram_eigenspace_eq_top e M]
  exact iSup_le fun s => sourceGram_eigenspace_le_thresholdSubspaces e M

/-- The null singular subspace is exactly the kernel of the source
compression. -/
theorem sourceNullSingularSubspace_eq_ker_compression {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    sourceNullSingularSubspace e M =
      (sourceShiftedLegendreL2HilbertEuclideanCompression e M).toLinearMap.ker := by
  rw [sourceNullSingularSubspace, Module.End.eigenspace_zero,
    ker_sourceShiftedLegendreL2HilbertEuclideanGram]

/-- Orthogonal projector onto the high-singular source subspace. -/
noncomputable def sourceHighSingularProjection {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (τ : ℝ) :
    InitialAmplitudeEuclideanSpace n →L[ℝ] InitialAmplitudeEuclideanSpace n := by
  letI : CompleteSpace (sourceHighSingularSubspace e M τ) :=
    FiniteDimensional.complete ℝ (sourceHighSingularSubspace e M τ)
  exact (sourceHighSingularSubspace e M τ).starProjection

/-- Orthogonal projector onto the small-singular source subspace. -/
noncomputable def sourceSmallSingularProjection {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (τ : ℝ) :
    InitialAmplitudeEuclideanSpace n →L[ℝ] InitialAmplitudeEuclideanSpace n := by
  letI : CompleteSpace (sourceSmallSingularSubspace e M τ) :=
    FiniteDimensional.complete ℝ (sourceSmallSingularSubspace e M τ)
  exact (sourceSmallSingularSubspace e M τ).starProjection

/-- Orthogonal projector onto the null singular source subspace. -/
noncomputable def sourceNullSingularProjection {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    InitialAmplitudeEuclideanSpace n →L[ℝ] InitialAmplitudeEuclideanSpace n := by
  letI : CompleteSpace (sourceNullSingularSubspace e M) :=
    FiniteDimensional.complete ℝ (sourceNullSingularSubspace e M)
  exact (sourceNullSingularSubspace e M).starProjection

/-- High and small threshold subspaces are orthogonal. -/
theorem sourceHighSingularSubspace_orthogonal_small {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (τ : ℝ) :
    sourceHighSingularSubspace e M τ ⟂ sourceSmallSingularSubspace e M τ := by
  rw [sourceHighSingularSubspace, sourceSmallSingularSubspace,
    Submodule.isOrtho_iSup_left]
  intro s
  rw [Submodule.isOrtho_iSup_right]
  intro t
  by_cases hs : τ ^ 2 ≤ s
  · rw [ite_eq_left hs]
    by_cases ht : 0 < t ∧ t < τ ^ 2
    · rw [ite_eq_left ht]
      apply (sourceShiftedLegendreL2HilbertEuclideanGram_isSymmetric e M).orthogonalFamily_eigenspaces.isOrtho
      intro hst
      rw [← hst] at ht
      exact (not_lt_of_ge hs) ht.2
    · rw [ite_eq_right ht]
      exact Submodule.isOrtho_bot_right
  · rw [ite_eq_right hs]
    exact Submodule.isOrtho_bot_left

/-- High and null threshold subspaces are orthogonal. -/
theorem sourceHighSingularSubspace_orthogonal_null {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    sourceHighSingularSubspace e M τ ⟂ sourceNullSingularSubspace e M := by
  rw [sourceHighSingularSubspace, Submodule.isOrtho_iSup_left]
  intro s
  by_cases hs : τ ^ 2 ≤ s
  · rw [ite_eq_left hs]
    apply (sourceShiftedLegendreL2HilbertEuclideanGram_isSymmetric e M).orthogonalFamily_eigenspaces.isOrtho
    exact ne_of_gt (lt_of_lt_of_le (sq_pos_of_pos hτ) hs)
  · rw [ite_eq_right hs]
    exact Submodule.isOrtho_bot_left

/-- Small and null threshold subspaces are orthogonal. -/
theorem sourceSmallSingularSubspace_orthogonal_null {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (τ : ℝ) :
    sourceSmallSingularSubspace e M τ ⟂ sourceNullSingularSubspace e M := by
  rw [sourceSmallSingularSubspace, Submodule.isOrtho_iSup_left]
  intro s
  by_cases hs : 0 < s ∧ s < τ ^ 2
  · rw [ite_eq_left hs]
    apply (sourceShiftedLegendreL2HilbertEuclideanGram_isSymmetric e M).orthogonalFamily_eigenspaces.isOrtho
    exact ne_of_gt hs.1
  · rw [ite_eq_right hs]
    exact Submodule.isOrtho_bot_left

/-- The three threshold projectors sum to the identity. -/
theorem sourceThresholdProjections_sum_eq_id {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    sourceHighSingularProjection e M τ + sourceSmallSingularProjection e M τ +
      sourceNullSingularProjection e M = ContinuousLinearMap.id ℝ _ := by
  let V : Fin 3 → Submodule ℝ (InitialAmplitudeEuclideanSpace n) :=
    ![sourceHighSingularSubspace e M τ, sourceSmallSingularSubspace e M τ,
      sourceNullSingularSubspace e M]
  let _ : ∀ i : Fin 3, CompleteSpace (V i) := fun i =>
    FiniteDimensional.complete ℝ (V i)
  have hV : OrthogonalFamily ℝ (fun i => V i) fun i => (V i).subtypeₗᵢ := by
    apply OrthogonalFamily.of_pairwise
    intro i j hij
    change V i ⟂ V j
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · simpa [V] using sourceHighSingularSubspace_orthogonal_small e M τ
    · simpa [V] using sourceHighSingularSubspace_orthogonal_null e M hτ
    · simpa [V] using (sourceHighSingularSubspace_orthogonal_small e M τ).symm
    · exact False.elim (hij rfl)
    · simpa [V] using (sourceSmallSingularSubspace_orthogonal_null e M τ)
    · simpa [V] using (sourceHighSingularSubspace_orthogonal_null e M hτ).symm
    · simpa [V] using (sourceSmallSingularSubspace_orthogonal_null e M τ).symm
    · exact False.elim (hij rfl)
  have htop : ⨆ i, V i = ⊤ := by
    simpa [V] using sourceThresholdSubspaces_sup_eq_top e M τ
  apply ContinuousLinearMap.ext
  intro x
  simpa [add_assoc, V, Fin.sum_univ_succ, sourceHighSingularProjection, sourceSmallSingularProjection,
    sourceNullSingularProjection] using
    hV.sum_projection_of_mem_iSup x (htop.ge Submodule.mem_top)

/-- The high projector has precisely the designated threshold subspace as
its range. -/
theorem range_sourceHighSingularProjection {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (τ : ℝ) :
    LinearMap.range (sourceHighSingularProjection e M τ).toLinearMap =
      sourceHighSingularSubspace e M τ := by
  let _ : CompleteSpace (sourceHighSingularSubspace e M τ) :=
    FiniteDimensional.complete ℝ (sourceHighSingularSubspace e M τ)
  exact Submodule.range_starProjection (sourceHighSingularSubspace e M τ)

/-- The small projector has precisely the designated threshold subspace as
its range. -/
theorem range_sourceSmallSingularProjection {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (τ : ℝ) :
    LinearMap.range (sourceSmallSingularProjection e M τ).toLinearMap =
      sourceSmallSingularSubspace e M τ := by
  let _ : CompleteSpace (sourceSmallSingularSubspace e M τ) :=
    FiniteDimensional.complete ℝ (sourceSmallSingularSubspace e M τ)
  exact Submodule.range_starProjection (sourceSmallSingularSubspace e M τ)

/-- The null projector has precisely the kernel of the source compression as
its range. -/
theorem range_sourceNullSingularProjection {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    LinearMap.range (sourceNullSingularProjection e M).toLinearMap =
      (sourceShiftedLegendreL2HilbertEuclideanCompression e M).toLinearMap.ker := by
  rw [show LinearMap.range (sourceNullSingularProjection e M).toLinearMap =
      sourceNullSingularSubspace e M from by
        let _ : CompleteSpace (sourceNullSingularSubspace e M) :=
          FiniteDimensional.complete ℝ (sourceNullSingularSubspace e M)
        exact Submodule.range_starProjection (sourceNullSingularSubspace e M),
    sourceNullSingularSubspace_eq_ker_compression]

/-- The source compression annihilates its null spectral projector. -/
theorem sourceShiftedLegendreL2HilbertEuclideanCompression_comp_sourceNullSingularProjection
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    (sourceShiftedLegendreL2HilbertEuclideanCompression e M).toLinearMap ∘ₗ
      (sourceNullSingularProjection e M).toLinearMap = 0 := by
  apply LinearMap.ext
  intro x
  change (sourceShiftedLegendreL2HilbertEuclideanCompression e M).toLinearMap
    (sourceNullSingularProjection e M x) = 0
  rw [← LinearMap.mem_ker, ← sourceNullSingularSubspace_eq_ker_compression]
  exact Submodule.starProjection_apply_mem _ _

end

end MMNNTrain
