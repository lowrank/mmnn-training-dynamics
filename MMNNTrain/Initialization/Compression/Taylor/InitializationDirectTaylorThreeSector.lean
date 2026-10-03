import MMNNTrain.Initialization.Compression.Taylor.InitializationDirectTaylorThresholdContraction

/-!
The exact three-sector spectral bookkeeping for the direct-Taylor
compression.

This only packages the finite Euclidean Gram decomposition: the active
(high and small) sector has the established polynomial rank budget, the
small sector contracts at its named threshold, and the null sector is
annihilated by the compression.  It makes no population-covariance or
gradient-dynamics claim.
-/

namespace MMNNTrain

noncomputable section

private theorem sourceDirectTaylorHighSingularSubspace_orthogonal_small {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (τ : ℝ) :
    sourceDirectTaylorHighSingularSubspace e M τ ⟂
      sourceDirectTaylorSmallSingularSubspace e M τ := by
  rw [sourceDirectTaylorHighSingularSubspace, sourceDirectTaylorSmallSingularSubspace,
    Submodule.isOrtho_iSup_left]
  intro s
  rw [Submodule.isOrtho_iSup_right]
  intro t
  by_cases hs : τ ^ 2 ≤ s
  · rw [ite_eq_left hs]
    by_cases ht : 0 < t ∧ t < τ ^ 2
    · rw [ite_eq_left ht]
      apply (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanGram_isSymmetric e M).orthogonalFamily_eigenspaces.isOrtho
      intro hst
      rw [← hst] at ht
      exact (not_lt_of_ge hs) ht.2
    · rw [ite_eq_right ht]
      exact Submodule.isOrtho_bot_right
  · rw [ite_eq_right hs]
    exact Submodule.isOrtho_bot_left

private theorem sourceDirectTaylorHighSingularSubspace_orthogonal_null {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    sourceDirectTaylorHighSingularSubspace e M τ ⟂
      sourceDirectTaylorNullSingularSubspace e M := by
  rw [sourceDirectTaylorHighSingularSubspace, Submodule.isOrtho_iSup_left]
  intro s
  by_cases hs : τ ^ 2 ≤ s
  · rw [ite_eq_left hs]
    apply (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanGram_isSymmetric e M).orthogonalFamily_eigenspaces.isOrtho
    exact ne_of_gt (lt_of_lt_of_le (sq_pos_of_pos hτ) hs)
  · rw [ite_eq_right hs]
    exact Submodule.isOrtho_bot_left

private theorem sourceDirectTaylorSmallSingularSubspace_orthogonal_null {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (τ : ℝ) :
    sourceDirectTaylorSmallSingularSubspace e M τ ⟂
      sourceDirectTaylorNullSingularSubspace e M := by
  rw [sourceDirectTaylorSmallSingularSubspace, Submodule.isOrtho_iSup_left]
  intro s
  by_cases hs : 0 < s ∧ s < τ ^ 2
  · rw [ite_eq_left hs]
    apply (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanGram_isSymmetric e M).orthogonalFamily_eigenspaces.isOrtho
    exact ne_of_gt hs.1
  · rw [ite_eq_right hs]
    exact Submodule.isOrtho_bot_left

/-- The high, small, and null direct-Taylor spectral projectors sum to the
identity. -/
theorem sourceDirectTaylorThresholdProjections_sum_eq_id {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    sourceDirectTaylorHighSingularProjection e M τ +
        sourceDirectTaylorSmallSingularProjection e M τ +
      sourceDirectTaylorNullSingularProjection e M = ContinuousLinearMap.id ℝ _ := by
  let V : Fin 3 → Submodule ℝ (InitialAmplitudeEuclideanSpace n) :=
    ![sourceDirectTaylorHighSingularSubspace e M τ,
      sourceDirectTaylorSmallSingularSubspace e M τ,
      sourceDirectTaylorNullSingularSubspace e M]
  let _ : ∀ i : Fin 3, CompleteSpace (V i) := fun i =>
    FiniteDimensional.complete ℝ (V i)
  have hV : OrthogonalFamily ℝ (fun i => V i) fun i => (V i).subtypeₗᵢ := by
    apply OrthogonalFamily.of_pairwise
    intro i j hij
    change V i ⟂ V j
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · simpa [V] using sourceDirectTaylorHighSingularSubspace_orthogonal_small e M τ
    · simpa [V] using sourceDirectTaylorHighSingularSubspace_orthogonal_null e M hτ
    · simpa [V] using (sourceDirectTaylorHighSingularSubspace_orthogonal_small e M τ).symm
    · exact False.elim (hij rfl)
    · simpa [V] using sourceDirectTaylorSmallSingularSubspace_orthogonal_null e M τ
    · simpa [V] using (sourceDirectTaylorHighSingularSubspace_orthogonal_null e M hτ).symm
    · simpa [V] using (sourceDirectTaylorSmallSingularSubspace_orthogonal_null e M τ).symm
    · exact False.elim (hij rfl)
  have htop : ⨆ i, V i = ⊤ := by
    simpa [V] using sourceDirectTaylorThresholdSubspaces_sup_eq_top e M τ
  apply ContinuousLinearMap.ext
  intro x
  simpa [add_assoc, V, Fin.sum_univ_succ, sourceDirectTaylorHighSingularProjection,
    sourceDirectTaylorSmallSingularProjection, sourceDirectTaylorNullSingularProjection] using
    hV.sum_projection_of_mem_iSup x (htop.ge Submodule.mem_top)

/-- Reusable finite three-sector certificate for the direct-Taylor
compression. -/
theorem sourceDirectTaylorThreeSectorCertificate {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    sourceDirectTaylorHighSingularProjection e M τ +
        sourceDirectTaylorSmallSingularProjection e M τ +
      sourceDirectTaylorNullSingularProjection e M = ContinuousLinearMap.id ℝ _ ∧
    Module.finrank ℝ
        ↥(sourceDirectTaylorHighSingularSubspace e M τ ⊔
          sourceDirectTaylorSmallSingularSubspace e M τ) ≤ (r + 1) * (M + 1) ∧
    ‖(sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompression e M).toContinuousLinearMap.comp
        (sourceDirectTaylorSmallSingularProjection e M τ)‖ ≤ τ ∧
    (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompression e M) ∘ₗ
        (sourceDirectTaylorNullSingularProjection e M).toLinearMap = 0 := by
  exact ⟨sourceDirectTaylorThresholdProjections_sum_eq_id e M hτ,
    finrank_sourceDirectTaylorHighSupSmallSingularSubspace_le e M hτ,
    opNorm_sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompression_comp_sourceDirectTaylorSmallSingularProjection_le
      e M hτ,
    sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompression_comp_nullProjection e M⟩

end

end MMNNTrain
