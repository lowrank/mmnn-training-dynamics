import MMNNTrain.InitializationDirectTaylorH10Field

/-!
Heterogeneous finite aggregation for standardized direct-Taylor `H^10`
source jets.  Output and response columns may carry distinct deterministic
envelopes.
-/

namespace MMNNTrain

noncomputable section

/-- Individual standardized output bounds `U k` and response bounds `V k i`
give the literal finite squared Hilbert--Schmidt envelope.  This is a
deterministic finite-sum statement with no probability or rate assertion. -/
theorem sourceInitialAmplitudeDirectTaylorRemainderH10JetHSNorm_sq_le_of_heterogeneous_bounds
    {n r : ℕ} (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (M : ℕ) (hM : 10 ≤ M) (U : Fin n → ℝ) (V : Fin n → Fin r → ℝ)
    (hU : ∀ k, ‖sourceInitialAmplitudeDirectTaylorRemainderH10Jet
      fixed trainable none k M hM‖ ≤ U k)
    (hV : ∀ k i, ‖sourceInitialAmplitudeDirectTaylorRemainderH10Jet
      fixed trainable (some i) k M hM‖ ≤ V k i) :
    sourceInitialAmplitudeDirectTaylorRemainderH10JetHSNorm fixed trainable M hM ^ 2 ≤
      (∑ k, U k ^ 2) + ∑ i, ∑ k, V k i ^ 2 := by
  unfold sourceInitialAmplitudeDirectTaylorRemainderH10JetHSNorm
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fintype.sum_prod_type, Fintype.sum_option]
  apply add_le_add
  · apply Finset.sum_le_sum
    intro k _
    exact (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans (hU k))).mpr (hU k)
  · apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro k _
    exact (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans (hV k i))).mpr (hV k i)

end

end MMNNTrain
