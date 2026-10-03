import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryHiddenPointEnergy

namespace MMNNTrain

noncomputable section

private theorem sqrt_sum_sq_sub_le_sqrt_sum_sq_cross {r : ℕ} (v w : Fin r → ℝ) :
    Real.sqrt (∑ i, v i ^ 2) - Real.sqrt (∑ i, w i ^ 2) ≤
      Real.sqrt (∑ i, (v i - w i) ^ 2) := by
  let V : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 v
  let W : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 w
  have hV : ‖V‖ = Real.sqrt (∑ i, v i ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    simp [V, Real.norm_eq_abs, sq_abs]
  have hW : ‖W‖ = Real.sqrt (∑ i, w i ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    simp [W, Real.norm_eq_abs, sq_abs]
  have hVW : ‖V - W‖ = Real.sqrt (∑ i, (v i - w i) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    simp [V, W, Real.norm_eq_abs, sq_abs]
  rw [← hV, ← hW, ← hVW]
  have htriangle : ‖V‖ ≤ ‖V - W‖ + ‖W‖ := by
    calc
      ‖V‖ = ‖(V - W) + W‖ := by rw [sub_add_cancel]
      _ ≤ ‖V - W‖ + ‖W‖ := norm_add_le _ _
  linarith

theorem fullEntryEvent_initialHiddenKickPointScoreEnergyAtLeast_firstKick_crossPointEnergy_lower
    {n r : ℕ} (B A W H : ℝ) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H) {target : ℝ → ℝ}
    (htarget : Continuous target) (hn : n ≠ 0) (expansion x y q : ℝ)
    (hq : 0 ≤ q)
    (hscore : initialHiddenKickPointScoreEnergyAtLeast
      (nonAmplitudeEnvironmentTuple n r z) target
      (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x q)
    (hmargin : 0 ≤ Real.sqrt ((r : ℝ) * expansion ^ 2 * q) -
      2 * Real.sqrt ((r : ℝ) * (((n : ℝ) + 1) * H) ^ 2)) :
    (Real.sqrt ((r : ℝ) * expansion ^ 2 * q) -
      2 * Real.sqrt ((r : ℝ) * (((n : ℝ) + 1) * H) ^ 2)) ^ 2 ≤
      ∑ i, (hiddenCoordinate (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target)
          (etaKick n r expansion)) i x -
        hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i y) ^ 2 := by
  let bound : ℝ := (r : ℝ) * (((n : ℝ) + 1) * H) ^ 2
  let post : Fin r → ℝ := fun i =>
    hiddenCoordinate (decodeInitialization z).1
      (simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target)
        (etaKick n r expansion)) i x
  let old : Fin r → ℝ := fun i =>
    hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i y
  have hpost : Real.sqrt ((r : ℝ) * expansion ^ 2 * q) - Real.sqrt bound ≤
      Real.sqrt (∑ i, post i ^ 2) := by
    simpa only [post, bound] using
      initialHiddenKickPointScoreEnergyAtLeast_firstKick_hiddenPointEnergy_sqrt_lower
        z htarget hn expansion x q bound hq
        (fullEntryEvent_sum_sq_decoded_hiddenCoordinate_le B A W H z hz x) hscore
  have hold : Real.sqrt (∑ i, old i ^ 2) ≤ Real.sqrt bound := by
    apply Real.sqrt_le_sqrt
    simpa only [old, bound] using
      fullEntryEvent_sum_sq_decoded_hiddenCoordinate_le B A W H z hz y
  have hcross := sqrt_sum_sq_sub_le_sqrt_sum_sq_cross post old
  have hcross_nonneg : 0 ≤ ∑ i, (post i - old i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  change (Real.sqrt ((r : ℝ) * expansion ^ 2 * q) - 2 * Real.sqrt bound) ^ 2 ≤
    ∑ i, (post i - old i) ^ 2
  rw [← Real.sq_sqrt hcross_nonneg]
  apply (sq_le_sq₀ (by simpa only [bound] using hmargin) (Real.sqrt_nonneg _)).mpr
  linarith

end

end MMNNTrain
