import MMNNTrain.Initialization.EntryKick.Fields.InitializationFirstKickScoreShell

namespace MMNNTrain

noncomputable section

private theorem sqrt_sum_sq_sub_le_sqrt_sum_sq {r : ℕ} (v w : Fin r → ℝ) :
    Real.sqrt (∑ i, (v i - w i) ^ 2) - Real.sqrt (∑ i, w i ^ 2) ≤
      Real.sqrt (∑ i, v i ^ 2) := by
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
  linarith [norm_sub_le V W]

theorem initialHiddenKickChordScoreEnergyAtLeast_firstKick_hiddenChordEnergy_sqrt_lower
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) {target : ℝ → ℝ}
    (htarget : Continuous target) (hn : n ≠ 0) (expansion x y q initialBound : ℝ)
    (hq : 0 ≤ q)
    (hinitial : ∑ i, (hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x -
      hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i y) ^ 2 ≤ initialBound)
    (hscore : initialHiddenKickChordScoreEnergyAtLeast
      (nonAmplitudeEnvironmentTuple n r z) target
      (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y q) :
    Real.sqrt ((r : ℝ) * expansion ^ 2 * q) - Real.sqrt initialBound ≤
      Real.sqrt (∑ i, (hiddenCoordinate (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target)
          (etaKick n r expansion)) i x -
        hiddenCoordinate (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target)
            (etaKick n r expansion)) i y) ^ 2) := by
  let old : Fin r → ℝ := fun i =>
    hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x -
      hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i y
  let post : Fin r → ℝ := fun i =>
    hiddenCoordinate (decodeInitialization z).1
      (simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target)
        (etaKick n r expansion)) i x -
      hiddenCoordinate (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target)
          (etaKick n r expansion)) i y
  have hdisplacement : (r : ℝ) * expansion ^ 2 * q ≤ ∑ i, (post i - old i) ^ 2 := by
    simpa only [post, old, initialHiddenCoordinateFromEnvironment_nonAmplitudeEnvironmentTuple] using
      initialHiddenKickChordScoreEnergyAtLeast_firstKick_displacementEnergy
        z htarget hn expansion x y q hscore
  have hinitial' : ∑ i, old i ^ 2 ≤ initialBound := by
    simpa only [old] using hinitial
  have hdisplacement_nonneg : 0 ≤ (r : ℝ) * expansion ^ 2 * q := by
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg r) (sq_nonneg expansion)) hq
  have hinitialBound_nonneg : 0 ≤ initialBound :=
    (Finset.sum_nonneg fun i _ ↦ sq_nonneg (old i)).trans hinitial'
  have hroot_displacement : Real.sqrt ((r : ℝ) * expansion ^ 2 * q) ≤
      Real.sqrt (∑ i, (post i - old i) ^ 2) :=
    Real.sqrt_le_sqrt hdisplacement
  have hroot_initial : Real.sqrt (∑ i, old i ^ 2) ≤ Real.sqrt initialBound :=
    Real.sqrt_le_sqrt hinitial'
  have htriangle := sqrt_sum_sq_sub_le_sqrt_sum_sq post old
  change Real.sqrt ((r : ℝ) * expansion ^ 2 * q) - Real.sqrt initialBound ≤
    Real.sqrt (∑ i, post i ^ 2)
  linarith

theorem initialHiddenKickChordScoreEnergyAtLeast_firstKick_hiddenChordEnergy_lower
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) {target : ℝ → ℝ}
    (htarget : Continuous target) (hn : n ≠ 0) (expansion x y q initialBound : ℝ)
    (hq : 0 ≤ q)
    (hinitial : ∑ i, (hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x -
      hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i y) ^ 2 ≤ initialBound)
    (hscore : initialHiddenKickChordScoreEnergyAtLeast
      (nonAmplitudeEnvironmentTuple n r z) target
      (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y q)
    (hmargin : 0 ≤ Real.sqrt ((r : ℝ) * expansion ^ 2 * q) - Real.sqrt initialBound) :
    (Real.sqrt ((r : ℝ) * expansion ^ 2 * q) - Real.sqrt initialBound) ^ 2 ≤
      ∑ i, (hiddenCoordinate (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target)
          (etaKick n r expansion)) i x -
        hiddenCoordinate (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target)
            (etaKick n r expansion)) i y) ^ 2 := by
  have hroot := initialHiddenKickChordScoreEnergyAtLeast_firstKick_hiddenChordEnergy_sqrt_lower
    z htarget hn expansion x y q initialBound hq hinitial hscore
  have hpost_nonneg : 0 ≤ ∑ i, (hiddenCoordinate (decodeInitialization z).1
      (simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target)
        (etaKick n r expansion)) i x -
      hiddenCoordinate (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target)
          (etaKick n r expansion)) i y) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  rw [← Real.sq_sqrt hpost_nonneg]
  exact (sq_le_sq₀ hmargin (Real.sqrt_nonneg _)).mpr hroot

end

end MMNNTrain
