import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberGaussianChordDiagonalMesh
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandPolynomialDecay
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryTailRate

/-!
The diagonal compactified grid multiplicity is absorbed by rank Chernoff decay.
-/

namespace MMNNTrain

open Filter Topology

noncomputable section

/-- A nonnegative charge whose fourth-power diagonal weighting vanishes also
absorbs the squared cardinality of the explicitly chosen diagonal mesh. -/
theorem tendsto_diagonalMesh_gridSquared_mul_zero
    {a : ℝ} (ha : 0 < a) (f : ℕ → ℝ) (hf : ∀ t, 0 ≤ f t)
    (hdecay : Tendsto (fun t : ℕ ↦ (t : ℝ) ^ 4 * f t) atTop (𝓝 0)) :
    Tendsto (fun t : ℕ ↦
      ((initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
        t t (t : ℝ) a + 1 : ℕ) : ℝ) ^ 2 * f t) atTop (𝓝 0) := by
  let C : ℝ := 2 * ((8 / 3 : ℝ) + 1) / a + 3
  have hC : 0 < C := by
    dsimp only [C]
    positivity
  have hupperT : Tendsto (fun t : ℕ ↦ C ^ 2 * ((t : ℝ) ^ 4 * f t))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds.mul hdecay : Tendsto (fun t : ℕ ↦ C ^ 2 *
        ((t : ℝ) ^ 4 * f t)) atTop (𝓝 (C ^ 2 * 0)))
  apply squeeze_zero'
  · filter_upwards with t
    exact mul_nonneg (sq_nonneg _) (hf t)
  · filter_upwards [eventually_ge_atTop 1] with t ht
    let N := initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
      t t (t : ℝ) a
    have htpos : 0 < t := lt_of_lt_of_le Nat.zero_lt_one ht
    have htReal : 1 ≤ (t : ℝ) := by exact_mod_cast ht
    have htSq : 1 ≤ (t : ℝ) ^ 2 := by nlinarith [sq_nonneg ((t : ℝ) - 1)]
    have hchoice : (N : ℝ) <
        2 * ((8 / 3 : ℝ) * (t : ℝ) ^ 2 + 1) / a + 2 := by
      dsimp only [N]
      have hraw :=
        initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice_lt
        t t (tau := (t : ℝ)) (a := a) (Nat.cast_nonneg _) ha
      rw [initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshCoefficient_diagonal
        htpos.ne'] at hraw
      exact hraw
    have hgridLinear : ((N + 1 : ℕ) : ℝ) ≤ C * (t : ℝ) ^ 2 := by
      have hinside : (8 / 3 : ℝ) * (t : ℝ) ^ 2 + 1 ≤
          ((8 / 3 : ℝ) + 1) * (t : ℝ) ^ 2 := by
        nlinarith
      have hchoice' : ((N + 1 : ℕ) : ℝ) <
          2 * ((8 / 3 : ℝ) * (t : ℝ) ^ 2 + 1) / a + 3 := by
        rw [Nat.cast_add, Nat.cast_one]
        linarith
      calc
        ((N + 1 : ℕ) : ℝ) ≤ 2 * ((8 / 3 : ℝ) * (t : ℝ) ^ 2 + 1) / a + 3 := hchoice'.le
        _ ≤ 2 * (((8 / 3 : ℝ) + 1) * (t : ℝ) ^ 2) / a + 3 := by gcongr
        _ = (2 * ((8 / 3 : ℝ) + 1) / a) * (t : ℝ) ^ 2 + 3 := by ring
        _ ≤ (2 * ((8 / 3 : ℝ) + 1) / a) * (t : ℝ) ^ 2 + 3 * (t : ℝ) ^ 2 := by
          nlinarith
        _ = C * (t : ℝ) ^ 2 := by
          dsimp only [C]
          ring
    have hgridSq : ((N + 1 : ℕ) : ℝ) ^ 2 ≤ C ^ 2 * (t : ℝ) ^ 4 := by
      calc
        ((N + 1 : ℕ) : ℝ) ^ 2 ≤ (C * (t : ℝ) ^ 2) ^ 2 :=
          (sq_le_sq₀ (by positivity) (by positivity)).mpr hgridLinear
        _ = C ^ 2 * (t : ℝ) ^ 4 := by ring
    change ((N + 1 : ℕ) : ℝ) ^ 2 * f t ≤ C ^ 2 * ((t : ℝ) ^ 4 * f t)
    calc
      ((N + 1 : ℕ) : ℝ) ^ 2 * f t ≤ (C ^ 2 * (t : ℝ) ^ 4) * f t :=
        mul_le_mul_of_nonneg_right hgridSq (hf t)
      _ = C ^ 2 * ((t : ℝ) ^ 4 * f t) := by ring
  · exact hupperT

/-- The previous transfer specializes to every nonnegative exponentially
decaying diagonal charge. -/
theorem tendsto_diagonalMesh_gridSquared_mul_exp_neg_mul_zero
    {a b c : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c) :
    Tendsto (fun t : ℕ ↦
      ((initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
        t t (t : ℝ) a + 1 : ℕ) : ℝ) ^ 2 *
        (b * Real.exp (-(c * (t : ℝ))))) atTop (𝓝 0) := by
  apply tendsto_diagonalMesh_gridSquared_mul_zero ha _
    (fun t ↦ mul_nonneg hb (Real.exp_pos _).le)
  have hbase := tendsto_natCast_pow_mul_exp_neg_mul_atTop_nhds_zero 4 hc
  have hscaled : Tendsto (fun t : ℕ ↦ b *
      ((t : ℝ) ^ 4 * Real.exp (-(c * (t : ℝ))))) atTop (𝓝 (b * 0)) :=
    tendsto_const_nhds.mul hbase
  simpa only [mul_zero] using hscaled.congr'
    (Filter.Eventually.of_forall fun t ↦ by ring)

/-- The quadratically growing diagonal mesh preserves every inverse-logarithmic
rate for a fixed exponentially decaying charge. -/
theorem eventually_diagonalMesh_gridSquared_mul_exp_neg_mul_lt_logarithmicTailTolerance
    {a b c D : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c) (hD : 0 ≤ D) :
    ∀ᶠ t : ℕ in atTop,
      ((initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
        t t (t : ℝ) a + 1 : ℕ) : ℝ) ^ 2 *
        (b * Real.exp (-(c * (t : ℝ)))) < logarithmicTailTolerance t D := by
  let C : ℝ := 2 * ((8 / 3 : ℝ) + 1) / a + 3
  have hC : 0 < C := by
    dsimp only [C]
    positivity
  have hrate := eventually_natCast_pow_mul_exp_neg_mul_lt_logarithmicTailTolerance
    (C ^ 2 * b) c D 4 (mul_nonneg (sq_nonneg _) hb) hc hD
  filter_upwards [eventually_ge_atTop 1, hrate] with t ht hrate
  let N := initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
    t t (t : ℝ) a
  have htpos : 0 < t := lt_of_lt_of_le Nat.zero_lt_one ht
  have htReal : 1 ≤ (t : ℝ) := by exact_mod_cast ht
  have hchoice : (N : ℝ) <
      2 * ((8 / 3 : ℝ) * (t : ℝ) ^ 2 + 1) / a + 2 := by
    dsimp only [N]
    have hraw := initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice_lt
      t t (tau := (t : ℝ)) (a := a) (Nat.cast_nonneg _) ha
    rw [initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshCoefficient_diagonal
      htpos.ne'] at hraw
    exact hraw
  have hgridLinear : ((N + 1 : ℕ) : ℝ) ≤ C * (t : ℝ) ^ 2 := by
    have hinside : (8 / 3 : ℝ) * (t : ℝ) ^ 2 + 1 ≤
        ((8 / 3 : ℝ) + 1) * (t : ℝ) ^ 2 := by
      nlinarith [sq_nonneg ((t : ℝ) - 1)]
    have hchoice' : ((N + 1 : ℕ) : ℝ) <
        2 * ((8 / 3 : ℝ) * (t : ℝ) ^ 2 + 1) / a + 3 := by
      rw [Nat.cast_add, Nat.cast_one]
      linarith
    calc
      ((N + 1 : ℕ) : ℝ) ≤ 2 * ((8 / 3 : ℝ) * (t : ℝ) ^ 2 + 1) / a + 3 := hchoice'.le
      _ ≤ 2 * (((8 / 3 : ℝ) + 1) * (t : ℝ) ^ 2) / a + 3 := by gcongr
      _ = (2 * ((8 / 3 : ℝ) + 1) / a) * (t : ℝ) ^ 2 + 3 := by ring
      _ ≤ (2 * ((8 / 3 : ℝ) + 1) / a) * (t : ℝ) ^ 2 + 3 * (t : ℝ) ^ 2 := by
        nlinarith [sq_nonneg ((t : ℝ) - 1)]
      _ = C * (t : ℝ) ^ 2 := by
        dsimp only [C]
        ring
  have hgridSq : ((N + 1 : ℕ) : ℝ) ^ 2 ≤ C ^ 2 * (t : ℝ) ^ 4 := by
    calc
      ((N + 1 : ℕ) : ℝ) ^ 2 ≤ (C * (t : ℝ) ^ 2) ^ 2 :=
        (sq_le_sq₀ (by positivity) (by positivity)).mpr hgridLinear
      _ = C ^ 2 * (t : ℝ) ^ 4 := by ring
  change ((N + 1 : ℕ) : ℝ) ^ 2 * (b * Real.exp (-(c * (t : ℝ)))) <
    logarithmicTailTolerance t D
  calc
    ((N + 1 : ℕ) : ℝ) ^ 2 * (b * Real.exp (-(c * (t : ℝ)))) ≤
        (C ^ 2 * (t : ℝ) ^ 4) * (b * Real.exp (-(c * (t : ℝ)))) :=
      mul_le_mul_of_nonneg_right hgridSq (mul_nonneg hb (Real.exp_pos _).le)
    _ = (C ^ 2 * b) * ((t : ℝ) ^ 4 * Real.exp (-(c * (t : ℝ)))) := by ring
    _ < logarithmicTailTolerance t D := by
      convert hrate using 1 <;> ring

/-- Along the diagonal width-rank-cutoff choice, the squared explicit mesh
cardinality times the relative-band universal rank charge tends to zero. -/
theorem tendsto_diagonalMesh_gridSquared_mul_relativeBandRankCharge_zero
    {a delta : ℝ} (ha : 0 < a) (hdelta : 0 < delta) (hdelta_lt_one : delta < 1) :
    Tendsto (fun t : ℕ ↦
      ((initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
        t t (t : ℝ) a + 1 : ℕ) : ℝ) ^ 2 *
        uniformFixedBlockGaussianChordRelativeBandUniversalCharge t delta) atTop (𝓝 0) := by
  let C : ℝ := 2 * ((8 / 3 : ℝ) + 1) / a + 3
  have hC : 0 < C := by
    dsimp only [C]
    positivity
  have hrank :=
    tendsto_rankPower_mul_uniformFixedBlockGaussianChordRelativeBandUniversalCharge_zero 4
      hdelta hdelta_lt_one
  have hupperT : Tendsto (fun t : ℕ ↦ C ^ 2 *
      ((t : ℝ) ^ 4 * uniformFixedBlockGaussianChordRelativeBandUniversalCharge t delta))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds.mul hrank : Tendsto (fun t : ℕ ↦ C ^ 2 *
        ((t : ℝ) ^ 4 * uniformFixedBlockGaussianChordRelativeBandUniversalCharge t delta))
        atTop (𝓝 (C ^ 2 * 0)))
  apply squeeze_zero'
  · filter_upwards with t
    exact mul_nonneg (sq_nonneg _)
      (uniformFixedBlockGaussianChordRelativeBandUniversalCharge_nonneg t delta)
  · filter_upwards [eventually_ge_atTop 1] with t ht
    let N := initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
      t t (t : ℝ) a
    have htpos : 0 < t := lt_of_lt_of_le Nat.zero_lt_one ht
    have htReal : 1 ≤ (t : ℝ) := by exact_mod_cast ht
    have htSq : 1 ≤ (t : ℝ) ^ 2 := by nlinarith [sq_nonneg ((t : ℝ) - 1)]
    have hchoice : (N : ℝ) <
        2 * ((8 / 3 : ℝ) * (t : ℝ) ^ 2 + 1) / a + 2 := by
      dsimp only [N]
      have hraw :=
        initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice_lt
        t t (tau := (t : ℝ)) (a := a) (Nat.cast_nonneg _) ha
      rw [initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshCoefficient_diagonal
        htpos.ne'] at hraw
      exact hraw
    have hgridLinear : ((N + 1 : ℕ) : ℝ) ≤ C * (t : ℝ) ^ 2 := by
      have hinside : (8 / 3 : ℝ) * (t : ℝ) ^ 2 + 1 ≤
          ((8 / 3 : ℝ) + 1) * (t : ℝ) ^ 2 := by
        nlinarith
      have hchoice' : ((N + 1 : ℕ) : ℝ) <
          2 * ((8 / 3 : ℝ) * (t : ℝ) ^ 2 + 1) / a + 3 := by
        rw [Nat.cast_add, Nat.cast_one]
        linarith
      calc
        (N + 1 : ℕ) ≤ 2 * ((8 / 3 : ℝ) * (t : ℝ) ^ 2 + 1) / a + 3 := hchoice'.le
        _ ≤ 2 * (((8 / 3 : ℝ) + 1) * (t : ℝ) ^ 2) / a + 3 := by gcongr
        _ = (2 * ((8 / 3 : ℝ) + 1) / a) * (t : ℝ) ^ 2 + 3 := by ring
        _ ≤ (2 * ((8 / 3 : ℝ) + 1) / a) * (t : ℝ) ^ 2 + 3 * (t : ℝ) ^ 2 := by
          nlinarith
        _ = C * (t : ℝ) ^ 2 := by
          dsimp only [C]
          ring
    have hgridSq : ((N + 1 : ℕ) : ℝ) ^ 2 ≤ C ^ 2 * (t : ℝ) ^ 4 := by
      calc
        ((N + 1 : ℕ) : ℝ) ^ 2 ≤ (C * (t : ℝ) ^ 2) ^ 2 :=
          (sq_le_sq₀ (by positivity) (by positivity)).mpr hgridLinear
        _ = C ^ 2 * (t : ℝ) ^ 4 := by ring
    change ((N + 1 : ℕ) : ℝ) ^ 2 *
        uniformFixedBlockGaussianChordRelativeBandUniversalCharge t delta ≤
      C ^ 2 * ((t : ℝ) ^ 4 *
        uniformFixedBlockGaussianChordRelativeBandUniversalCharge t delta)
    calc
      ((N + 1 : ℕ) : ℝ) ^ 2 *
          uniformFixedBlockGaussianChordRelativeBandUniversalCharge t delta ≤
          (C ^ 2 * (t : ℝ) ^ 4) *
            uniformFixedBlockGaussianChordRelativeBandUniversalCharge t delta :=
        mul_le_mul_of_nonneg_right hgridSq
          (uniformFixedBlockGaussianChordRelativeBandUniversalCharge_nonneg t delta)
      _ = C ^ 2 * ((t : ℝ) ^ 4 *
          uniformFixedBlockGaussianChordRelativeBandUniversalCharge t delta) := by ring
  · exact hupperT

/-- The grid-weighted universal relative-band rank charge obeys every fixed
inverse-logarithmic width budget. -/
theorem eventually_diagonalMesh_gridSquared_mul_relativeBandRankCharge_lt_logarithmicTailTolerance
    {a delta D : ℝ} (ha : 0 < a) (hdelta : 0 < delta) (hdelta_lt_one : delta < 1)
    (hD : 0 ≤ D) :
    ∀ᶠ t : ℕ in atTop,
      ((initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
        t t (t : ℝ) a + 1 : ℕ) : ℝ) ^ 2 *
        uniformFixedBlockGaussianChordRelativeBandUniversalCharge t delta <
          logarithmicTailTolerance t D := by
  obtain ⟨c, hc, hcharge⟩ :=
    exists_pos_uniformFixedBlockGaussianChordRelativeBandUniversalCharge_exp_bound
      delta hdelta hdelta_lt_one
  filter_upwards [
    eventually_diagonalMesh_gridSquared_mul_exp_neg_mul_lt_logarithmicTailTolerance
      ha (by norm_num : (0 : ℝ) ≤ 2) hc hD] with t hrate
  calc
    ((initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
      t t (t : ℝ) a + 1 : ℕ) : ℝ) ^ 2 *
        uniformFixedBlockGaussianChordRelativeBandUniversalCharge t delta ≤
        ((initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
          t t (t : ℝ) a + 1 : ℕ) : ℝ) ^ 2 * (2 * Real.exp (-(c * (t : ℝ)))) :=
      mul_le_mul_of_nonneg_left (hcharge t) (sq_nonneg _)
    _ < logarithmicTailTolerance t D := hrate

end

end MMNNTrain
