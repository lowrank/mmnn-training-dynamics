import
  MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberGaussianChordReferenceTailMeshExplicitResolution
import MMNNTrain.Initialization.Compression.Spectral.InitializationRelativeBandLogarithmicRankDecay
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandRadiusEnvelopeGrid

/-!
The explicit compactified mesh remains quadratic in the width when its
energy cutoff is the width, independently of the hidden rank.
-/

namespace MMNNTrain

open Filter

noncomputable section

/-- The width-only coefficient controlling the cardinality of the explicit
compactified Gaussian-chord mesh. -/
def initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshCardinalityCoefficient
    (a : ℝ) : ℝ :=
  2 * ((8 / 3 : ℝ) + 1) / a + 3

/-- At cutoff equal to width, the inverse-resolution coefficient is quadratic
in width and independent of the positive hidden rank. -/
theorem initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshCoefficient_widthCutoff
    {n r : ℕ} (hr : r ≠ 0) :
    initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshCoefficient n r (n : ℝ) =
      (8 / 3 : ℝ) * (n : ℝ) ^ 2 := by
  unfold initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshCoefficient
  rw [outerWeightVariance_coe]
  have hrReal : (r : ℝ) ≠ 0 := by exact_mod_cast hr
  field_simp
  ring

/-- The width-only mesh-cardinality coefficient is positive for every positive
mesh budget. -/
theorem initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshCardinalityCoefficient_pos
    {a : ℝ} (ha : 0 < a) :
    0 < initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshCardinalityCoefficient a :=
  by
  unfold initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshCardinalityCoefficient
  positivity

/-- The ceiling mesh choice at width cutoff has at most quadratic cardinality,
uniformly over nonzero hidden rank. -/
theorem
    initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice_succ_le_width_sq
    {n r : ℕ} {a : ℝ} (hn : 1 ≤ n) (hr : r ≠ 0) (ha : 0 < a) :
    ((initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
      n r (n : ℝ) a + 1 : ℕ) : ℝ) ≤
      initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshCardinalityCoefficient a *
        (n : ℝ) ^ 2 := by
  let N := initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
    n r (n : ℝ) a
  let C := initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshCardinalityCoefficient a
  have hnReal : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hnSq : 1 ≤ (n : ℝ) ^ 2 := by nlinarith [sq_nonneg ((n : ℝ) - 1)]
  have hchoice : (N : ℝ) < 2 * ((8 / 3 : ℝ) * (n : ℝ) ^ 2 + 1) / a + 2 := by
    dsimp only [N]
    have hraw := initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice_lt
      n r (tau := (n : ℝ)) (a := a) (Nat.cast_nonneg _) ha
    rw [initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshCoefficient_widthCutoff
      hr] at hraw
    exact hraw
  have hinside : (8 / 3 : ℝ) * (n : ℝ) ^ 2 + 1 ≤
      ((8 / 3 : ℝ) + 1) * (n : ℝ) ^ 2 := by
    nlinarith
  have hchoice' : ((N + 1 : ℕ) : ℝ) <
      2 * ((8 / 3 : ℝ) * (n : ℝ) ^ 2 + 1) / a + 3 := by
    rw [Nat.cast_add, Nat.cast_one]
    linarith
  calc
    ((N + 1 : ℕ) : ℝ) ≤ 2 * ((8 / 3 : ℝ) * (n : ℝ) ^ 2 + 1) / a + 3 := hchoice'.le
    _ ≤ 2 * (((8 / 3 : ℝ) + 1) * (n : ℝ) ^ 2) / a + 3 := by gcongr
    _ = (2 * ((8 / 3 : ℝ) + 1) / a) * (n : ℝ) ^ 2 + 3 := by ring
    _ ≤ (2 * ((8 / 3 : ℝ) + 1) / a) * (n : ℝ) ^ 2 + 3 * (n : ℝ) ^ 2 := by
      nlinarith
    _ = C * (n : ℝ) ^ 2 := by
      dsimp only [C,
        initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshCardinalityCoefficient]
      ring

/-- The polynomial cardinality of the explicit width-cutoff mesh is absorbed
by the relative-band Chernoff charge at the manuscript logarithmic rank. -/
theorem eventually_logarithmicRankMesh_gridSquared_mul_relativeBandUniversalCharge_lt
    {R a delta D : ℝ} (hR : 2 ≤ R) (ha : 0 < a)
    (hdelta : 0 < delta) (hdelta_lt_one : delta < 1) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      ((initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
        n (logarithmicHiddenRank R n) (n : ℝ) a + 1 : ℕ) : ℝ) ^ 2 *
          uniformFixedBlockGaussianChordRelativeBandUniversalCharge
            (logarithmicHiddenRank R n) delta < logarithmicTailTolerance n D := by
  let C := initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshCardinalityCoefficient a
  have hC : 0 < C := by
    dsimp only [C]
    exact
      initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshCardinalityCoefficient_pos ha
  have hRpos : 0 < R := lt_of_lt_of_le (by norm_num) hR
  have hrank : ∀ᶠ n : ℕ in atTop, 1 ≤ logarithmicHiddenRank R n :=
    (tendsto_logarithmicHiddenRank_atTop hRpos).eventually (eventually_ge_atTop 1)
  have hrate :=
    eventually_const_mul_natCast_pow_mul_relativeBandUniversalCharge_logarithmicRank_lt
      hR (C ^ 2) delta D 4 (sq_nonneg C) hdelta hdelta_lt_one hD
  filter_upwards [eventually_ge_atTop 1, hrank, hrate] with n hn hrank hrate
  let r := logarithmicHiddenRank R n
  let N := initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
    n r (n : ℝ) a
  have hr : r ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hrank)
  have hmeshBound :=
    initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice_succ_le_width_sq
      hn hr ha
  have hgrid : ((N + 1 : ℕ) : ℝ) ≤ C * (n : ℝ) ^ 2 := by
    dsimp only [N, r, C]
    exact hmeshBound
  have hgridSq : ((N + 1 : ℕ) : ℝ) ^ 2 ≤ C ^ 2 * (n : ℝ) ^ 4 := by
    calc
      ((N + 1 : ℕ) : ℝ) ^ 2 ≤ (C * (n : ℝ) ^ 2) ^ 2 :=
        (sq_le_sq₀ (by positivity) (mul_nonneg hC.le (sq_nonneg _))).mpr hgrid
      _ = C ^ 2 * (n : ℝ) ^ 4 := by ring
  change ((N + 1 : ℕ) : ℝ) ^ 2 *
      uniformFixedBlockGaussianChordRelativeBandUniversalCharge r delta <
    logarithmicTailTolerance n D
  calc
    ((N + 1 : ℕ) : ℝ) ^ 2 *
        uniformFixedBlockGaussianChordRelativeBandUniversalCharge r delta ≤
        (C ^ 2 * (n : ℝ) ^ 4) *
          uniformFixedBlockGaussianChordRelativeBandUniversalCharge r delta :=
      mul_le_mul_of_nonneg_right hgridSq
        (uniformFixedBlockGaussianChordRelativeBandUniversalCharge_nonneg r delta)
    _ = C ^ 2 * ((n : ℝ) ^ 4 *
        uniformFixedBlockGaussianChordRelativeBandUniversalCharge r delta) := by ring
    _ < logarithmicTailTolerance n D := hrate

/-- A fixed exponential charge in the manuscript hidden rank remains below
every inverse-logarithmic budget after multiplication by the squared explicit
width-cutoff mesh cardinality. -/
theorem eventually_logarithmicRankMesh_gridSquared_mul_exp_neg_rank_lt
    {R a c D : ℝ} (hR : 2 ≤ R) (ha : 0 < a) (hc : 0 < c) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      ((initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
        n (logarithmicHiddenRank R n) (n : ℝ) a + 1 : ℕ) : ℝ) ^ 2 *
          Real.exp (-(c * (logarithmicHiddenRank R n : ℝ))) <
        logarithmicTailTolerance n D := by
  let C := initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshCardinalityCoefficient a
  have hC : 0 < C := by
    dsimp only [C]
    exact
      initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshCardinalityCoefficient_pos ha
  have hRpos : 0 < R := lt_of_lt_of_le (by norm_num) hR
  have hrank : ∀ᶠ n : ℕ in atTop, 1 ≤ logarithmicHiddenRank R n :=
    (tendsto_logarithmicHiddenRank_atTop hRpos).eventually (eventually_ge_atTop 1)
  have hrate := eventually_natCast_pow_mul_exp_neg_logarithmicHiddenRank_lt_logarithmicTailTolerance
    hR (C ^ 2) c D 4 (sq_nonneg C) hc hD
  filter_upwards [eventually_ge_atTop 1, hrank, hrate] with n hn hrank hrate
  let r := logarithmicHiddenRank R n
  let N := initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
    n r (n : ℝ) a
  have hr : r ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hrank)
  have hmeshBound :=
    initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice_succ_le_width_sq
      hn hr ha
  have hgrid : ((N + 1 : ℕ) : ℝ) ≤ C * (n : ℝ) ^ 2 := by
    dsimp only [N, r, C]
    exact hmeshBound
  have hgridSq : ((N + 1 : ℕ) : ℝ) ^ 2 ≤ C ^ 2 * (n : ℝ) ^ 4 := by
    calc
      ((N + 1 : ℕ) : ℝ) ^ 2 ≤ (C * (n : ℝ) ^ 2) ^ 2 :=
        (sq_le_sq₀ (by positivity) (mul_nonneg hC.le (sq_nonneg _))).mpr hgrid
      _ = C ^ 2 * (n : ℝ) ^ 4 := by ring
  change ((N + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(c * (r : ℝ))) <
    logarithmicTailTolerance n D
  calc
    ((N + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(c * (r : ℝ))) ≤
        (C ^ 2 * (n : ℝ) ^ 4) * Real.exp (-(c * (r : ℝ))) :=
      mul_le_mul_of_nonneg_right hgridSq (Real.exp_pos _).le
    _ = C ^ 2 * ((n : ℝ) ^ 4 * Real.exp (-(c * (r : ℝ)))) := by ring
    _ < logarithmicTailTolerance n D := hrate

/-- The squared explicit mesh cardinality also preserves every polynomial
width times exponentially decaying width charge. -/
theorem eventually_logarithmicRankMesh_gridSquared_mul_natCast_pow_mul_exp_neg_width_lt
    {R a K c D : ℝ} (k : ℕ) (hR : 0 < R) (ha : 0 < a) (hK : 0 ≤ K)
    (hc : 0 < c) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      ((initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
        n (logarithmicHiddenRank R n) (n : ℝ) a + 1 : ℕ) : ℝ) ^ 2 *
          (K * ((n : ℝ) ^ k * Real.exp (-(c * (n : ℝ))))) <
        logarithmicTailTolerance n D := by
  let C := initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshCardinalityCoefficient a
  have hC : 0 < C := by
    dsimp only [C]
    exact
      initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshCardinalityCoefficient_pos ha
  have hrank : ∀ᶠ n : ℕ in atTop, 1 ≤ logarithmicHiddenRank R n :=
    (tendsto_logarithmicHiddenRank_atTop hR).eventually (eventually_ge_atTop 1)
  have hrate := eventually_natCast_pow_mul_exp_neg_mul_lt_logarithmicTailTolerance
    (C ^ 2 * K) c D (k + 4) (mul_nonneg (sq_nonneg C) hK) hc hD
  filter_upwards [eventually_ge_atTop 1, hrank, hrate] with n hn hrank hrate
  let r := logarithmicHiddenRank R n
  let N := initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
    n r (n : ℝ) a
  have hr : r ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hrank)
  have hmeshBound :=
    initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice_succ_le_width_sq
      hn hr ha
  have hgrid : ((N + 1 : ℕ) : ℝ) ≤ C * (n : ℝ) ^ 2 := by
    dsimp only [N, r, C]
    exact hmeshBound
  have hgridSq : ((N + 1 : ℕ) : ℝ) ^ 2 ≤ C ^ 2 * (n : ℝ) ^ 4 := by
    calc
      ((N + 1 : ℕ) : ℝ) ^ 2 ≤ (C * (n : ℝ) ^ 2) ^ 2 :=
        (sq_le_sq₀ (by positivity) (mul_nonneg hC.le (sq_nonneg _))).mpr hgrid
      _ = C ^ 2 * (n : ℝ) ^ 4 := by ring
  change ((N + 1 : ℕ) : ℝ) ^ 2 *
      (K * ((n : ℝ) ^ k * Real.exp (-(c * (n : ℝ))))) <
    logarithmicTailTolerance n D
  calc
    ((N + 1 : ℕ) : ℝ) ^ 2 *
        (K * ((n : ℝ) ^ k * Real.exp (-(c * (n : ℝ))))) ≤
        (C ^ 2 * (n : ℝ) ^ 4) *
          (K * ((n : ℝ) ^ k * Real.exp (-(c * (n : ℝ))))) :=
      mul_le_mul_of_nonneg_right hgridSq (by positivity)
    _ = (C ^ 2 * K) *
        ((n : ℝ) ^ (k + 4) * Real.exp (-(c * (n : ℝ)))) := by
      rw [pow_add]
      ring
    _ < logarithmicTailTolerance n D := by
      convert hrate using 1 <;> ring

/-- Any fixed width-exponential charge remains below an inverse-logarithmic
budget after multiplication by the squared explicit mesh cardinality. -/
theorem eventually_logarithmicRankMesh_gridSquared_mul_exp_neg_mul_lt
    {R a b c D : ℝ} (hR : 0 < R) (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c)
    (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      ((initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
        n (logarithmicHiddenRank R n) (n : ℝ) a + 1 : ℕ) : ℝ) ^ 2 *
          (b * Real.exp (-(c * (n : ℝ)))) < logarithmicTailTolerance n D := by
  let C := initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshCardinalityCoefficient a
  have hC : 0 < C := by
    dsimp only [C]
    exact
      initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshCardinalityCoefficient_pos ha
  have hrank : ∀ᶠ n : ℕ in atTop, 1 ≤ logarithmicHiddenRank R n :=
    (tendsto_logarithmicHiddenRank_atTop hR).eventually (eventually_ge_atTop 1)
  have hrate := eventually_natCast_pow_mul_exp_neg_mul_lt_logarithmicTailTolerance
    (C ^ 2 * b) c D 4 (mul_nonneg (sq_nonneg C) hb) hc hD
  filter_upwards [eventually_ge_atTop 1, hrank, hrate] with n hn hrank hrate
  let r := logarithmicHiddenRank R n
  let N := initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
    n r (n : ℝ) a
  have hr : r ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hrank)
  have hmeshBound :=
    initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice_succ_le_width_sq
      hn hr ha
  have hgrid : ((N + 1 : ℕ) : ℝ) ≤ C * (n : ℝ) ^ 2 := by
    dsimp only [N, r, C]
    exact hmeshBound
  have hgridSq : ((N + 1 : ℕ) : ℝ) ^ 2 ≤ C ^ 2 * (n : ℝ) ^ 4 := by
    calc
      ((N + 1 : ℕ) : ℝ) ^ 2 ≤ (C * (n : ℝ) ^ 2) ^ 2 :=
        (sq_le_sq₀ (by positivity) (mul_nonneg hC.le (sq_nonneg _))).mpr hgrid
      _ = C ^ 2 * (n : ℝ) ^ 4 := by ring
  change ((N + 1 : ℕ) : ℝ) ^ 2 * (b * Real.exp (-(c * (n : ℝ)))) <
    logarithmicTailTolerance n D
  calc
    ((N + 1 : ℕ) : ℝ) ^ 2 * (b * Real.exp (-(c * (n : ℝ)))) ≤
        (C ^ 2 * (n : ℝ) ^ 4) * (b * Real.exp (-(c * (n : ℝ)))) :=
      mul_le_mul_of_nonneg_right hgridSq (mul_nonneg hb (Real.exp_pos _).le)
    _ = (C ^ 2 * b) * ((n : ℝ) ^ 4 * Real.exp (-(c * (n : ℝ)))) := by ring
    _ < logarithmicTailTolerance n D := by
      convert hrate using 1 <;> ring

/-- With `eta = 9 rho n`, the global profile Hoeffding charge is controlled
at the squared explicit mesh cardinality for the manuscript rank schedule. -/
theorem eventually_logarithmicRankMesh_gridSquared_mul_profileHoeffdingCharge_lt
    {R a rho D : ℝ} (hR : 0 < R) (ha : 0 < a) (hrho : 0 < rho) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      ((initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
        n (logarithmicHiddenRank R n) (n : ℝ) a + 1 : ℕ) : ℝ) ^ 2 *
          (2 * Real.exp (-(9 * rho * (n : ℝ)) ^ 2 /
            (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
              boundedIntervalSubgaussianVariance 0 4))) <
        logarithmicTailTolerance n D := by
  let c : ℝ := 81 * rho ^ 2 / 8
  have hc : 0 < c := by
    dsimp only [c]
    positivity
  have hrate := eventually_logarithmicRankMesh_gridSquared_mul_exp_neg_mul_lt
    hR ha (by norm_num : (0 : ℝ) ≤ 2) hc hD
  filter_upwards [eventually_gt_atTop 0, hrate] with n hn hrate
  have hnReal : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hsum : (∑ _j ∈ (Finset.univ : Finset (Fin n)),
      boundedIntervalSubgaussianVariance 0 4) = (4 : NNReal) * (n : NNReal) := by
    norm_num [boundedIntervalSubgaussianVariance, Finset.sum_const, nsmul_eq_mul]
    ring
  have hquadratic : -(9 * rho * (n : ℝ)) ^ 2 /
      (2 * (↑(∑ _j ∈ (Finset.univ : Finset (Fin n)),
        boundedIntervalSubgaussianVariance 0 4) : ℝ)) = -(c * (n : ℝ)) := by
    rw [hsum]
    dsimp only [c]
    push_cast
    field_simp
    ring
  simpa only [hquadratic] using hrate

/-- Four times the complete relative-band reference charge, including the
profile Hoeffding term, fits every inverse-logarithmic budget at the explicit
manuscript mesh. -/
theorem eventually_four_mul_logarithmicRankMesh_gridSquared_mul_relativeBandReferenceCharge_lt
    {R a delta rho D : ℝ} (hR : 2 ≤ R) (ha : 0 < a)
    (hdelta : 0 < delta) (hdelta_lt_one : delta < 1) (hrho : 0 < rho)
    (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      4 *
          (((initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
            n (logarithmicHiddenRank R n) (n : ℝ) a + 1 : ℕ) : ℝ) ^ 2 *
            initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
              n (logarithmicHiddenRank R n) delta (9 * rho * (n : ℝ))) <
        logarithmicTailTolerance n D := by
  have hRpos : 0 < R := lt_of_lt_of_le (by norm_num) hR
  have hDsucc : 0 ≤ D + 1 := by linarith
  have huniversal :=
    eventually_logarithmicRankMesh_gridSquared_mul_relativeBandUniversalCharge_lt
      hR ha hdelta hdelta_lt_one hDsucc
  have hprofile :=
    eventually_logarithmicRankMesh_gridSquared_mul_profileHoeffdingCharge_lt
      hRpos ha hrho hDsucc
  have hscale := eventually_const_mul_logarithmicTailTolerance_succ_lt 8 D (by norm_num)
  filter_upwards [huniversal, hprofile, hscale] with n huniversal hprofile hscale
  unfold initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
  nlinarith

end

end MMNNTrain
