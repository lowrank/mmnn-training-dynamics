import MMNNTrain.InitializationConstantModeDirectTail
import MMNNTrain.InitializationLogarithmicRankMeshCardinality

/-!
An explicit logarithmic-rank lower tail for the constant covariance mode.
This handles the zero centered-target-energy branch independently of the
remaining source-output and stopped-trajectory analytic estimates.
-/

namespace MMNNTrain

open Filter MeasureTheory Set Topology

noncomputable section

/-- The product in the direct Gaussian-chord lower tail grows at most like
`exp r`; its fixed factor is deliberately bounded coarsely. -/
theorem constantMode_lowTailProduct_le_exp_rank (r : ℕ) :
    (∏ _ : Fin r, (Real.sqrt (1 / 3 : ℝ))⁻¹) ≤ Real.exp (r : ℝ) := by
  have hsqrt : 0 < Real.sqrt (1 / 3 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hsquare : Real.sqrt (1 / 3 : ℝ) ^ 2 = 1 / 3 :=
    Real.sq_sqrt (by norm_num)
  have hfactorTwo : (Real.sqrt (1 / 3 : ℝ))⁻¹ ≤ 2 := by
    apply (inv_le_iff_one_le_mul₀ hsqrt).mpr
    have hnonneg : 0 ≤ Real.sqrt (1 / 3 : ℝ) := Real.sqrt_nonneg _
    nlinarith
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by
    nlinarith [add_one_le_exp (1 : ℝ)]
  calc
    (∏ _ : Fin r, (Real.sqrt (1 / 3 : ℝ))⁻¹) ≤ ∏ _ : Fin r, Real.exp 1 :=
      Finset.prod_le_prod fun _ _ ↦ hfactorTwo.trans htwo
    _ = (Real.exp 1) ^ r := by simp
    _ = Real.exp (r : ℝ) := by
      rw [← Real.exp_nat_mul]
      norm_num

/-- The threshold `16 r` leaves a rank-independent positive chord level. -/
theorem uniformFixedBlockGaussianChordHighTailLevel_sixteen_mul_rank
    {r : ℕ} (hr : 0 < r) :
    uniformFixedBlockGaussianChordHighTailLevel r (16 * (r : ℝ)) =
      Real.exp (-(8 / 3 : ℝ)) / 2 := by
  have hrReal : (r : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hr
  unfold uniformFixedBlockGaussianChordHighTailLevel
  rw [outerWeightVariance_coe]
  congr 2
  field_simp
  ring

/-- In the constant mode, an explicit width-cutoff mesh retains three quarters
of the fixed direct Gaussian-chord level eventually at logarithmic rank. -/
theorem eventually_constantMode_directMesh_lt_quarterLevel_logarithmicRank
    {R : ℝ} (hR : 0 < R) :
    ∀ᶠ n : ℕ in atTop,
      initializationOuterFeatureMatrixFiberGaussianChordMeshExcess
        n (logarithmicHiddenRank R n)
        (initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
          n (logarithmicHiddenRank R n) (n : ℝ) (Real.exp (-(8 / 3 : ℝ)) / 4))
        (n : ℝ) < Real.exp (-(8 / 3 : ℝ)) / 8 := by
  let level : ℝ := Real.exp (-(8 / 3 : ℝ)) / 2
  let a : ℝ := level / 2
  have ha : 0 < a := by
    dsimp only [a, level]
    positivity
  have hrank : ∀ᶠ n : ℕ in atTop, 1 ≤ logarithmicHiddenRank R n :=
    (tendsto_logarithmicHiddenRank_atTop hR).eventually (eventually_ge_atTop 1)
  have henergy : ∀ᶠ n : ℕ in atTop,
      2 * (logarithmicHiddenRank R n : ℝ) * (n : ℝ) *
        Real.exp (-(3 * (n : ℝ) / 2)) < a / 2 :=
    (tendsto_logarithmicHiddenRank_widthEnergyCharge_zero R).eventually
      (Iio_mem_nhds (half_pos ha))
  filter_upwards [eventually_gt_atTop 0, hrank, henergy] with n hn hrank henergy
  have hnPos : 0 < n := Nat.ne_of_gt hn
  have hrPos : 0 < logarithmicHiddenRank R n :=
    lt_of_lt_of_le Nat.zero_lt_one hrank
  let N := initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
    n (logarithmicHiddenRank R n) (n : ℝ) a
  let mesh := initializationOuterFeatureMatrixFiberGaussianChordMeshExcess
    n (logarithmicHiddenRank R n) N (n : ℝ)
  let referenceMesh := initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
    n (logarithmicHiddenRank R n) N (n : ℝ)
  have href : referenceMesh < a := by
    dsimp only [referenceMesh, N]
    exact initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess_lt_of_choice
      hnPos hrPos (Nat.cast_nonneg _) ha henergy
  have hhalf : 2 * mesh ≤ referenceMesh := by
    dsimp only [mesh, referenceMesh]
    unfold initializationOuterFeatureMatrixFiberGaussianChordMeshExcess
      initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
    linarith
  change mesh < Real.exp (-(8 / 3 : ℝ)) / 8
  dsimp only [a, level] at href ⊢
  nlinarith

/-- The literal constant covariance event has an inverse-logarithmic lower
tail at manuscript rank.  It supplies only the scalar covariance branch: the
source-output projection and stopped-trajectory tails remain separate. -/
theorem exists_pos_eventually_constantCovarianceLowerTail_logarithmicRank
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∃ lambda : ℝ, 0 < lambda ∧
      ∀ᶠ n : ℕ in atTop,
        (initializationProbabilitySpace n (logarithmicHiddenRank R n) :
          Measure (InitializationCoordinate n (logarithmicHiddenRank R n) → ℝ)).real
          {z | (n : ℝ) *
              inner ℝ (normalizedOutputFeatureCovariance (decodeInitialization z).1
                (decodeInitialization z).2 RealTrigPolynomial.oneL2)
                RealTrigPolynomial.oneL2 < (n : ℝ) * lambda} <
          logarithmicTailTolerance n D := by
  let level : ℝ := Real.exp (-(8 / 3 : ℝ)) / 2
  let a : ℝ := level / 2
  let lambda : ℝ := level / 2
  let centerRate : ℝ := level ^ 2 / 128
  have hlevel : 0 < level := by
    dsimp only [level]
    positivity
  have ha : 0 < a := by
    dsimp only [a]
    positivity
  have hlambda : 0 < lambda := by
    dsimp only [lambda]
    positivity
  have hcenterRate : 0 < centerRate := by
    dsimp only [centerRate]
    positivity
  refine ⟨lambda, hlambda, ?_⟩
  have hRpos : 0 < R := lt_of_lt_of_le (by norm_num) hR
  have hmesh := eventually_constantMode_directMesh_lt_quarterLevel_logarithmicRank hRpos
  have hgaussian := eventually_logarithmicRankMesh_gridSquared_mul_exp_neg_rank_lt
    hR ha (by norm_num : (0 : ℝ) < 3) (by linarith : 0 ≤ D + 1)
  have henergy := eventually_logarithmicRankMesh_gridSquared_mul_natCast_pow_mul_exp_neg_width_lt
    2 hRpos ha (by norm_num : (0 : ℝ) ≤ 4) (by norm_num : (0 : ℝ) < 3 / 2)
      (by linarith : 0 ≤ D + 1)
  have hcenter := eventually_natCast_pow_mul_exp_neg_mul_lt_logarithmicTailTolerance
    1 centerRate (D + 1) 0 (by norm_num) hcenterRate (by linarith)
  have hscale := eventually_const_mul_logarithmicTailTolerance_succ_lt 3 D (by norm_num)
  have hrank : ∀ᶠ n : ℕ in atTop, 1 ≤ logarithmicHiddenRank R n :=
    (tendsto_logarithmicHiddenRank_atTop hRpos).eventually (eventually_ge_atTop 1)
  have hrankBound := eventually_logarithmicHiddenRank_cast_le_two_mul (R := R)
  filter_upwards [eventually_gt_atTop 0, hrank, hrankBound, hmesh, hgaussian, henergy,
    hcenter, hscale] with n hn hrank hrankBound hmesh hgaussian henergy hcenter hscale
  let r := logarithmicHiddenRank R n
  let N := initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
    n r (n : ℝ) a
  let mesh := initializationOuterFeatureMatrixFiberGaussianChordMeshExcess n r N (n : ℝ)
  let epsilon : ℝ := (n : ℝ) * level / 4
  let gaussianCharge : ℝ := Real.exp (-(16 * (r : ℝ)) / 4) *
    ∏ _ : Fin r, (Real.sqrt (1 / 3 : ℝ))⁻¹
  let energyCharge : ℝ := 2 * (r : ℝ) * (n : ℝ) *
    Real.exp (-(3 * (n : ℝ) / 2))
  have hnNe : n ≠ 0 := Nat.ne_of_gt hn
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast hn
  have hrPos : 0 < r := lt_of_lt_of_le Nat.zero_lt_one hrank
  have hN : 0 < N := by
    dsimp only [N]
    exact initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice_pos
      n r (n : ℝ) a
  have hlevelEq : uniformFixedBlockGaussianChordHighTailLevel r (16 * (r : ℝ)) = level := by
    dsimp only [level]
    exact uniformFixedBlockGaussianChordHighTailLevel_sixteen_mul_rank hrPos
  have hmesh' : mesh < level / 4 := by
    change initializationOuterFeatureMatrixFiberGaussianChordMeshExcess n r N (n : ℝ) <
      Real.exp (-(8 / 3 : ℝ)) / 8 at hmesh
    calc
      mesh < Real.exp (-(8 / 3 : ℝ)) / 8 := hmesh
      _ = level / 4 := by
        dsimp only [level]
        ring
  have hepsilon : 0 < epsilon := by
    dsimp only [epsilon]
    positivity
  have hthreshold : (n : ℝ) * lambda ≤
      (n : ℝ) * (uniformFixedBlockGaussianChordHighTailLevel r (16 * (r : ℝ)) - mesh) -
        epsilon := by
    rw [hlevelEq]
    dsimp only [lambda, epsilon]
    nlinarith
  have hsubset :
      {z | (n : ℝ) *
          inner ℝ (normalizedOutputFeatureCovariance (decodeInitialization z).1
            (decodeInitialization z).2 RealTrigPolynomial.oneL2)
            RealTrigPolynomial.oneL2 < (n : ℝ) * lambda} ⊆
        {z | (n : ℝ) *
            inner ℝ (normalizedOutputFeatureCovariance (decodeInitialization z).1
              (decodeInitialization z).2 RealTrigPolynomial.oneL2)
              RealTrigPolynomial.oneL2 <
            (n : ℝ) * (uniformFixedBlockGaussianChordHighTailLevel r (16 * (r : ℝ)) - mesh) -
              epsilon} := by
    intro z hz
    exact lt_of_lt_of_le hz hthreshold
  have hproduct := constantMode_lowTailProduct_le_exp_rank r
  have hgaussianBound : gaussianCharge ≤ Real.exp (-(3 * (r : ℝ))) := by
    calc
      gaussianCharge = Real.exp (-(4 * (r : ℝ))) *
          ∏ _ : Fin r, (Real.sqrt (1 / 3 : ℝ))⁻¹ := by
        dsimp only [gaussianCharge]
        congr 2
        ring
      _ ≤ Real.exp (-(4 * (r : ℝ))) * Real.exp (r : ℝ) :=
        mul_le_mul_of_nonneg_left hproduct (Real.exp_pos _).le
      _ = Real.exp (-(3 * (r : ℝ))) := by
        rw [← Real.exp_add]
        congr 1
        ring
  have hgaussian' : ((N + 1 : ℕ) : ℝ) ^ 2 * gaussianCharge <
      logarithmicTailTolerance n (D + 1) := by
    change ((N + 1 : ℕ) : ℝ) ^ 2 * gaussianCharge < _
    calc
      ((N + 1 : ℕ) : ℝ) ^ 2 * gaussianCharge ≤
          ((N + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(3 * (r : ℝ))) :=
        mul_le_mul_of_nonneg_left hgaussianBound (sq_nonneg _)
      _ < logarithmicTailTolerance n (D + 1) := by
        simpa only [N, r] using hgaussian
  have henergyBound : energyCharge ≤ 4 * ((n : ℝ) ^ 2 *
      Real.exp (-(3 * (n : ℝ) / 2))) := by
    dsimp only [energyCharge]
    have hscale : 2 * (r : ℝ) * (n : ℝ) ≤ 4 * (n : ℝ) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right hrankBound hnReal.le
      nlinarith
    calc
      2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * (n : ℝ) / 2)) ≤
          (4 * (n : ℝ) ^ 2) * Real.exp (-(3 * (n : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_right hscale (Real.exp_pos _).le
      _ = 4 * ((n : ℝ) ^ 2 * Real.exp (-(3 * (n : ℝ) / 2))) := by ring
  have henergy' : ((N + 1 : ℕ) : ℝ) ^ 2 * energyCharge <
      logarithmicTailTolerance n (D + 1) := by
    calc
      ((N + 1 : ℕ) : ℝ) ^ 2 * energyCharge ≤
          ((N + 1 : ℕ) : ℝ) ^ 2 *
            (4 * ((n : ℝ) ^ 2 * Real.exp (-(3 * (n : ℝ) / 2)))) :=
        mul_le_mul_of_nonneg_left henergyBound (sq_nonneg _)
      _ < logarithmicTailTolerance n (D + 1) := by
        simpa only [N, r] using henergy
  have hvariance : (∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1) =
      (4 : NNReal) * (n : NNReal) := by
    norm_num [boundedIntervalSubgaussianVariance, Finset.sum_const, nsmul_eq_mul]
    ring
  have hcenterExponent : -epsilon ^ 2 /
      (2 * (↑(∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1) : ℝ)) =
        -(centerRate * (n : ℝ)) := by
    rw [hvariance]
    dsimp only [epsilon, centerRate]
    push_cast
    field_simp
    ring
  have hcenter' : Real.exp (-epsilon ^ 2 /
      (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1)) <
        logarithmicTailTolerance n (D + 1) := by
    rw [hcenterExponent]
    simpa only [pow_zero, one_mul] using hcenter
  have hsum :
      (∑ _x ∈ compactifiedChordSourceGrid N, ∑ _y ∈ compactifiedChordSourceGrid N,
          gaussianCharge + energyCharge) =
        ((N + 1 : ℕ) : ℝ) ^ 2 * (gaussianCharge + energyCharge) := by
    rw [Finset.sum_const, Finset.sum_const, card_compactifiedChordSourceGrid hN]
    push_cast
    ring
  have htotal :
      (∑ _x ∈ compactifiedChordSourceGrid N, ∑ _y ∈ compactifiedChordSourceGrid N,
          gaussianCharge + energyCharge) +
        Real.exp (-epsilon ^ 2 /
          (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1)) <
        logarithmicTailTolerance n D := by
    rw [hsum]
    have hthree : 3 * logarithmicTailTolerance n (D + 1) <
        logarithmicTailTolerance n D := hscale
    nlinarith
  have htail := measureReal_constantCovarianceLowerTail_le (n := n) (r := r) (N := N)
    hnNe hrPos hN (16 * (r : ℝ)) (n : ℝ) epsilon (Nat.cast_nonneg _) hepsilon.le
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        {z | (n : ℝ) *
            inner ℝ (normalizedOutputFeatureCovariance (decodeInitialization z).1
              (decodeInitialization z).2 RealTrigPolynomial.oneL2)
              RealTrigPolynomial.oneL2 < (n : ℝ) * lambda} ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          {z | (n : ℝ) *
              inner ℝ (normalizedOutputFeatureCovariance (decodeInitialization z).1
                (decodeInitialization z).2 RealTrigPolynomial.oneL2)
                RealTrigPolynomial.oneL2 <
              (n : ℝ) * (uniformFixedBlockGaussianChordHighTailLevel r (16 * (r : ℝ)) - mesh) -
                epsilon} := measureReal_mono hsubset (measure_ne_top _ _)
    _ ≤ (∑ _x ∈ compactifiedChordSourceGrid N, ∑ _y ∈ compactifiedChordSourceGrid N,
          gaussianCharge + energyCharge) +
        Real.exp (-epsilon ^ 2 /
          (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1)) := by
      simpa only [mesh, gaussianCharge, energyCharge] using htail
    _ < logarithmicTailTolerance n D := htotal

end

end MMNNTrain
