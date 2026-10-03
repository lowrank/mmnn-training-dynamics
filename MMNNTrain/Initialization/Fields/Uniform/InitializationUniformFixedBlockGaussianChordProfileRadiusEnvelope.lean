import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedBlockGaussianChordProfile
import Mathlib.Analysis.Calculus.MeanValue

/-!
A uniform deterministic envelope for the profile-centering radius.  The
Gaussian product factor is Lipschitz in its nonnegative variance input; the
existing `toNNReal` extension does not lose that scale.
-/

namespace MMNNTrain

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped NNReal

noncomputable section

private def gaussianChordVarianceFactor (r : ℕ) (c v : ℝ) : ℝ :=
  (Real.sqrt (1 + c * v))⁻¹ ^ r / 2

private def invSqrtAffine (c : ℝ) (v : ℝ) : ℝ :=
  (Real.sqrt (1 + c * v))⁻¹

private theorem hasDerivAt_invSqrtAffine
    {c v : ℝ} (hc : 0 ≤ c) (hv : 0 ≤ v) :
    HasDerivAt (invSqrtAffine c)
      (-(c / (2 * Real.sqrt (1 + c * v))) / Real.sqrt (1 + c * v) ^ 2) v := by
  have hq : 0 < 1 + c * v := by positivity
  have hlinear : HasDerivAt (fun w : ℝ ↦ 1 + c * w) c v := by
    change HasDerivAt ((fun _ : ℝ ↦ 1) + fun w ↦ c * w) c v
    simpa only [zero_add] using
      (hasDerivAt_const v (1 : ℝ)).add (hasDerivAt_const_mul c)
  have hsqrt : HasDerivAt (fun w : ℝ ↦ Real.sqrt (1 + c * w))
      (c / (2 * Real.sqrt (1 + c * v))) v :=
    hlinear.sqrt hq.ne'
  change HasDerivAt (fun w : ℝ ↦ (Real.sqrt (1 + c * w))⁻¹) _ v
  exact hsqrt.inv (Real.sqrt_pos.2 hq).ne'

private theorem norm_deriv_invSqrtAffine_le
    {c v : ℝ} (hc : 0 ≤ c) (hv : 0 ≤ v) :
    ‖deriv (invSqrtAffine c) v‖ ≤ c / 2 := by
  let q := Real.sqrt (1 + c * v)
  have hq_sq : 0 < 1 + c * v := by positivity
  have hq : 0 < q := by
    dsimp only [q]
    exact Real.sqrt_pos.2 hq_sq
  have hq_one : 1 ≤ q := by
    dsimp only [q]
    exact Real.one_le_sqrt.mpr (by linarith [mul_nonneg hc hv])
  have hderiv := hasDerivAt_invSqrtAffine hc hv
  change ‖deriv (invSqrtAffine c) v‖ ≤ c / 2
  rw [hderiv.deriv, Real.norm_eq_abs, abs_div, abs_neg, abs_div,
    abs_of_nonneg hc, abs_of_nonneg (by positivity), abs_of_nonneg (sq_nonneg _)]
  apply (div_le_iff₀ (sq_pos_of_pos hq)).mpr
  apply (div_le_iff₀ (by positivity : 0 < 2 * q)).mpr
  have hcube : 1 ≤ q ^ 3 := one_le_pow₀ hq_one
  calc
    c = c * 1 := by ring
    _ ≤ c * q ^ 3 := mul_le_mul_of_nonneg_left hcube hc
    _ = (c / 2 * q ^ 2) * (2 * q) := by ring

private theorem abs_sub_invSqrtAffine_le
    {c u v : ℝ} (hc : 0 ≤ c) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |invSqrtAffine c u - invSqrtAffine c v| ≤ c / 2 * |u - v| := by
  have hmean := Convex.norm_image_sub_le_of_norm_deriv_le
    (𝕜 := ℝ) (s := Set.Ici (0 : ℝ)) (f := invSqrtAffine c)
    (fun w hw ↦ (hasDerivAt_invSqrtAffine hc hw).differentiableAt)
    (fun w hw ↦ norm_deriv_invSqrtAffine_le hc hw)
    (convex_Ici (0 : ℝ)) hu hv
  simpa only [Real.norm_eq_abs, abs_sub_comm] using hmean

private theorem gaussianChordVarianceFactor_lipschitz
    {c u v : ℝ} (r : ℕ) (hc : 0 ≤ c) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |gaussianChordVarianceFactor r c u - gaussianChordVarianceFactor r c v| ≤
      (r : ℝ) * c / 4 * |u - v| := by
  let g := invSqrtAffine c
  have hgu_nonneg : 0 ≤ g u := by
    dsimp only [g, invSqrtAffine]
    exact inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hgv_nonneg : 0 ≤ g v := by
    dsimp only [g, invSqrtAffine]
    exact inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hgu_le_one : g u ≤ 1 := by
    dsimp only [g, invSqrtAffine]
    apply (inv_le_one₀ (Real.sqrt_pos.2 (by linarith [mul_nonneg hc hu]))).mpr
    rw [Real.one_le_sqrt]
    linarith [mul_nonneg hc hu]
  have hgv_le_one : g v ≤ 1 := by
    dsimp only [g, invSqrtAffine]
    apply (inv_le_one₀ (Real.sqrt_pos.2 (by linarith [mul_nonneg hc hv]))).mpr
    rw [Real.one_le_sqrt]
    linarith [mul_nonneg hc hv]
  have hpow : max |g u| |g v| ^ (r - 1) ≤ 1 := by
    apply pow_le_one₀
    · exact (abs_nonneg _).trans (le_max_left _ _)
    · rw [max_le_iff]
      constructor
      · simpa only [abs_of_nonneg hgu_nonneg] using hgu_le_one
      · simpa only [abs_of_nonneg hgv_nonneg] using hgv_le_one
  have hbase := abs_sub_invSqrtAffine_le hc hu hv
  unfold gaussianChordVarianceFactor
  change |g u ^ r / 2 - g v ^ r / 2| ≤ _
  rw [← sub_div, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    |g u ^ r - g v ^ r| / 2 ≤
        (|g u - g v| * (r : ℝ) * max |g u| |g v| ^ (r - 1)) / 2 := by
      gcongr
      exact abs_pow_sub_pow_le (g u) (g v) r
    _ ≤ ((c / 2 * |u - v|) * (r : ℝ) * 1) / 2 := by
      gcongr
    _ = (r : ℝ) * c / 4 * |u - v| := by ring

/-- The profile factor is the smooth variance factor evaluated at the total
nonnegative variance proxy. -/
theorem initializationUniformFixedBlockGaussianChordProfileFactor_eq_varianceFactor
    (n r : ℕ) (s : ℝ) :
    initializationUniformFixedBlockGaussianChordProfileFactor n r s =
      gaussianChordVarianceFactor r (outerWeightVariance r : ℝ)
        (Real.toNNReal ((trainableVariance n : ℝ) * s) : ℝ) := by
  unfold initializationUniformFixedBlockGaussianChordProfileFactor gaussianChordVarianceFactor
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The scalar Gaussian-chord profile factor is Lipschitz in its total
nonnegative variance proxy. -/
theorem abs_initializationUniformFixedBlockGaussianChordProfileFactor_sub_le
    (n r : ℕ) (s t : ℝ) :
    |initializationUniformFixedBlockGaussianChordProfileFactor n r s -
      initializationUniformFixedBlockGaussianChordProfileFactor n r t| ≤
      (r : ℝ) * (outerWeightVariance r : ℝ) / 4 *
        |(Real.toNNReal ((trainableVariance n : ℝ) * s) : ℝ) -
          (Real.toNNReal ((trainableVariance n : ℝ) * t) : ℝ)| := by
  rw [initializationUniformFixedBlockGaussianChordProfileFactor_eq_varianceFactor,
    initializationUniformFixedBlockGaussianChordProfileFactor_eq_varianceFactor]
  exact gaussianChordVarianceFactor_lipschitz r NNReal.zero_le_coe NNReal.zero_le_coe
    NNReal.zero_le_coe

/-- The deterministic profile-centering radius has a source-uniform envelope.
The first term is the global Gaussian-product Lipschitz loss and the second
is the already proved fixed-block Hoeffding charge. -/
theorem initializationUniformFixedBlockGaussianChordProfileReferenceTailRadius_le
    {n r : ℕ} (x y eta : ℝ) (heta : 0 ≤ eta) :
    initializationUniformFixedBlockGaussianChordProfileReferenceTailRadius n r x y eta ≤
      (r : ℝ) * (outerWeightVariance r : ℝ) / 2 * (trainableVariance n : ℝ) * eta +
        Real.exp (-eta ^ 2 / (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
          boundedIntervalSubgaussianVariance 0 4)) := by
  let m := initializationUniformFixedBlockHiddenChordProfileMean n r x y
  let vminus : ℝ := Real.toNNReal ((trainableVariance n : ℝ) * (m - eta))
  let vplus : ℝ := Real.toNNReal ((trainableVariance n : ℝ) * (m + eta))
  have hvariance : 0 ≤ (trainableVariance n : ℝ) := NNReal.zero_le_coe
  have hvarianceGap : |vminus - vplus| ≤
      (trainableVariance n : ℝ) * (2 * eta) := by
    dsimp only [vminus, vplus]
    rw [Real.coe_toNNReal', Real.coe_toNNReal']
    calc
      |max ((trainableVariance n : ℝ) * (m - eta)) 0 -
          max ((trainableVariance n : ℝ) * (m + eta)) 0| ≤
          |(trainableVariance n : ℝ) * (m - eta) -
            (trainableVariance n : ℝ) * (m + eta)| :=
        abs_max_sub_max_le_abs _ _ _
      _ = |-((trainableVariance n : ℝ) * (2 * eta))| := by
        congr 1
        ring
      _ = (trainableVariance n : ℝ) * (2 * eta) := by
        rw [abs_neg, abs_of_nonneg (mul_nonneg hvariance (by positivity))]
  have hfactor := abs_initializationUniformFixedBlockGaussianChordProfileFactor_sub_le
    n r (m - eta) (m + eta)
  change |initializationUniformFixedBlockGaussianChordProfileFactor n r (m - eta) -
      initializationUniformFixedBlockGaussianChordProfileFactor n r (m + eta)| ≤
      (r : ℝ) * (outerWeightVariance r : ℝ) / 4 * |vminus - vplus| at hfactor
  change initializationUniformFixedBlockGaussianChordProfileFactor n r (m - eta) -
      initializationUniformFixedBlockGaussianChordProfileFactor n r (m + eta) +
      (1 / 2) *
        (2 * Real.exp (-eta ^ 2 / (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
          boundedIntervalSubgaussianVariance 0 4))) ≤ _
  calc
    initializationUniformFixedBlockGaussianChordProfileFactor n r (m - eta) -
        initializationUniformFixedBlockGaussianChordProfileFactor n r (m + eta) +
        (1 / 2) *
          (2 * Real.exp (-eta ^ 2 / (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
            boundedIntervalSubgaussianVariance 0 4))) ≤
        |initializationUniformFixedBlockGaussianChordProfileFactor n r (m - eta) -
          initializationUniformFixedBlockGaussianChordProfileFactor n r (m + eta)| +
          Real.exp (-eta ^ 2 / (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
            boundedIntervalSubgaussianVariance 0 4)) := by
          apply add_le_add
          · exact le_abs_self _
          · ring_nf
            exact le_refl _
    _ ≤ (r : ℝ) * (outerWeightVariance r : ℝ) / 4 * |vminus - vplus| +
        Real.exp (-eta ^ 2 / (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
          boundedIntervalSubgaussianVariance 0 4)) := by
        exact add_le_add hfactor (le_refl _)
    _ ≤ (r : ℝ) * (outerWeightVariance r : ℝ) / 4 *
          ((trainableVariance n : ℝ) * (2 * eta)) +
        Real.exp (-eta ^ 2 / (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
          boundedIntervalSubgaussianVariance 0 4)) := by
        apply add_le_add
        · apply mul_le_mul_of_nonneg_left hvarianceGap
          positivity
        · exact le_refl _
    _ = _ := by ring

/-- At positive width and rank, the smooth profile radius has the explicit
`eta / (18 n)` scale. -/
theorem initializationUniformFixedBlockGaussianChordProfileReferenceTailRadius_le_eta_div
    {n r : ℕ} (hn : n ≠ 0) (hr : 0 < r) (x y eta : ℝ) (heta : 0 ≤ eta) :
    initializationUniformFixedBlockGaussianChordProfileReferenceTailRadius n r x y eta ≤
      eta / (18 * (n : ℝ)) +
        Real.exp (-eta ^ 2 / (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
          boundedIntervalSubgaussianVariance 0 4)) := by
  calc
    initializationUniformFixedBlockGaussianChordProfileReferenceTailRadius n r x y eta ≤
        (r : ℝ) * (outerWeightVariance r : ℝ) / 2 * (trainableVariance n : ℝ) * eta +
          Real.exp (-eta ^ 2 / (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
            boundedIntervalSubgaussianVariance 0 4)) :=
      initializationUniformFixedBlockGaussianChordProfileReferenceTailRadius_le x y eta heta
    _ = _ := by
      rw [outerWeightVariance_coe, trainableVariance_coe]
      have hnReal : (n : ℝ) ≠ 0 := by exact_mod_cast hn
      have hrReal : (r : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hr)
      field_simp
      ring

/-- Any positive profile-radius and Hoeffding-charge budgets admit a common
large width and nonnegative profile tolerance. -/
theorem exists_initializationUniformFixedBlockGaussianChordProfile_calibration
    {rho epsilon : ℝ} (hrho : 0 < rho) (hepsilon : 0 < epsilon) :
    ∃ n : ℕ, 5 ≤ n ∧ ∃ eta : ℝ, 0 ≤ eta ∧
      eta / (18 * (n : ℝ)) +
          Real.exp (-eta ^ 2 / (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
            boundedIntervalSubgaussianVariance 0 4)) < rho ∧
        2 * Real.exp (-eta ^ 2 / (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
          boundedIntervalSubgaussianVariance 0 4)) < epsilon := by
  let c : ℝ := 81 * rho ^ 2 / 8
  have hc : 0 < c := by positivity
  have hlim : Tendsto (fun n : ℕ ↦ Real.exp (-(c * (n : ℝ)))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  have hsmall : ∀ᶠ n : ℕ in atTop,
      Real.exp (-(c * (n : ℝ))) < min (rho / 2) (epsilon / 2) :=
    hlim.eventually (eventually_lt_nhds (lt_min (half_pos hrho) (half_pos hepsilon)))
  obtain ⟨n, hn, hsmall⟩ := ((eventually_ge_atTop 5).and hsmall).exists
  let eta : ℝ := 9 * rho * (n : ℝ)
  have hnNat : 0 < n := lt_of_lt_of_le (by norm_num) hn
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast hnNat
  have heta : 0 ≤ eta := by positivity
  have hsum : (∑ _j : Fin n,
      boundedIntervalSubgaussianVariance 0 4) = (4 * n : ℝ≥0) := by
    norm_num [boundedIntervalSubgaussianVariance, Finset.sum_const, nsmul_eq_mul]
    ring
  have hlinear : eta / (18 * (n : ℝ)) = rho / 2 := by
    dsimp only [eta]
    field_simp
    ring
  have hquadratic : eta ^ 2 / (2 * (↑(∑ _j : Fin n,
      boundedIntervalSubgaussianVariance 0 4) : ℝ)) = c * (n : ℝ) := by
    rw [hsum]
    dsimp only [eta, c]
    push_cast
    field_simp
    ring
  have hquadratic_neg : -eta ^ 2 / (2 * (↑(∑ _j : Fin n,
      boundedIntervalSubgaussianVariance 0 4) : ℝ)) = -(c * (n : ℝ)) := by
    rw [show -eta ^ 2 / (2 * (↑(∑ _j : Fin n,
      boundedIntervalSubgaussianVariance 0 4) : ℝ)) =
      -(eta ^ 2 / (2 * (↑(∑ _j : Fin n,
        boundedIntervalSubgaussianVariance 0 4) : ℝ))) by ring]
    rw [hquadratic]
  refine ⟨n, hn, eta, heta, ?_, ?_⟩
  · rw [hlinear, hquadratic_neg]
    calc
      rho / 2 + Real.exp (-(c * (n : ℝ))) < rho / 2 + rho / 2 := by
        gcongr
        exact hsmall.trans_le (min_le_left _ _)
      _ = rho := by ring
  · rw [hquadratic_neg]
    nlinarith [hsmall.trans_le (min_le_right _ _)]

/-- The preceding scalar choice controls the actual profile-centering radius
uniformly over all source pairs at every fixed positive rank. -/
theorem exists_initializationUniformFixedBlockGaussianChordProfileReferenceTail_calibration
    (r : ℕ) (hr : 0 < r) {rho epsilon : ℝ} (hrho : 0 < rho) (hepsilon : 0 < epsilon) :
    ∃ n : ℕ, 5 ≤ n ∧ ∃ eta : ℝ, 0 ≤ eta ∧
      (∀ x y : ℝ,
        initializationUniformFixedBlockGaussianChordProfileReferenceTailRadius n r x y eta < rho) ∧
      2 * Real.exp (-eta ^ 2 / (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
        boundedIntervalSubgaussianVariance 0 4)) < epsilon := by
  obtain ⟨n, hn, eta, heta, hprofile, htail⟩ :=
    exists_initializationUniformFixedBlockGaussianChordProfile_calibration hrho hepsilon
  refine ⟨n, hn, eta, heta, ?_, htail⟩
  intro x y
  have hn' : n ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by norm_num) hn)
  exact (initializationUniformFixedBlockGaussianChordProfileReferenceTailRadius_le_eta_div
    hn' hr x y eta heta).trans_lt hprofile

end

end MMNNTrain
