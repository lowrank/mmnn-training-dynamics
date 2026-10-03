import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberGaussianChordReferenceFiveTestLimitStrict

/-!
The Gaussian-chord five-test reference limit along arbitrary cofinal width and
rank schedules.  The diagonal formulation was only a convenient packaging:
after variance normalization, the finite profile factor depends on the rank
alone, while profile centering is uniform in the positive rank.
-/

namespace MMNNTrain

open Filter MeasureTheory Topology

noncomputable section

/-- At positive width and rank, variance normalization makes the profile
factor at its exact mean depend only on the rank. -/
theorem initializationUniformFixedBlockGaussianChordProfileFactor_profileMean_eq_width_rank
    {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (x y : ℝ) :
    initializationUniformFixedBlockGaussianChordProfileFactor n r
      (initializationUniformFixedBlockHiddenChordProfileMean n r x y) =
        (Real.sqrt (1 + uniformSineChordSqMean x y / (9 * (r : ℝ))))⁻¹ ^ r / 2 := by
  let q : ℝ := uniformSineChordSqMean x y
  have hq : 0 ≤ q := uniformSineChordSqMean_nonneg x y
  have hnReal : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hrReal : (r : ℝ) ≠ 0 := by exact_mod_cast hr
  have hvariance : (Real.toNNReal ((trainableVariance n : ℝ) *
      initializationUniformFixedBlockHiddenChordProfileMean n r x y) : ℝ) = q / 3 := by
    rw [initializationUniformFixedBlockHiddenChordProfileMean_eq_width_mul,
      trainableVariance_coe]
    have hscaled : 1 / (3 * (n : ℝ)) * ((n : ℝ) * q) = q / 3 := by
      field_simp [hnReal]
    rw [hscaled, Real.coe_toNNReal]
    exact div_nonneg hq (by norm_num)
  unfold initializationUniformFixedBlockGaussianChordProfileFactor
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hvariance,
    outerWeightVariance_coe]
  congr 4
  field_simp [hrReal]
  ring

/-- If both dimensions are cofinal, the finite profile factor at its exact
mean converges to the same Gaussian chord limit as on the diagonal. -/
theorem tendsto_initializationUniformFixedBlockGaussianChordProfileFactor_profileMean_of_cofinal
    (width rank : ℕ → ℕ) (hwidth : Tendsto width atTop atTop)
    (hrank : Tendsto rank atTop atTop) (x y : ℝ) :
    Tendsto (fun t ↦
      initializationUniformFixedBlockGaussianChordProfileFactor (width t) (rank t)
        (initializationUniformFixedBlockHiddenChordProfileMean (width t) (rank t) x y))
      atTop (𝓝 (diagonalGaussianChordReferenceLimitKernel x y)) := by
  have hq : 0 ≤ uniformSineChordSqMean x y := uniformSineChordSqMean_nonneg x y
  have hfactor : (fun t ↦
      initializationUniformFixedBlockGaussianChordProfileFactor (width t) (rank t)
        (initializationUniformFixedBlockHiddenChordProfileMean (width t) (rank t) x y)) =ᶠ[atTop]
      fun t ↦
        (Real.sqrt (1 + uniformSineChordSqMean x y / (9 * (rank t : ℝ))))⁻¹ ^ rank t / 2 := by
    filter_upwards [hwidth.eventually (eventually_ne_atTop 0),
      hrank.eventually (eventually_ne_atTop 0)] with t htWidth htRank
    exact initializationUniformFixedBlockGaussianChordProfileFactor_profileMean_eq_width_rank
      htWidth htRank x y
  simpa only [diagonalGaussianChordReferenceLimitKernel] using
    ((tendsto_diagonalGaussianChordSqrtInverseProduct hq).comp hrank).congr' hfactor.symm

/-- Along a cofinal width/rank schedule, profile centering of the deterministic
Gaussian-chord reference vanishes pointwise. -/
theorem tendsto_initializationGaussianChordReference_sub_profileMean_of_cofinal
    (width rank : ℕ → ℕ) (hwidth : Tendsto width atTop atTop)
    (hrank : Tendsto rank atTop atTop) (x y : ℝ) :
    Tendsto (fun t ↦
      initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel (width t) (rank t) x y -
        initializationUniformFixedBlockGaussianChordProfileFactor (width t) (rank t)
          (initializationUniformFixedBlockHiddenChordProfileMean (width t) (rank t) x y))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro epsilon hepsilon
  let c : ℝ := 81 * epsilon ^ 2 / 8
  have hc : 0 < c := by
    dsimp only [c]
    positivity
  have hwidthReal : Tendsto (fun t ↦ (width t : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hwidth
  have hexp : Tendsto (fun t ↦ Real.exp (-(c * (width t : ℝ)))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (hwidthReal.const_mul_atTop hc)
  have hsmall : ∀ᶠ t : ℕ in atTop,
      Real.exp (-(c * (width t : ℝ))) < epsilon / 2 :=
    hexp.eventually (Iio_mem_nhds (half_pos hepsilon))
  have hall : ∀ᶠ t : ℕ in atTop,
      0 < width t ∧ 0 < rank t ∧
        Real.exp (-(c * (width t : ℝ))) < epsilon / 2 := by
    filter_upwards [hwidth.eventually (eventually_gt_atTop 0),
      hrank.eventually (eventually_gt_atTop 0), hsmall] with t htWidth htRank htSmall
    exact ⟨htWidth, htRank, htSmall⟩
  rcases eventually_atTop.1 hall with ⟨N, hN⟩
  refine ⟨N, fun t ht ↦ ?_⟩
  rcases hN t ht with ⟨htWidth, htRank, hsmall⟩
  let n := width t
  let r := rank t
  let eta : ℝ := 9 * epsilon * (n : ℝ)
  have hn : n ≠ 0 := Nat.ne_of_gt htWidth
  have hr : 0 < r := htRank
  have heta : 0 ≤ eta := by
    dsimp only [eta]
    positivity
  have hsum : (∑ _j : Fin n, boundedIntervalSubgaussianVariance 0 4) =
      (4 : NNReal) * (n : NNReal) := by
    norm_num [boundedIntervalSubgaussianVariance, Finset.sum_const, nsmul_eq_mul]
    ring
  have hlinear : eta / (18 * (n : ℝ)) = epsilon / 2 := by
    dsimp only [eta]
    have hnReal : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    field_simp
    ring
  have hquadratic : eta ^ 2 /
      (2 * (↑(∑ _j : Fin n, boundedIntervalSubgaussianVariance 0 4) : ℝ)) =
        c * (n : ℝ) := by
    rw [hsum]
    dsimp only [eta, c]
    push_cast
    have hnReal : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    field_simp
    ring
  have hquadratic_neg : -eta ^ 2 /
      (2 * (↑(∑ _j : Fin n, boundedIntervalSubgaussianVariance 0 4) : ℝ)) =
        -(c * (n : ℝ)) := by
    rw [show -eta ^ 2 /
        (2 * (↑(∑ _j : Fin n, boundedIntervalSubgaussianVariance 0 4) : ℝ)) =
        -(eta ^ 2 /
          (2 * (↑(∑ _j : Fin n, boundedIntervalSubgaussianVariance 0 4) : ℝ))) by ring]
    rw [hquadratic]
  let k : Fin n := ⟨0, htWidth⟩
  have hradius : |initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y -
      initializationUniformFixedBlockGaussianChordProfileFactor n r
        (initializationUniformFixedBlockHiddenChordProfileMean n r x y)| ≤
      initializationUniformFixedBlockGaussianChordProfileReferenceTailRadius n r x y eta := by
    exact
      abs_initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_sub_profileMean_le
        k x y eta heta
  have hradius' := initializationUniformFixedBlockGaussianChordProfileReferenceTailRadius_le_eta_div
    hn hr x y eta heta
  rw [hlinear, hquadratic_neg] at hradius'
  change dist (initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y -
      initializationUniformFixedBlockGaussianChordProfileFactor n r
        (initializationUniformFixedBlockHiddenChordProfileMean n r x y)) 0 < epsilon
  rw [Real.dist_eq, sub_zero]
  calc
    |initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y -
        initializationUniformFixedBlockGaussianChordProfileFactor n r
          (initializationUniformFixedBlockHiddenChordProfileMean n r x y)| ≤
        initializationUniformFixedBlockGaussianChordProfileReferenceTailRadius n r x y eta :=
      hradius
    _ ≤ epsilon / 2 + Real.exp (-(c * (n : ℝ))) := hradius'
    _ < epsilon / 2 + epsilon / 2 := by
      gcongr
    _ = epsilon := by ring

/-- The deterministic Gaussian-chord reference kernel has its diagonal limit
along every pair of cofinal width and rank sequences. -/
theorem tendsto_initializationGaussianChordReferenceKernel_of_cofinal
    (width rank : ℕ → ℕ) (hwidth : Tendsto width atTop atTop)
    (hrank : Tendsto rank atTop atTop) (x y : ℝ) :
    Tendsto (fun t ↦
      initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel (width t) (rank t) x y)
      atTop (𝓝 (diagonalGaussianChordReferenceLimitKernel x y)) := by
  have hfactor :=
    tendsto_initializationUniformFixedBlockGaussianChordProfileFactor_profileMean_of_cofinal
      width rank hwidth hrank x y
  have herror := tendsto_initializationGaussianChordReference_sub_profileMean_of_cofinal
    width rank hwidth hrank x y
  have hsum := hfactor.add herror
  have heq : (fun t ↦
      initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel
        (width t) (rank t) x y) =ᶠ[atTop]
      fun t ↦
        initializationUniformFixedBlockGaussianChordProfileFactor (width t) (rank t)
            (initializationUniformFixedBlockHiddenChordProfileMean (width t) (rank t) x y) +
          (initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel
              (width t) (rank t) x y -
            initializationUniformFixedBlockGaussianChordProfileFactor (width t) (rank t)
              (initializationUniformFixedBlockHiddenChordProfileMean
                (width t) (rank t) x y)) := by
    filter_upwards with t
    ring
  simpa only [add_zero] using hsum.congr' heq.symm

/-- Every normalized five-test reference entry has the common limiting source
integral along arbitrary cofinal width and rank schedules. -/
theorem tendsto_initializationGaussianChordReferenceFiveTestMatrix_apply_of_cofinal
    (width rank : ℕ → ℕ) (hwidth : Tendsto width atTop atTop)
    (hrank : Tendsto rank atTop atTop) (i j : Fin 5) :
    Tendsto (fun t ↦
      initializationOuterFeatureMatrixFiberGaussianChordReferenceFiveTestMatrix
        (width t) (rank t) i j)
      atTop (𝓝 (diagonalGaussianChordReferenceFiveTestMatrixLimit i j)) := by
  let nu : Measure ℝ := normalizedIntervalMeasure
  let F : ℕ → ℝ × ℝ → ℝ := fun t p ↦
    initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel (width t) (rank t) p.1 p.2 *
      trigonometricFiveTest i p.1 * trigonometricFiveTest j p.2
  let f : ℝ × ℝ → ℝ := fun p ↦
    diagonalGaussianChordReferenceLimitKernel p.1 p.2 *
      trigonometricFiveTest i p.1 * trigonometricFiveTest j p.2
  let _ : IsFiniteMeasure nu := ⟨by
    dsimp only [nu]
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  have hDint : Integrable (fun _ : ℝ × ℝ ↦ (2 : ℝ)) (nu.prod nu) := integrable_const _
  have hmeas (t : ℕ) : AEStronglyMeasurable (F t) (nu.prod nu) := by
    dsimp only [F, nu]
    exact (integrable_initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_weighted
      (width t) (rank t) i j).aestronglyMeasurable
  have hbound (t : ℕ) (p : ℝ × ℝ) : ‖F t p‖ ≤ 2 := by
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    rw [abs_of_nonneg
      (initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_nonneg
        (width t) (rank t) p.1 p.2)]
    calc
      initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel
          (width t) (rank t) p.1 p.2 *
          |trigonometricFiveTest i p.1| * |trigonometricFiveTest j p.2| ≤
          (1 / 2 : ℝ) * 2 * 2 := by
        gcongr
        · exact initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_le_half
            (width t) (rank t) p.1 p.2
        · exact abs_trigonometricFiveTest_le_two i p.1
        · exact abs_trigonometricFiveTest_le_two j p.2
      _ = 2 := by norm_num
  have hlim (p : ℝ × ℝ) : Tendsto (fun t ↦ F t p) atTop (𝓝 (f p)) := by
    dsimp only [F, f]
    exact ((tendsto_initializationGaussianChordReferenceKernel_of_cofinal
      width rank hwidth hrank p.1 p.2).mul_const (trigonometricFiveTest i p.1)).mul_const
        (trigonometricFiveTest j p.2)
  have hintegral : Tendsto (fun t ↦ ∫ p, F t p ∂nu.prod nu) atTop
      (𝓝 (∫ p, f p ∂nu.prod nu)) := by
    apply tendsto_integral_of_dominated_convergence 2 hmeas hDint
    · exact fun t ↦ Eventually.of_forall (hbound t)
    · exact Eventually.of_forall hlim
  simpa only [initializationOuterFeatureMatrixFiberGaussianChordReferenceFiveTestMatrix,
    diagonalGaussianChordReferenceFiveTestMatrixLimit, F, f, nu] using hintegral

/-- The complete normalized five-test reference matrix converges along every
pair of cofinal width and rank sequences. -/
theorem tendsto_initializationGaussianChordReferenceFiveTestMatrix_of_cofinal
    (width rank : ℕ → ℕ) (hwidth : Tendsto width atTop atTop)
    (hrank : Tendsto rank atTop atTop) :
    Tendsto (fun t ↦
      initializationOuterFeatureMatrixFiberGaussianChordReferenceFiveTestMatrix
        (width t) (rank t))
      atTop (𝓝 diagonalGaussianChordReferenceFiveTestMatrixLimit) := by
  exact tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦
    tendsto_initializationGaussianChordReferenceFiveTestMatrix_apply_of_cofinal
      width rank hwidth hrank i j

/-- Determinants of the normalized five-test references converge along every
pair of cofinal width and rank sequences. -/
theorem tendsto_initializationGaussianChordReferenceFiveTestMatrix_det_of_cofinal
    (width rank : ℕ → ℕ) (hwidth : Tendsto width atTop atTop)
    (hrank : Tendsto rank atTop atTop) :
    Tendsto (fun t ↦
      (initializationOuterFeatureMatrixFiberGaussianChordReferenceFiveTestMatrix
        (width t) (rank t)).det)
      atTop (𝓝 diagonalGaussianChordReferenceFiveTestMatrixLimit.det) := by
  set_option maxRecDepth 2000 in
    exact (continuous_id.matrix_det.tendsto _).comp
      (tendsto_initializationGaussianChordReferenceFiveTestMatrix_of_cofinal
        width rank hwidth hrank)

/-- Every cofinal width/rank schedule eventually has one positive normalized
five-test determinant floor. -/
theorem exists_pos_eventually_initializationGaussianChordReferenceFiveTest_det_lower_of_cofinal
    (width rank : ℕ → ℕ) (hwidth : Tendsto width atTop atTop)
    (hrank : Tendsto rank atTop atTop) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ t : ℕ in atTop,
      d ≤ (initializationOuterFeatureMatrixFiberGaussianChordReferenceFiveTestMatrix
        (width t) (rank t)).det := by
  let D := diagonalGaussianChordReferenceFiveTestMatrixLimit.det
  have hD : 0 < D := det_diagonalGaussianChordReferenceFiveTestMatrixLimit_pos
  have hhalf : D / 2 < D := by linarith
  refine ⟨D / 2, by positivity, ?_⟩
  filter_upwards [
    (tendsto_initializationGaussianChordReferenceFiveTestMatrix_det_of_cofinal
      width rank hwidth hrank).eventually (Ioi_mem_nhds hhalf)]
    with t ht
  exact ht.le

/-- The cofinal normalized determinant floor scales to the literal width-five
population reference determinant used by the relative-band tail. -/
theorem
    exists_pos_eventually_fivePopulationReference_det_lower_of_cofinal
    (width rank : ℕ → ℕ) (hwidth : Tendsto width atTop atTop)
    (hrank : Tendsto rank atTop atTop) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ t : ℕ in atTop,
      (width t : ℝ) ^ 5 * d ≤
        (initializationOuterFeatureMatrixFiberFivePopulationReference (width t) (rank t)).det := by
  obtain ⟨d, hd, hdet⟩ :=
    exists_pos_eventually_initializationGaussianChordReferenceFiveTest_det_lower_of_cofinal
      width rank hwidth hrank
  refine ⟨d, hd, ?_⟩
  filter_upwards [hwidth.eventually (eventually_ne_atTop 0), hdet] with t htWidth htDet
  exact gaussianChordFiveTest_det_lower_scales_populationReference htWidth htDet

end

end MMNNTrain
