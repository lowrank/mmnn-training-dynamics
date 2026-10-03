import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureLimitKernelStrictQuadratic
import MMNNTrain.Initialization.Covariance.InitializationTrigonometricFiveTests

/-!
The limiting Gaussian-chord five-test matrix after multiplication by a
continuous point/chord section.  A section which is nonzero almost everywhere
preserves independence of the five orthonormal tests, while strictness of the
limiting kernel makes their weighted matrix positive definite.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

private theorem diagonalGaussianChordReferenceLimitKernel_comm_weighted (x y : ℝ) :
    diagonalGaussianChordReferenceLimitKernel x y =
      diagonalGaussianChordReferenceLimitKernel y x := by
  unfold diagonalGaussianChordReferenceLimitKernel
  rw [uniformSineChordSqMean_comm]

private theorem diagonalGaussianChordReferenceLimitKernel_nonneg_weighted (x y : ℝ) :
    0 ≤ diagonalGaussianChordReferenceLimitKernel x y := by
  unfold diagonalGaussianChordReferenceLimitKernel
  positivity

private theorem diagonalGaussianChordReferenceLimitKernel_le_half_weighted (x y : ℝ) :
    diagonalGaussianChordReferenceLimitKernel x y ≤ 1 / 2 := by
  unfold diagonalGaussianChordReferenceLimitKernel
  apply (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).mpr
  exact Real.exp_le_one_iff.mpr (by
    have := uniformSineChordSqMean_nonneg x y
    linarith)

/-- A compact section times a five-test linear combination. -/
def weightedTrigonometricFiveCompactDensity
    (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) (a : Fin 5 → ℝ) : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
  ⟨fun x ↦ v x * ∑ i, a i * trigonometricFiveTest i x,
    v.continuous.mul (continuous_finsetSum Finset.univ fun i _ ↦
      continuous_const.mul ((continuous_trigonometricFiveTest i).comp continuous_subtype_val))⟩

/-- The limiting five-test matrix weighted on both source variables by `v`. -/
def diagonalGaussianChordReferenceWeightedFiveTestMatrixLimit
    (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j ↦ ∫ p : ℝ × ℝ,
    diagonalGaussianChordReferenceLimitKernel p.1 p.2 *
      (uniformSineFeatureCompactDensityExtension v p.1 * trigonometricFiveTest i p.1) *
        (uniformSineFeatureCompactDensityExtension v p.2 * trigonometricFiveTest j p.2)
    ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure)

private theorem integrable_weightedFiveMatrix_entry
    (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) (i j : Fin 5) :
    Integrable (fun p : ℝ × ℝ ↦
      diagonalGaussianChordReferenceLimitKernel p.1 p.2 *
        (uniformSineFeatureCompactDensityExtension v p.1 * trigonometricFiveTest i p.1) *
          (uniformSineFeatureCompactDensityExtension v p.2 * trigonometricFiveTest j p.2))
      (normalizedIntervalMeasure.prod normalizedIntervalMeasure) := by
  let _ : IsFiniteMeasure normalizedIntervalMeasure :=
    ⟨by rw [normalizedIntervalMeasure_univ]; norm_num⟩
  have hkernel : Continuous (fun p : ℝ × ℝ ↦
      diagonalGaussianChordReferenceLimitKernel p.1 p.2) := by
    rw [show (fun p : ℝ × ℝ ↦ diagonalGaussianChordReferenceLimitKernel p.1 p.2) =
        fun p ↦ uniformSineFeatureGaussianWeight p.1 *
          uniformSineFeatureGaussianWeight p.2 *
          Real.exp (uniformSineFeatureInner p.1 p.2 / 9) / 2 by
      funext p
      exact diagonalGaussianChordReferenceLimitKernel_eq_radial_inner p.1 p.2]
    exact (((continuous_uniformSineFeatureGaussianWeight.comp continuous_fst).mul
      (continuous_uniformSineFeatureGaussianWeight.comp continuous_snd)).mul
        (Real.continuous_exp.comp (continuous_uniformSineFeatureInner.div_const 9))).div_const 2
  have hcontinuous : Continuous (fun p : ℝ × ℝ ↦
      diagonalGaussianChordReferenceLimitKernel p.1 p.2 *
        (uniformSineFeatureCompactDensityExtension v p.1 * trigonometricFiveTest i p.1) *
          (uniformSineFeatureCompactDensityExtension v p.2 * trigonometricFiveTest j p.2)) :=
    (hkernel.mul
      ((continuous_uniformSineFeatureCompactDensityExtension v).comp continuous_fst |>.mul
        ((continuous_trigonometricFiveTest i).comp continuous_fst))).mul
      ((continuous_uniformSineFeatureCompactDensityExtension v).comp continuous_snd |>.mul
        ((continuous_trigonometricFiveTest j).comp continuous_snd))
  apply Integrable.of_bound hcontinuous.aestronglyMeasurable (2 * ‖v‖ ^ 2)
  filter_upwards with p
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (diagonalGaussianChordReferenceLimitKernel_nonneg_weighted p.1 p.2)]
  have hweight (x : ℝ) : |uniformSineFeatureCompactDensityExtension v x| ≤ ‖v‖ :=
    abs_uniformSineFeatureCompactDensityExtension_le_norm v x
  calc
    diagonalGaussianChordReferenceLimitKernel p.1 p.2 *
          (|uniformSineFeatureCompactDensityExtension v p.1| *
            |trigonometricFiveTest i p.1|) *
          (|uniformSineFeatureCompactDensityExtension v p.2| *
            |trigonometricFiveTest j p.2|) ≤
        (1 / 2 : ℝ) * (‖v‖ * 2) * (‖v‖ * 2) := by
      gcongr
      · exact diagonalGaussianChordReferenceLimitKernel_le_half_weighted p.1 p.2
      · exact hweight p.1
      · exact abs_trigonometricFiveTest_le_two i p.1
      · exact hweight p.2
      · exact abs_trigonometricFiveTest_le_two j p.2
    _ = 2 * ‖v‖ ^ 2 := by ring

/-- An almost-everywhere nonvanishing section cannot annihilate a nonzero
linear combination of the five orthonormal tests. -/
theorem weightedTrigonometricFiveCompactDensity_ne_zero_of_ae_ne_zero
    (v : C(Set.Icc (-1 : ℝ) 1, ℝ))
    (hv : ∀ᵐ x ∂normalizedIntervalMeasure,
      uniformSineFeatureCompactDensityExtension v x ≠ 0)
    (a : Fin 5 → ℝ) (ha : a ≠ 0) :
    weightedTrigonometricFiveCompactDensity v a ≠ 0 := by
  intro hzero
  have hsource : ∀ᵐ x ∂normalizedIntervalMeasure, x ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [normalizedIntervalMeasure]
    exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) (1 / 2 : ENNReal)
  have hsum : ∀ᵐ x ∂normalizedIntervalMeasure,
      ∑ i, a i * trigonometricFiveTest i x = 0 := by
    filter_upwards [hv, hsource] with x hvx hx
    have hz := DFunLike.congr_fun hzero ⟨x, hx⟩
    change v ⟨x, hx⟩ * (∑ i, a i * trigonometricFiveTest i x) = 0 at hz
    rw [← uniformSineFeatureCompactDensityExtension_of_mem v x hx] at hz
    exact (mul_eq_zero.mp hz).resolve_left hvx
  have hcombination : ∑ i, a i • trigonometricFiveTests i = 0 := by
    apply Lp.ext
    have hsum_coe := Lp.coeFn_finsetSum Finset.univ
      (fun i ↦ a i • trigonometricFiveTests i)
    have hsmul (i : Fin 5) := Lp.coeFn_smul (a i) (trigonometricFiveTests i)
    filter_upwards [hsum, hsum_coe,
      trigonometricFiveTestL2_coeFn_ae 0, trigonometricFiveTestL2_coeFn_ae 1,
      trigonometricFiveTestL2_coeFn_ae 2, trigonometricFiveTestL2_coeFn_ae 3,
      trigonometricFiveTestL2_coeFn_ae 4,
      hsmul 0, hsmul 1, hsmul 2, hsmul 3, hsmul 4,
      Lp.coeFn_zero ℝ 2 normalizedIntervalMeasure] with x hx hsum_coe
        hrep0 hrep1 hrep2 hrep3 hrep4 hsmul0 hsmul1 hsmul2 hsmul3 hsmul4 hzero'
    rw [hzero']
    rw [hsum_coe]
    simp only [Fin.sum_univ_five]
    simp only [Pi.add_apply, Pi.zero_apply]
    rw [hsmul0, hsmul1, hsmul2, hsmul3, hsmul4]
    change a 0 * trigonometricFiveTests 0 x + a 1 * trigonometricFiveTests 1 x +
        a 2 * trigonometricFiveTests 2 x + a 3 * trigonometricFiveTests 3 x +
        a 4 * trigonometricFiveTests 4 x = 0
    unfold trigonometricFiveTests
    rw [hrep0, hrep1, hrep2, hrep3, hrep4]
    simpa only [Fin.sum_univ_five] using hx
  apply ha
  funext i
  exact Fintype.linearIndependent_iff.mp orthonormal_trigonometricFiveTests.linearIndependent
    a hcombination i

/-- The weighted matrix quadratic form is the limiting-kernel quadratic form
of the corresponding weighted compact density. -/
theorem dotProduct_mulVec_diagonalGaussianChordReferenceWeightedFiveTestMatrixLimit
    (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) (a : Fin 5 → ℝ) :
    dotProduct a
        (Matrix.mulVec (diagonalGaussianChordReferenceWeightedFiveTestMatrixLimit v) a) =
      ∫ p : ℝ × ℝ,
        diagonalGaussianChordReferenceLimitKernel p.1 p.2 *
          uniformSineFeatureCompactDensityExtension
            (weightedTrigonometricFiveCompactDensity v a) p.1 *
          uniformSineFeatureCompactDensityExtension
            (weightedTrigonometricFiveCompactDensity v a) p.2
        ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure) := by
  let _ : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  have hint (i j : Fin 5) := integrable_weightedFiveMatrix_entry v i j
  unfold diagonalGaussianChordReferenceWeightedFiveTestMatrixLimit
  change (∑ i, a i * ∑ j,
    (∫ p : ℝ × ℝ, diagonalGaussianChordReferenceLimitKernel p.1 p.2 *
      (uniformSineFeatureCompactDensityExtension v p.1 * trigonometricFiveTest i p.1) *
      (uniformSineFeatureCompactDensityExtension v p.2 * trigonometricFiveTest j p.2)
      ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure)) * a j) = _
  calc
    ∑ i, a i * ∑ j, (∫ p : ℝ × ℝ, _
        ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure)) * a j =
        ∑ i, ∑ j, ∫ p : ℝ × ℝ,
          a i * (diagonalGaussianChordReferenceLimitKernel p.1 p.2 *
            (uniformSineFeatureCompactDensityExtension v p.1 * trigonometricFiveTest i p.1) *
            (uniformSineFeatureCompactDensityExtension v p.2 * trigonometricFiveTest j p.2)) *
            a j ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [← integral_mul_const, ← integral_const_mul, mul_assoc]
    _ = ∫ p : ℝ × ℝ, ∑ i, ∑ j,
          a i * (diagonalGaussianChordReferenceLimitKernel p.1 p.2 *
            (uniformSineFeatureCompactDensityExtension v p.1 * trigonometricFiveTest i p.1) *
            (uniformSineFeatureCompactDensityExtension v p.2 * trigonometricFiveTest j p.2)) *
            a j ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure) := by
      symm
      rw [integral_finsetSum Finset.univ]
      · apply Finset.sum_congr rfl
        intro i _
        exact integral_finsetSum Finset.univ fun j _ ↦
          ((hint i j).const_mul (a i)).mul_const (a j)
      · intro i _
        exact integrable_finsetSum Finset.univ fun j _ ↦
          ((hint i j).const_mul (a i)).mul_const (a j)
    _ = ∫ p : ℝ × ℝ,
        diagonalGaussianChordReferenceLimitKernel p.1 p.2 *
          uniformSineFeatureCompactDensityExtension
            (weightedTrigonometricFiveCompactDensity v a) p.1 *
          uniformSineFeatureCompactDensityExtension
            (weightedTrigonometricFiveCompactDensity v a) p.2
          ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure) := by
      apply integral_congr_ae
      have hsource : ∀ᵐ x ∂normalizedIntervalMeasure,
          x ∈ Set.Icc (-1 : ℝ) 1 := by
        rw [normalizedIntervalMeasure]
        exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) (1 / 2 : ENNReal)
      have hprod : ∀ᵐ p ∂normalizedIntervalMeasure.prod normalizedIntervalMeasure,
          p.1 ∈ Set.Icc (-1 : ℝ) 1 ∧ p.2 ∈ Set.Icc (-1 : ℝ) 1 := by
        have hmeas : MeasurableSet
            {p : ℝ × ℝ | p.1 ∈ Set.Icc (-1 : ℝ) 1 ∧ p.2 ∈ Set.Icc (-1 : ℝ) 1} :=
          (measurableSet_Icc.preimage measurable_fst).inter
            (measurableSet_Icc.preimage measurable_snd)
        apply (Measure.ae_prod_iff_ae_ae hmeas).2
        filter_upwards [hsource] with x hx
        filter_upwards [hsource] with y hy
        exact ⟨hx, hy⟩
      filter_upwards [hprod] with p hp
      rw [uniformSineFeatureCompactDensityExtension_of_mem
          (weightedTrigonometricFiveCompactDensity v a) p.1 hp.1,
        uniformSineFeatureCompactDensityExtension_of_mem
          (weightedTrigonometricFiveCompactDensity v a) p.2 hp.2,
        uniformSineFeatureCompactDensityExtension_of_mem v p.1 hp.1,
        uniformSineFeatureCompactDensityExtension_of_mem v p.2 hp.2]
      change (∑ i, ∑ j, _) =
        diagonalGaussianChordReferenceLimitKernel p.1 p.2 *
          (v ⟨p.1, hp.1⟩ * ∑ i, a i * trigonometricFiveTest i p.1) *
          (v ⟨p.2, hp.2⟩ * ∑ j, a j * trigonometricFiveTest j p.2)
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

private theorem weightedFiveMatrixLimit_isHermitian
    (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    (diagonalGaussianChordReferenceWeightedFiveTestMatrixLimit v).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [star_trivial]
  unfold diagonalGaussianChordReferenceWeightedFiveTestMatrixLimit
  rw [← integral_prod_swap (fun p : ℝ × ℝ ↦
    diagonalGaussianChordReferenceLimitKernel p.1 p.2 *
      (uniformSineFeatureCompactDensityExtension v p.1 * trigonometricFiveTest j p.1) *
      (uniformSineFeatureCompactDensityExtension v p.2 * trigonometricFiveTest i p.2))]
  apply integral_congr_ae
  filter_upwards with p
  change diagonalGaussianChordReferenceLimitKernel p.2 p.1 *
      (uniformSineFeatureCompactDensityExtension v p.2 * trigonometricFiveTest j p.2) *
      (uniformSineFeatureCompactDensityExtension v p.1 * trigonometricFiveTest i p.1) = _
  rw [diagonalGaussianChordReferenceLimitKernel_comm_weighted]
  ring

/-- An almost-everywhere nonvanishing compact section gives a strictly
positive definite weighted limiting five-test matrix. -/
theorem posDef_diagonalGaussianChordReferenceWeightedFiveTestMatrixLimit
    (v : C(Set.Icc (-1 : ℝ) 1, ℝ))
    (hv : ∀ᵐ x ∂normalizedIntervalMeasure,
      uniformSineFeatureCompactDensityExtension v x ≠ 0) :
    Matrix.PosDef (diagonalGaussianChordReferenceWeightedFiveTestMatrixLimit v) := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos (weightedFiveMatrixLimit_isHermitian v)
  intro a ha
  simp only [star_trivial]
  rw [dotProduct_mulVec_diagonalGaussianChordReferenceWeightedFiveTestMatrixLimit]
  exact integral_diagonalGaussianChordReferenceLimitKernel_mul_compactDensity_pos _
    (weightedTrigonometricFiveCompactDensity_ne_zero_of_ae_ne_zero v hv a ha)

/-- The weighted limiting five-test determinant is strictly positive. -/
theorem det_diagonalGaussianChordReferenceWeightedFiveTestMatrixLimit_pos
    (v : C(Set.Icc (-1 : ℝ) 1, ℝ))
    (hv : ∀ᵐ x ∂normalizedIntervalMeasure,
      uniformSineFeatureCompactDensityExtension v x ≠ 0) :
    0 < (diagonalGaussianChordReferenceWeightedFiveTestMatrixLimit v).det :=
  (posDef_diagonalGaussianChordReferenceWeightedFiveTestMatrixLimit v hv).det_pos

end

end MMNNTrain
