import MMNNTrain.Model.Operators.IntegralRowSourceL2Kernel
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorCosinePopulationImage
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorFiberGaussianChordWeightedFiveMean

/-!
# Frozen sine population bilinear mean on arbitrary source L² tests

The existing weighted-five result is extended only at the deterministic
population level.  This allows the middle sine covariance to be tested on
the finite reference-kernel images used by the manuscript's triple-product
argument.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- One frozen sine row has the Gaussian-chord covariance formula against
two arbitrary source `L²` tests. -/
theorem integral_outerFeatureRowPair_inner_frozenHiddenTaylorSineFeature_mul_eq_kernel_l2
    {n r : ℕ} (M : ℕ)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (k : Fin n) (f g : Lp ℝ 2 normalizedIntervalMeasure) :
    (∫ p, inner ℝ f
        (outerFeatureMatrixFiberFrozenHiddenTaylorSineFeatureL2 M e k p) *
      inner ℝ g
        (outerFeatureMatrixFiberFrozenHiddenTaylorSineFeatureL2 M e k p)
      ∂outerFeatureMatrixFrozenHiddenTaylorCosineRowMeasure n r k) =
      ∫ x, ∫ y, outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e x y *
        f x * g y ∂normalizedIntervalMeasure ∂normalizedIntervalMeasure := by
  let ν : Measure (ℝ × (Fin r → ℝ)) :=
    outerFeatureMatrixFrozenHiddenTaylorCosineRowMeasure n r k
  let _ : IsProbabilityMeasure ν := by
    dsimp only [ν, outerFeatureMatrixFrozenHiddenTaylorCosineRowMeasure]
    exact Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let u : (ℝ × (Fin r → ℝ)) → ℝ → ℝ := fun p x ↦
    Real.sin (outerFeatureMatrixFiberFrozenHiddenTaylorPhase M e k p ((x + 1) / 2))
  have hcoeff (p : ℝ × (Fin r → ℝ))
      (h : Lp ℝ 2 normalizedIntervalMeasure) :
      inner ℝ h (outerFeatureMatrixFiberFrozenHiddenTaylorSineFeatureL2 M e k p) =
        ∫ x, u p x * h x ∂normalizedIntervalMeasure := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards
      [outerFeatureMatrixFiberFrozenHiddenTaylorSineFeatureL2_coeFn_ae_eq_phase e k p]
      with x hx
    rw [hx, Real.inner_apply]
    dsimp only [u]
    ring
  change (∫ p, inner ℝ f
      (outerFeatureMatrixFiberFrozenHiddenTaylorSineFeatureL2 M e k p) *
    inner ℝ g
      (outerFeatureMatrixFiberFrozenHiddenTaylorSineFeatureL2 M e k p) ∂ν) = _
  simp_rw [hcoeff]
  exact integral_rowSourceL2Coefficient_mul_l2Coefficient_eq_kernel ν u
    (outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e)
    (measurable_frozenHiddenTaylorSinePhase_on_row_source e k)
    (fun p x ↦ Real.abs_sin_le_one _)
    (fun x y ↦ by
      simpa only [ν, u, outerFeatureMatrixFrozenHiddenTaylorCosineRowMeasure] using
        integral_outerFeatureRowPair_frozenHiddenTaylorSine_covariance_eq_gaussianChord
          M e k x y)
    f g

/-- The complete-row frozen sine bilinear population mean is the explicit
Gaussian-chord integral for arbitrary source `L²` tests. -/
theorem outerFeatureMatrixFiberFrozenHiddenTaylorSineBilinearMean_eq_kernel_l2
    {n r : ℕ} (hn : n ≠ 0) (M : ℕ)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (f g : Lp ℝ 2 normalizedIntervalMeasure) :
    outerFeatureMatrixFiberFrozenHiddenTaylorSineBilinearMean M e f g =
      ∫ x, ∫ y, outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e x y *
        f x * g y ∂normalizedIntervalMeasure ∂normalizedIntervalMeasure := by
  have hplus : ‖f + g‖ ≤ ‖f‖ + ‖g‖ := norm_add_le _ _
  have hminus : ‖f - g‖ ≤ ‖f‖ + ‖g‖ := norm_sub_le _ _
  have hsumplus := integrable_sineQuadraticRowSum_of_norm_le
    (M := M) e (f + g) (add_nonneg (norm_nonneg _) (norm_nonneg _)) hplus
  have hsumminus := integrable_sineQuadraticRowSum_of_norm_le
    (M := M) e (f - g) (add_nonneg (norm_nonneg _) (norm_nonneg _)) hminus
  have hpolarized :
      outerFeatureMatrixFiberFrozenHiddenTaylorSineBilinearMean M e f g =
        ∫ rows, ∑ k, (n : ℝ)⁻¹ *
          inner ℝ f (outerFeatureMatrixFiberFrozenHiddenTaylorSineFeatureL2 M e k (rows k)) *
          inner ℝ g (outerFeatureMatrixFiberFrozenHiddenTaylorSineFeatureL2 M e k (rows k))
        ∂outerFeatureMatrixFiberRowMeasure n r := by
    unfold outerFeatureMatrixFiberFrozenHiddenTaylorSineBilinearMean
      outerFeatureMatrixFiberFrozenHiddenTaylorSineQuadraticMean
    rw [← integral_sub hsumplus hsumminus, ← integral_div]
    apply integral_congr_ae
    filter_upwards with rows
    unfold outerFeatureMatrixFiberFrozenHiddenTaylorSineQuadraticRowSum
      outerFeatureMatrixFiberFrozenHiddenTaylorSineQuadraticSummand
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    rw [inner_add_left, inner_sub_left]
    ring
  let tests : Fin 5 → Lp ℝ 2 normalizedIntervalMeasure := fun q ↦ if q = 0 then f else g
  let K : Fin 5 → Fin 5 → ℝ := fun q s ↦
    ∫ x, ∫ y, outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e x y *
      tests q x * tests s y ∂normalizedIntervalMeasure ∂normalizedIntervalMeasure
  let B : ℝ := max ‖f‖ ‖g‖
  have hB : 0 ≤ B := (norm_nonneg f).trans (le_max_left _ _)
  have htests (q : Fin 5) : ‖tests q‖ ≤ B := by
    by_cases hq : q = 0
    · simp only [tests, hq, if_pos, B]
      exact le_max_left _ _
    · simp only [tests, hq, if_neg, B]
      exact le_max_right _ _
  have hnormalized := integral_normalizedFiveRowProduct_eq_rowMean hn
    (fun k p q ↦ inner ℝ (tests q)
      (outerFeatureMatrixFiberFrozenHiddenTaylorSineFeatureL2 M e k p))
    K
    (fun k q ↦
      (continuous_const.inner
        (continuous_outerFeatureMatrixFiberFrozenHiddenTaylorSineFeatureL2 e k)).measurable)
    hB
    (fun k p q ↦
      (abs_real_inner_le_norm _ _).trans (by
        calc
          ‖tests q‖ *
              ‖outerFeatureMatrixFiberFrozenHiddenTaylorSineFeatureL2 M e k p‖ ≤
              B * 1 := by
            gcongr
            · exact htests q
            · exact outerFeatureMatrixFiberFrozenHiddenTaylorSineFeatureL2_norm_le_one e k p
          _ = B := by ring))
    (fun k q s ↦ by
      exact integral_outerFeatureRowPair_inner_frozenHiddenTaylorSineFeature_mul_eq_kernel_l2
        M e k (tests q) (tests s))
    (0 : Fin 5) (1 : Fin 5)
  rw [hpolarized]
  simpa only [tests, K, Fin.zero_eta, if_pos, if_neg (by decide : (1 : Fin 5) ≠ 0)] using
    hnormalized

end

end MMNNTrain
