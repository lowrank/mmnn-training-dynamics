import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorSineBilinearMeanL2Kernel
import MMNNTrain.Initialization.Fields.Score.InitializationGaussianChordReferenceKernelOperatorTripleIdentification

/-!
# Frozen/reference kernel comparison on deterministic reference images

The finite reference-kernel images are bounded by one almost everywhere.  A
uniform comparison of the frozen and reference kernels therefore transfers to
their bilinear integrals with no loss in the constant.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

private instance : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
  rw [normalizedIntervalMeasure_univ]
  norm_num⟩

private theorem integrable_boundedKernel_mul_l2_prod
    (K : ℝ → ℝ → ℝ) (hK : Measurable (fun p : ℝ × ℝ ↦ K p.1 p.2))
    (hbound : ∀ x y, |K x y| ≤ 1) (f g : Lp ℝ 2 normalizedIntervalMeasure) :
    Integrable (fun p : ℝ × ℝ ↦ K p.1 p.2 * f p.1 * g p.2)
      (normalizedIntervalMeasure.prod normalizedIntervalMeasure) := by
  have hfint : Integrable f normalizedIntervalMeasure :=
    (Lp.memLp f).integrable (by norm_num)
  have hgint : Integrable g normalizedIntervalMeasure :=
    (Lp.memLp g).integrable (by norm_num)
  have hdom : Integrable (fun p : ℝ × ℝ ↦ |f p.1| * |g p.2|)
      (normalizedIntervalMeasure.prod normalizedIntervalMeasure) :=
    hfint.norm.mul_prod hgint.norm
  apply Integrable.mono' hdom
    ((hK.mul ((Lp.stronglyMeasurable f).measurable.comp measurable_fst)).mul
      ((Lp.stronglyMeasurable g).measurable.comp measurable_snd)).aestronglyMeasurable
  filter_upwards with p
  change |K p.1 p.2 * f p.1 * g p.2| ≤ |f p.1| * |g p.2|
  rw [abs_mul, abs_mul]
  calc
    |K p.1 p.2| * |f p.1| * |g p.2| ≤ 1 * |f p.1| * |g p.2| := by
      gcongr
      exact hbound p.1 p.2
    _ = |f p.1| * |g p.2| := by ring

private theorem ae_referenceWeightedFiveTest_abs_le_one
    (t : ℕ) (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) (hv : ‖v‖ ≤ 1) (i : Fin 5) :
    ∀ᵐ x ∂normalizedIntervalMeasure,
      |initializationGaussianChordReferenceKernelWeightedFiveTestL2 t v i x| ≤ 1 := by
  filter_upwards
    [initializationGaussianChordReferenceKernelWeightedFiveTestL2_coeFn_ae t v i]
      with x hx
  rw [hx, abs_mul]
  calc
    |uniformSineFeatureCompactDensityExtension v x| *
        |initializationGaussianChordReferenceKernelFiveTestAction t t i x| ≤ ‖v‖ * 1 := by
      gcongr
      · exact abs_uniformSineFeatureCompactDensityExtension_le_norm v x
      · exact abs_initializationGaussianChordReferenceKernelFiveTestAction_le_one t t i x
    _ ≤ 1 := by simpa only [mul_one] using hv

/-- Uniform frozen/reference kernel closeness transfers with constant one to
the bilinear integral on two deterministic weighted reference images. -/
theorem abs_frozenHiddenTaylorKernelIntegral_weightedReference_sub_reference_le
    {n r : ℕ} (M : ℕ)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (t : ℕ) (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) (hv : ‖v‖ ≤ 1)
    (i j : Fin 5) {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    (happrox : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      |outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e x y -
        initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t x y| ≤ epsilon) :
    |(∫ x, ∫ y, outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e x y *
          initializationGaussianChordReferenceKernelWeightedFiveTestL2 t v i x *
          initializationGaussianChordReferenceKernelWeightedFiveTestL2 t v j y
        ∂normalizedIntervalMeasure ∂normalizedIntervalMeasure) -
      ∫ x, ∫ y, initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t x y *
          initializationGaussianChordReferenceKernelWeightedFiveTestL2 t v i x *
          initializationGaussianChordReferenceKernelWeightedFiveTestL2 t v j y
        ∂normalizedIntervalMeasure ∂normalizedIntervalMeasure| ≤ epsilon := by
  let fi := initializationGaussianChordReferenceKernelWeightedFiveTestL2 t v i
  let fj := initializationGaussianChordReferenceKernelWeightedFiveTestL2 t v j
  have hfrozen : Integrable (fun p : ℝ × ℝ ↦
      outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e p.1 p.2 *
        fi p.1 * fj p.2) (normalizedIntervalMeasure.prod normalizedIntervalMeasure) :=
    integrable_boundedKernel_mul_l2_prod _
      (measurable_outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel_source M e)
      (fun x y ↦ by
        rw [abs_of_nonneg
          (outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel_nonneg M e x y)]
        exact (outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel_le_half M e x y).trans
          (by norm_num)) fi fj
  have href : Integrable (fun p : ℝ × ℝ ↦
      initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t p.1 p.2 *
        fi p.1 * fj p.2) (normalizedIntervalMeasure.prod normalizedIntervalMeasure) :=
    integrable_boundedKernel_mul_l2_prod _
      (measurable_initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t)
      (fun x y ↦ by
        rw [abs_of_nonneg
          (initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_nonneg t t x y)]
        exact (initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_le_half t t x y).trans
          (by norm_num)) fi fj
  change |(∫ x, ∫ y,
      outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e x y * fi x * fj y
        ∂normalizedIntervalMeasure ∂normalizedIntervalMeasure) -
    ∫ x, ∫ y,
      initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t x y * fi x * fj y
        ∂normalizedIntervalMeasure ∂normalizedIntervalMeasure| ≤ epsilon
  rw [← integral_prod _ hfrozen, ← integral_prod _ href, ← integral_sub hfrozen href]
  rw [← Real.norm_eq_abs]
  calc
    ‖∫ p : ℝ × ℝ,
        outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e p.1 p.2 *
              fi p.1 * fj p.2 -
            initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t p.1 p.2 *
              fi p.1 * fj p.2
        ∂normalizedIntervalMeasure.prod normalizedIntervalMeasure‖ ≤
        epsilon * (normalizedIntervalMeasure.prod normalizedIntervalMeasure).real Set.univ :=
      norm_integral_le_of_norm_le_const (by
        have hIcc : ∀ᵐ x ∂normalizedIntervalMeasure, x ∈ Set.Icc (-1 : ℝ) 1 := by
          rw [normalizedIntervalMeasure]
          exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc)
            (1 / 2 : ENNReal)
        have hfi := ae_referenceWeightedFiveTest_abs_le_one t v hv i
        have hfj := ae_referenceWeightedFiveTest_abs_le_one t v hv j
        refine (Measure.ae_prod_iff_ae_ae (p := fun p : ℝ × ℝ ↦
          ‖outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e p.1 p.2 *
                fi p.1 * fj p.2 -
              initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t p.1 p.2 *
                fi p.1 * fj p.2‖ ≤ epsilon) ?_).2 ?_
        · exact measurableSet_le
            (((measurable_outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel_source M e
                |>.mul ((Lp.stronglyMeasurable fi).measurable.comp measurable_fst))
                |>.mul ((Lp.stronglyMeasurable fj).measurable.comp measurable_snd))
              |>.sub
                ((measurable_initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t
                    |>.mul ((Lp.stronglyMeasurable fi).measurable.comp measurable_fst))
                  |>.mul ((Lp.stronglyMeasurable fj).measurable.comp measurable_snd))
              |>.norm) measurable_const
        · filter_upwards [hIcc, hfi] with x hx hfix
          filter_upwards [hIcc, hfj] with y hy hfjy
          rw [Real.norm_eq_abs, show
            outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e x y * fi x * fj y -
                initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t x y *
                  fi x * fj y =
              (outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e x y -
                initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t x y) *
                  fi x * fj y by ring]
          simp only [abs_mul]
          calc
            |outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e x y -
                initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t x y| *
                |fi x| * |fj y| ≤ epsilon * 1 * 1 := by
              gcongr
              exact happrox x hx y hy
            _ = epsilon := by ring)
    _ = epsilon := by simp [Measure.real]

end

end MMNNTrain
