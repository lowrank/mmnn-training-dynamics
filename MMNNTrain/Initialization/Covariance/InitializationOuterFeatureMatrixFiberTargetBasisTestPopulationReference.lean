import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberTargetBasisTestConditionalLaw
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberGaussianChordReference
import Mathlib.MeasureTheory.Integral.Prod

/-!
The deterministic Gaussian-chord population reference for the two bounded
target representatives.  Unlike the five-mode specialization, this file uses
only the representative's shared Borel envelope, so it applies to the actual
constant/centered-target pair selected by the manuscript.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

namespace RealTrigPolynomial

/-- The deterministic two-by-two Gaussian-chord population reference for the
bounded actual target-test Gram. -/
def initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
    (target : RealTrigPolynomial) (n r : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j ↦ ∫ x, ∫ y,
    initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y *
      target.centeredTargetL2BasisRepresentative i x *
        target.centeredTargetL2BasisRepresentative j y
      ∂normalizedIntervalMeasure ∂normalizedIntervalMeasure

/-- The actual Gaussian-chord kernel times two bounded target representatives
is integrable on the normalized source square. -/
theorem integrable_outerFeatureMatrixFiberGaussianChordKernel_targetBasisTestWeighted
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (i j : Fin 2) :
    Integrable (fun p : ℝ × ℝ ↦
      outerFeatureMatrixFiberGaussianChordKernel e p.1 p.2 *
        target.centeredTargetL2BasisRepresentative i p.1 *
          target.centeredTargetL2BasisRepresentative j p.2)
      (normalizedIntervalMeasure.prod normalizedIntervalMeasure) := by
  let C : ℝ := target.centeredTargetL2BasisRepresentativeEnvelope
  let _ : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  have hC : 0 ≤ C := target.centeredTargetL2BasisRepresentativeEnvelope_nonneg
  have hmeas : Measurable (fun p : ℝ × ℝ ↦
      outerFeatureMatrixFiberGaussianChordKernel e p.1 p.2 *
        target.centeredTargetL2BasisRepresentative i p.1 *
          target.centeredTargetL2BasisRepresentative j p.2) :=
    (measurable_outerFeatureMatrixFiberGaussianChordKernel_source e).mul
      ((target.measurable_centeredTargetL2BasisRepresentative i).comp measurable_fst) |>.mul
        ((target.measurable_centeredTargetL2BasisRepresentative j).comp measurable_snd)
  refine Integrable.of_bound hmeas.aestronglyMeasurable ((1 / 2 : ℝ) * C * C) ?_
  filter_upwards with p
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  rw [abs_of_nonneg (outerFeatureMatrixFiberGaussianChordKernel_nonneg e p.1 p.2)]
  have hleft : outerFeatureMatrixFiberGaussianChordKernel e p.1 p.2 *
      |target.centeredTargetL2BasisRepresentative i p.1| ≤ (1 / 2 : ℝ) * C := by
    exact mul_le_mul
      (outerFeatureMatrixFiberGaussianChordKernel_le_half e p.1 p.2)
      (target.abs_centeredTargetL2BasisRepresentative_le_envelope i p.1)
      (abs_nonneg _) (by norm_num)
  have hright : |target.centeredTargetL2BasisRepresentative j p.2| ≤ C :=
    target.abs_centeredTargetL2BasisRepresentative_le_envelope j p.2
  calc
    outerFeatureMatrixFiberGaussianChordKernel e p.1 p.2 *
        |target.centeredTargetL2BasisRepresentative i p.1| *
          |target.centeredTargetL2BasisRepresentative j p.2| ≤
        ((1 / 2 : ℝ) * C) * C :=
      mul_le_mul hleft hright
        (abs_nonneg _)
        (mul_nonneg (by norm_num) hC)
    _ = (1 / 2 : ℝ) * C * C := by ring

/-- The deterministic reference kernel times two bounded target
representatives is integrable on the normalized source square. -/
theorem integrable_referenceKernel_targetBasisTestWeighted
    (target : RealTrigPolynomial) (n r : ℕ) (i j : Fin 2) :
    Integrable (fun p : ℝ × ℝ ↦
      initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r p.1 p.2 *
        target.centeredTargetL2BasisRepresentative i p.1 *
          target.centeredTargetL2BasisRepresentative j p.2)
      (normalizedIntervalMeasure.prod normalizedIntervalMeasure) := by
  let C : ℝ := target.centeredTargetL2BasisRepresentativeEnvelope
  let _ : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  have hC : 0 ≤ C := target.centeredTargetL2BasisRepresentativeEnvelope_nonneg
  have hmeas : Measurable (fun p : ℝ × ℝ ↦
      initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r p.1 p.2 *
        target.centeredTargetL2BasisRepresentative i p.1 *
          target.centeredTargetL2BasisRepresentative j p.2) :=
    (measurable_initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r).mul
      ((target.measurable_centeredTargetL2BasisRepresentative i).comp measurable_fst) |>.mul
        ((target.measurable_centeredTargetL2BasisRepresentative j).comp measurable_snd)
  refine Integrable.of_bound hmeas.aestronglyMeasurable ((1 / 2 : ℝ) * C * C) ?_
  filter_upwards with p
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  rw [abs_of_nonneg
    (initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_nonneg n r p.1 p.2)]
  have hleft : initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r p.1 p.2 *
      |target.centeredTargetL2BasisRepresentative i p.1| ≤ (1 / 2 : ℝ) * C := by
    exact mul_le_mul
      (initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_le_half n r p.1 p.2)
      (target.abs_centeredTargetL2BasisRepresentative_le_envelope i p.1)
      (abs_nonneg _) (by norm_num)
  have hright : |target.centeredTargetL2BasisRepresentative j p.2| ≤ C :=
    target.abs_centeredTargetL2BasisRepresentative_le_envelope j p.2
  calc
    initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r p.1 p.2 *
        |target.centeredTargetL2BasisRepresentative i p.1| *
          |target.centeredTargetL2BasisRepresentative j p.2| ≤
        ((1 / 2 : ℝ) * C) * C :=
      mul_le_mul hleft hright
        (abs_nonneg _)
        (mul_nonneg (by norm_num) hC)
    _ = (1 / 2 : ℝ) * C * C := by ring

/-- A compactified source-square Gaussian-chord approximation controls one
actual target-test fiber mean entry by the squared representative envelope. -/
theorem abs_outerFeatureMatrixFiberTargetBasisTestMean_sub_gaussianChordReference_le
    {n r : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (i j : Fin 2) {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    (happrox : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      |outerFeatureMatrixFiberGaussianChordKernel e x y -
        initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y| ≤ epsilon) :
    |target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean e i j -
      initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r i j| ≤
      epsilon * target.centeredTargetL2BasisRepresentativeEnvelope *
        target.centeredTargetL2BasisRepresentativeEnvelope := by
  let C : ℝ := target.centeredTargetL2BasisRepresentativeEnvelope
  let D : ℝ := epsilon * C * C
  let _ : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  have hC : 0 ≤ C := target.centeredTargetL2BasisRepresentativeEnvelope_nonneg
  have hD : 0 ≤ D := by
    dsimp only [D]
    positivity
  have hIcc : ∀ᵐ x ∂normalizedIntervalMeasure, x ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [normalizedIntervalMeasure]
    exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) (1 / 2 : ENNReal)
  have hkernel :=
    integrable_outerFeatureMatrixFiberGaussianChordKernel_targetBasisTestWeighted e target i j
  have href :=
    integrable_referenceKernel_targetBasisTestWeighted target n r i j
  have hdouble :
      (∫ x, ∫ y,
        outerFeatureMatrixFiberGaussianChordKernel e x y *
          target.centeredTargetL2BasisRepresentative i x *
            target.centeredTargetL2BasisRepresentative j y
        ∂normalizedIntervalMeasure ∂normalizedIntervalMeasure) -
        ∫ x, ∫ y,
          initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y *
            target.centeredTargetL2BasisRepresentative i x *
              target.centeredTargetL2BasisRepresentative j y
          ∂normalizedIntervalMeasure ∂normalizedIntervalMeasure =
        ∫ x, ∫ y,
          (outerFeatureMatrixFiberGaussianChordKernel e x y -
            initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y) *
            target.centeredTargetL2BasisRepresentative i x *
              target.centeredTargetL2BasisRepresentative j y
          ∂normalizedIntervalMeasure ∂normalizedIntervalMeasure := by
    rw [← integral_integral_sub hkernel href]
    apply integral_congr_ae
    filter_upwards with x
    apply integral_congr_ae
    filter_upwards with y
    ring
  have herror :
      |∫ x, ∫ y,
        (outerFeatureMatrixFiberGaussianChordKernel e x y -
          initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y) *
          target.centeredTargetL2BasisRepresentative i x *
            target.centeredTargetL2BasisRepresentative j y
        ∂normalizedIntervalMeasure ∂normalizedIntervalMeasure| ≤ D := by
    rw [← Real.norm_eq_abs]
    calc
      ‖∫ x, ∫ y,
          (outerFeatureMatrixFiberGaussianChordKernel e x y -
            initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y) *
            target.centeredTargetL2BasisRepresentative i x *
              target.centeredTargetL2BasisRepresentative j y
          ∂normalizedIntervalMeasure ∂normalizedIntervalMeasure‖ ≤
          ∫ _x, D ∂normalizedIntervalMeasure := by
            apply norm_integral_le_of_norm_le (integrable_const_normalizedIntervalMeasure D)
            filter_upwards [hIcc] with x hx
            calc
              ‖∫ y,
                  (outerFeatureMatrixFiberGaussianChordKernel e x y -
                    initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y) *
                    target.centeredTargetL2BasisRepresentative i x *
                      target.centeredTargetL2BasisRepresentative j y
                  ∂normalizedIntervalMeasure‖ ≤
                  ∫ _y, D ∂normalizedIntervalMeasure := by
                    apply norm_integral_le_of_norm_le
                      (integrable_const_normalizedIntervalMeasure D)
                    filter_upwards [hIcc] with y hy
                    rw [Real.norm_eq_abs, abs_mul, abs_mul]
                    have hleft :
                        |outerFeatureMatrixFiberGaussianChordKernel e x y -
                          initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel
                            n r x y| *
                          |target.centeredTargetL2BasisRepresentative i x| ≤ epsilon * C := by
                      exact mul_le_mul (happrox x hx y hy)
                        (target.abs_centeredTargetL2BasisRepresentative_le_envelope i x)
                        (abs_nonneg _) hepsilon
                    exact mul_le_mul hleft
                      (target.abs_centeredTargetL2BasisRepresentative_le_envelope j y)
                      (abs_nonneg _)
                      (mul_nonneg hepsilon hC)
              _ = D := by
                rw [integral_const]
                rw [show normalizedIntervalMeasure.real Set.univ = 1 by
                  rw [Measure.real, normalizedIntervalMeasure_univ]
                  norm_num]
                ring
      _ = D := by
        rw [integral_const]
        rw [show normalizedIntervalMeasure.real Set.univ = 1 by
          rw [Measure.real, normalizedIntervalMeasure_univ]
          norm_num]
        ring
  rw [outerFeatureMatrixFiberTargetBasisTestGramEntryMean_eq_gaussianChord hn e target i j]
  change |(∫ x, ∫ y,
      outerFeatureMatrixFiberGaussianChordKernel e x y *
        target.centeredTargetL2BasisRepresentative i x *
          target.centeredTargetL2BasisRepresentative j y
      ∂normalizedIntervalMeasure ∂normalizedIntervalMeasure) -
        ∫ x, ∫ y,
          initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y *
            target.centeredTargetL2BasisRepresentative i x *
              target.centeredTargetL2BasisRepresentative j y
          ∂normalizedIntervalMeasure ∂normalizedIntervalMeasure| ≤ D
  rw [hdouble]
  exact herror

/-- The deterministic target-basis reference is the initialization-law mean
of the random exact fiber-mean matrix. -/
theorem populationReference_apply_eq_integral_mean
    {n r : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial) (i j : Fin 2) :
    initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r i j =
      ∫ z, target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean
        (outerFeatureMatrixEnvironmentTuple n r z) i j
        ∂(initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let ν : Measure ℝ := normalizedIntervalMeasure
  let E := outerFeatureMatrixEnvironmentTuple n r
  let C : ℝ := target.centeredTargetL2BasisRepresentativeEnvelope
  let F : (InitializationCoordinate n r → ℝ) → ℝ × ℝ → ℝ := fun z p ↦
    outerFeatureMatrixFiberGaussianChordKernel (E z) p.1 p.2 *
      target.centeredTargetL2BasisRepresentative i p.1 *
        target.centeredTargetL2BasisRepresentative j p.2
  let _ : IsFiniteMeasure μ := by
    dsimp [μ]
    infer_instance
  let _ : IsFiniteMeasure ν := ⟨by
    dsimp [ν]
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  have hC : 0 ≤ C := target.centeredTargetL2BasisRepresentativeEnvelope_nonneg
  have hmeas : Measurable F.uncurry := by
    change Measurable (fun q : (InitializationCoordinate n r → ℝ) × (ℝ × ℝ) ↦
      outerFeatureMatrixFiberGaussianChordKernel (E q.1) q.2.1 q.2.2 *
        target.centeredTargetL2BasisRepresentative i q.2.1 *
          target.centeredTargetL2BasisRepresentative j q.2.2)
    have hkernel : Measurable (fun q : (InitializationCoordinate n r → ℝ) × (ℝ × ℝ) ↦
        outerFeatureMatrixFiberGaussianChordKernel (E q.1) q.2.1 q.2.2) := by
      dsimp only [E]
      unfold outerFeatureMatrixFiberGaussianChordKernel
        outerFeatureMatrixFiberHiddenCoordinateChord
        outerFeatureMatrixFiberHiddenCoordinate
        outerFeatureMatrixEnvironmentTuple
      fun_prop
    exact (hkernel.mul
      ((target.measurable_centeredTargetL2BasisRepresentative i).comp
        (measurable_fst.comp measurable_snd))).mul
      ((target.measurable_centeredTargetL2BasisRepresentative j).comp
        (measurable_snd.comp measurable_snd))
  have hintegrable : Integrable F.uncurry (μ.prod (ν.prod ν)) := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable ((1 / 2 : ℝ) * C * C) ?_
    filter_upwards with q
    change |outerFeatureMatrixFiberGaussianChordKernel (E q.1) q.2.1 q.2.2 *
      target.centeredTargetL2BasisRepresentative i q.2.1 *
        target.centeredTargetL2BasisRepresentative j q.2.2| ≤ (1 / 2 : ℝ) * C * C
    rw [abs_mul, abs_mul]
    rw [abs_of_nonneg (outerFeatureMatrixFiberGaussianChordKernel_nonneg
      (E q.1) q.2.1 q.2.2)]
    have hleft : outerFeatureMatrixFiberGaussianChordKernel (E q.1) q.2.1 q.2.2 *
        |target.centeredTargetL2BasisRepresentative i q.2.1| ≤ (1 / 2 : ℝ) * C := by
      exact mul_le_mul
        (outerFeatureMatrixFiberGaussianChordKernel_le_half (E q.1) q.2.1 q.2.2)
        (target.abs_centeredTargetL2BasisRepresentative_le_envelope i q.2.1)
        (abs_nonneg _) (by norm_num)
    exact mul_le_mul hleft
      (target.abs_centeredTargetL2BasisRepresentative_le_envelope j q.2.2)
      (abs_nonneg _)
      (mul_nonneg (by norm_num) hC)
  unfold initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
  symm
  calc
    ∫ z, target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean (E z) i j ∂μ =
        ∫ z, ∫ p, F z p ∂ν.prod ν ∂μ := by
      apply integral_congr_ae
      filter_upwards with z
      rw [outerFeatureMatrixFiberTargetBasisTestGramEntryMean_eq_gaussianChord hn (E z)
        target i j]
      exact (integral_prod _
        (integrable_outerFeatureMatrixFiberGaussianChordKernel_targetBasisTestWeighted
          (E z) target i j)).symm
    _ = ∫ p, ∫ z, F z p ∂μ ∂ν.prod ν :=
      integral_integral_swap hintegrable
    _ = ∫ p,
        initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r p.1 p.2 *
            target.centeredTargetL2BasisRepresentative i p.1 *
            target.centeredTargetL2BasisRepresentative j p.2 ∂ν.prod ν := by
      congr 1
      funext p
      change (∫ z, outerFeatureMatrixFiberGaussianChordKernel (E z) p.1 p.2 *
        target.centeredTargetL2BasisRepresentative i p.1 *
          target.centeredTargetL2BasisRepresentative j p.2 ∂μ) = _
      calc
        ∫ z, outerFeatureMatrixFiberGaussianChordKernel (E z) p.1 p.2 *
            target.centeredTargetL2BasisRepresentative i p.1 *
              target.centeredTargetL2BasisRepresentative j p.2 ∂μ =
            ∫ z, outerFeatureMatrixFiberGaussianChordKernel (E z) p.1 p.2 *
              (target.centeredTargetL2BasisRepresentative i p.1 *
                target.centeredTargetL2BasisRepresentative j p.2) ∂μ := by
              congr 1
              funext z
              ring
        _ = (∫ z, outerFeatureMatrixFiberGaussianChordKernel (E z) p.1 p.2 ∂μ) *
            (target.centeredTargetL2BasisRepresentative i p.1 *
              target.centeredTargetL2BasisRepresentative j p.2) := by
              rw [integral_mul_const]
        _ = initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r p.1 p.2 *
            target.centeredTargetL2BasisRepresentative i p.1 *
              target.centeredTargetL2BasisRepresentative j p.2 := by
              unfold initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel
              ring
    _ = ∫ x, ∫ y,
        initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y *
          target.centeredTargetL2BasisRepresentative i x *
            target.centeredTargetL2BasisRepresentative j y
        ∂normalizedIntervalMeasure ∂normalizedIntervalMeasure := by
      exact integral_prod _
        (integrable_referenceKernel_targetBasisTestWeighted target n r i j)

end RealTrigPolynomial

end

end MMNNTrain
