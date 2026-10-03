import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberDirectTaylorActualRowComparison
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberRowSourceCoefficientBounded

/-!
The exact fixed-fiber population mean of the bounded target-basis test Gram.
It reuses the one-row Gaussian-chord identity and does not compare this mean
to a direct-Taylor or truncated mean.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

namespace RealTrigPolynomial

private theorem measurable_outerFeatureMatrixFiberRowTargetBasisTestCoefficient
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (i : Fin 2) (k : Fin n) :
    Measurable (fun p : ℝ × (Fin r → ℝ) ↦
      outerFeatureMatrixFiberRowTestCoefficient e k p
        (target.centeredTargetL2BasisRepresentative i)) := by
  let _ : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  have hphase : Measurable (fun q : (ℝ × (Fin r → ℝ)) × ℝ ↦
      q.1.1 + outerFeatureMatrixRowPhaseOffset e k q.1.2 q.2) := by
    apply Measurable.add measurable_fst.fst
    unfold outerFeatureMatrixRowPhaseOffset
    apply Finset.measurable_sum
    intro a _
    apply ((measurable_pi_apply a).comp measurable_fst.snd).mul
    apply Measurable.add measurable_const
    apply Finset.measurable_sum
    intro b _
    exact measurable_const.mul
      ((measurable_const.mul measurable_snd).add measurable_const).sin
  have hmeas : Measurable (fun q : (ℝ × (Fin r → ℝ)) × ℝ ↦
      Real.sin (q.1.1 + outerFeatureMatrixRowPhaseOffset e k q.1.2 q.2) *
        target.centeredTargetL2BasisRepresentative i q.2) := by
    exact hphase.sin.mul
      ((target.measurable_centeredTargetL2BasisRepresentative i).comp measurable_snd)
  unfold outerFeatureMatrixFiberRowTestCoefficient
  exact hmeas.stronglyMeasurable.integral_prod_right'.measurable

/-- Each bounded target-basis test summand is Borel on its complete outer row. -/
theorem measurable_outerFeatureMatrixFiberTargetBasisTestGramEntrySummand
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (i j : Fin 2) (k : Fin n) :
    Measurable (target.outerFeatureMatrixFiberTargetBasisTestGramEntrySummand e i j k) := by
  unfold outerFeatureMatrixFiberTargetBasisTestGramEntrySummand
  exact (measurable_const.mul
    (measurable_outerFeatureMatrixFiberRowTargetBasisTestCoefficient e target i k)).mul
      (measurable_const.mul
        (measurable_outerFeatureMatrixFiberRowTargetBasisTestCoefficient e target j k))

/-- The fixed-fiber product-row mean of the bounded target-basis test Gram. -/
def outerFeatureMatrixFiberTargetBasisTestGramEntryMean {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (i j : Fin 2) : ℝ :=
  ∫ rows, target.outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum e rows i j
    ∂outerFeatureMatrixFiberRowMeasure n r

/-- The bounded target-basis test mean is the fixed-environment
Gaussian-chord integral, with the width normalization cancelling exactly. -/
theorem outerFeatureMatrixFiberTargetBasisTestGramEntryMean_eq_gaussianChord
    {n r : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (i j : Fin 2) :
    target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean e i j =
      ∫ x, ∫ y, outerFeatureMatrixFiberGaussianChordKernel e x y *
        target.centeredTargetL2BasisRepresentative i x *
        target.centeredTargetL2BasisRepresentative j y ∂normalizedIntervalMeasure
        ∂normalizedIntervalMeasure := by
  let K : ℝ := ∫ x, ∫ y, outerFeatureMatrixFiberGaussianChordKernel e x y *
    target.centeredTargetL2BasisRepresentative i x *
    target.centeredTargetL2BasisRepresentative j y ∂normalizedIntervalMeasure
    ∂normalizedIntervalMeasure
  let μ : Fin n → Measure (ℝ × (Fin r → ℝ)) := fun k ↦
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (initializationOuterFeatureRowPair n r k)
  let _ : ∀ k, IsProbabilityMeasure (μ k) := fun k ↦ by
    dsimp [μ]
    exact Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsFiniteMeasure (Measure.pi μ) := by infer_instance
  have hnormalization : (n : ℝ) * (Real.sqrt (n : ℝ))⁻¹ ^ 2 = 1 := by
    rw [← abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    exact sourceNormalization_sq_eq_one n hn
  have hintegrable (k : Fin n) :
      Integrable (fun rows ↦
        target.outerFeatureMatrixFiberTargetBasisTestGramEntrySummand e i j k (rows k))
        (Measure.pi μ) := by
    let C : ℝ := target.centeredTargetL2BasisRepresentativeEnvelope
    let s : ℝ := (Real.sqrt (n : ℝ))⁻¹
    have hC : 0 ≤ C := target.centeredTargetL2BasisRepresentativeEnvelope_nonneg
    have hmeas := measurable_outerFeatureMatrixFiberTargetBasisTestGramEntrySummand
      e target i j k
    refine Integrable.of_bound (hmeas.comp (measurable_pi_apply k)).aestronglyMeasurable
      (|s| * C * (|s| * C)) ?_
    filter_upwards with rows
    have hleft : |s| * |outerFeatureMatrixFiberRowTestCoefficient e k (rows k)
        (target.centeredTargetL2BasisRepresentative i)| ≤ |s| * C := by
      exact mul_le_mul_of_nonneg_left
        (target.abs_outerFeatureMatrixFiberRowTargetBasisTestCoefficient_le_envelope e i k
          (rows k)) (abs_nonneg _)
    have hright : |s| * |outerFeatureMatrixFiberRowTestCoefficient e k (rows k)
        (target.centeredTargetL2BasisRepresentative j)| ≤ |s| * C := by
      exact mul_le_mul_of_nonneg_left
        (target.abs_outerFeatureMatrixFiberRowTargetBasisTestCoefficient_le_envelope e j k
          (rows k)) (abs_nonneg _)
    change |(s * outerFeatureMatrixFiberRowTestCoefficient e k (rows k)
      (target.centeredTargetL2BasisRepresentative i)) *
      (s * outerFeatureMatrixFiberRowTestCoefficient e k (rows k)
        (target.centeredTargetL2BasisRepresentative j))| ≤ _
    rw [abs_mul, abs_mul, abs_mul]
    exact mul_le_mul hleft hright (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (mul_nonneg (abs_nonneg _) hC)
  have hrow (k : Fin n) :
      (∫ rows, target.outerFeatureMatrixFiberTargetBasisTestGramEntrySummand e i j k (rows k)
        ∂Measure.pi μ) = (Real.sqrt (n : ℝ))⁻¹ ^ 2 * K := by
    have hmeas := measurable_outerFeatureMatrixFiberTargetBasisTestGramEntrySummand
      e target i j k
    calc
      (∫ rows, target.outerFeatureMatrixFiberTargetBasisTestGramEntrySummand e i j k (rows k)
        ∂Measure.pi μ) =
          ∫ p, target.outerFeatureMatrixFiberTargetBasisTestGramEntrySummand e i j k p ∂μ k :=
        integral_comp_eval (μ := μ) (i := k) hmeas.aestronglyMeasurable
      _ = (Real.sqrt (n : ℝ))⁻¹ ^ 2 *
          ∫ p, outerFeatureMatrixFiberRowTestCoefficient e k p
            (target.centeredTargetL2BasisRepresentative i) *
            outerFeatureMatrixFiberRowTestCoefficient e k p
              (target.centeredTargetL2BasisRepresentative j) ∂μ k := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with p
        unfold outerFeatureMatrixFiberTargetBasisTestGramEntrySummand
        ring
      _ = (Real.sqrt (n : ℝ))⁻¹ ^ 2 * K := by
        rw [show (∫ p, outerFeatureMatrixFiberRowTestCoefficient e k p
          (target.centeredTargetL2BasisRepresentative i) *
          outerFeatureMatrixFiberRowTestCoefficient e k p
            (target.centeredTargetL2BasisRepresentative j) ∂μ k) = K by
          change (∫ p, outerFeatureMatrixFiberRowTestCoefficient e k p
            (target.centeredTargetL2BasisRepresentative i) *
            outerFeatureMatrixFiberRowTestCoefficient e k p
              (target.centeredTargetL2BasisRepresentative j)
            ∂((initializationProbabilitySpace n r :
              Measure (InitializationCoordinate n r → ℝ)).map
                (initializationOuterFeatureRowPair n r k))) = K
          exact
            outerFeatureMatrixFiberRowTargetBasisRepresentativeCoefficient_mul_eq_gaussianChord
              target e i j k]
  change (∫ rows, ∑ k,
    target.outerFeatureMatrixFiberTargetBasisTestGramEntrySummand e i j k (rows k)
      ∂Measure.pi μ) = K
  rw [integral_finsetSum Finset.univ fun k _ ↦ hintegrable k]
  calc
    (∑ k, ∫ rows,
      target.outerFeatureMatrixFiberTargetBasisTestGramEntrySummand e i j k (rows k)
        ∂Measure.pi μ) = ∑ _k : Fin n, (Real.sqrt (n : ℝ))⁻¹ ^ 2 * K := by
          apply Finset.sum_congr rfl
          intro k _
          exact hrow k
    _ = (n : ℝ) * ((Real.sqrt (n : ℝ))⁻¹ ^ 2 * K) := by simp
    _ = K := by rw [← mul_assoc, hnormalization, one_mul]

end RealTrigPolynomial

end

end MMNNTrain
