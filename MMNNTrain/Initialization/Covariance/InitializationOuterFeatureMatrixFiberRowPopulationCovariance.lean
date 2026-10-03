import MMNNTrain.Model.MathematicalAdapters.ConditionalPhaseProduct
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixReassembly
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightRowParametricGaussianPhase

/-!
The exact one-row covariance on a fixed common-environment fiber.

Only one outer phase/weight pair is averaged.  The common environment remains
fixed, so this is the covariance formula needed before an environment tail can
be proved; it is not the unconditional population covariance.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The hidden coordinate determined by a fixed common environment. -/
def outerFeatureMatrixFiberHiddenCoordinate {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (i : Fin r) (x : ℝ) : ℝ :=
  e ⟨.hiddenBias i, by
    simp [initializationOuterFeatureCoordinates, initializationOuterBiasCoordinates,
      initializationOuterWeightCoordinates]⟩ +
    ∑ j, e ⟨.hiddenWeight i j, by
      simp [initializationOuterFeatureCoordinates, initializationOuterBiasCoordinates,
        initializationOuterWeightCoordinates]⟩ *
      Real.sin
        (e ⟨.innerFrequency j, by
          simp [initializationOuterFeatureCoordinates, initializationOuterBiasCoordinates,
            initializationOuterWeightCoordinates]⟩ * x +
          e ⟨.innerPhase j, by
            simp [initializationOuterFeatureCoordinates, initializationOuterBiasCoordinates,
              initializationOuterWeightCoordinates]⟩)

/-- The reassembled row offset is the outer-weight linear functional of the
fixed-environment hidden coordinates. -/
theorem outerFeatureMatrixRowPhaseOffset_eq_sum_fiberHiddenCoordinate
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (k : Fin n) (w : Fin r → ℝ) (x : ℝ) :
    outerFeatureMatrixRowPhaseOffset e k w x =
      ∑ i, w i * outerFeatureMatrixFiberHiddenCoordinate e i x := by
  rfl

/-- Fixed-environment hidden coordinates are measurable in the common
environment. -/
theorem measurable_outerFeatureMatrixFiberHiddenCoordinate
    {n r : ℕ} (i : Fin r) (x : ℝ) :
    Measurable (fun e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ ↦
      outerFeatureMatrixFiberHiddenCoordinate e i x) := by
  unfold outerFeatureMatrixFiberHiddenCoordinate
  fun_prop

/-- Averaging one complete outer row on a fixed common-environment fiber gives
the exact Gaussian hidden-chord covariance factor. -/
theorem outerFeatureMatrixFiberRow_sine_covariance_eq_gaussian
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (k : Fin n) (x y : ℝ) :
    (∫ p, Real.sin (p.1 + outerFeatureMatrixRowPhaseOffset e k p.2 x) *
      Real.sin (p.1 + outerFeatureMatrixRowPhaseOffset e k p.2 y)
      ∂((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k))) =
      Real.exp (-((outerWeightVariance r : ℝ) * ∑ i,
        (outerFeatureMatrixFiberHiddenCoordinate e i x -
          outerFeatureMatrixFiberHiddenCoordinate e i y) ^ 2 / 2)) / 2 := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let ν : Measure (Fin r → ℝ) := μ.map (initializationOuterWeightRowVector n r k)
  let a : Fin r → ℝ := fun i =>
    outerFeatureMatrixFiberHiddenCoordinate e i x -
      outerFeatureMatrixFiberHiddenCoordinate e i y
  let L : (InitializationCoordinate n r → ℝ) → ℝ := fun z =>
    ∑ i, a i * z (.outerWeight k i)
  let f : ℝ × (Fin r → ℝ) → ℝ := fun p =>
    Real.sin (p.1 + outerFeatureMatrixRowPhaseOffset e k p.2 x) *
      Real.sin (p.1 + outerFeatureMatrixRowPhaseOffset e k p.2 y)
  have hν : IsProbabilityMeasure ν := by
    dsimp [ν]
    exact Measure.isProbabilityMeasure_map
      (measurable_initializationOuterWeightRowVector n r k).aemeasurable
  let _ : IsProbabilityMeasure ν := hν
  have hoffset (t : ℝ) : Measurable (fun w : Fin r → ℝ =>
      outerFeatureMatrixRowPhaseOffset e k w t) := by
    change Measurable (fun w : Fin r → ℝ =>
      ∑ i, w i * outerFeatureMatrixFiberHiddenCoordinate e i t)
    apply Finset.measurable_sum
    intro i _
    exact (measurable_pi_apply i).mul measurable_const
  have hLmeas : Measurable L := by
    dsimp [L]
    apply Finset.measurable_sum
    intro i _
    exact measurable_const.mul
      (measurable_pi_apply (.outerWeight k i : InitializationCoordinate n r))
  have hcosMeas : Measurable (fun u : ℝ => Real.cos u / 2) := by
    fun_prop
  have hlinmeas : Measurable (fun w : Fin r → ℝ => ∑ i, a i * w i) := by
    apply Finset.measurable_sum
    intro i _
    exact measurable_const.mul (measurable_pi_apply i)
  have hf : Measurable f := by
    dsimp [f]
    fun_prop
  rw [show ((initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r k)) = fullPeriodUniformMeasure.prod ν by
      change μ.map (initializationOuterFeatureRowPair n r k) =
        fullPeriodUniformMeasure.prod ν
      exact (initialization_outerFeatureRowPair_hasLaw n r k).map_eq]
  change (∫ p, f p ∂fullPeriodUniformMeasure.prod ν) = _
  calc
    (∫ p, f p ∂fullPeriodUniformMeasure.prod ν) =
        ∫ q, f q.swap ∂ν.prod fullPeriodUniformMeasure := by
          exact (integral_prod_swap f).symm
    _ = ∫ w, Real.cos
        (outerFeatureMatrixRowPhaseOffset e k w x -
          outerFeatureMatrixRowPhaseOffset e k w y) / 2 ∂ν := by
          simpa [f, Prod.swap, add_comm] using
            integral_sin_add_mul_sin_add_prod_fullPeriodUniformMeasure ν
            (fun w => outerFeatureMatrixRowPhaseOffset e k w x)
            (fun w => outerFeatureMatrixRowPhaseOffset e k w y)
            (hoffset x) (hoffset y)
    _ = ∫ w, Real.cos (∑ i, a i * w i) / 2 ∂ν := by
          apply integral_congr_ae
          filter_upwards with w
          congr 2
          rw [outerFeatureMatrixRowPhaseOffset_eq_sum_fiberHiddenCoordinate,
            outerFeatureMatrixRowPhaseOffset_eq_sum_fiberHiddenCoordinate]
          dsimp [a]
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro i _
          ring
    _ = ∫ z, Real.cos (L z) / 2 ∂μ := by
          rw [show ν = μ.map (initializationOuterWeightRowVector n r k) by rfl]
          apply MeasureTheory.integral_map
          · exact (measurable_initializationOuterWeightRowVector n r k).aemeasurable
          · exact (hlinmeas.cos.div_const 2).aestronglyMeasurable
    _ = Real.exp (-((outerWeightVariance r : ℝ) * ∑ i, a i ^ 2 / 2)) / 2 := by
          have hGaussian := initialization_outerWeight_row_weighted_hasGaussianLaw n r k a
          have hmean := initialization_outerWeight_row_weighted_mean n r k a
          have hvariance := initialization_outerWeight_row_weighted_variance n r k a
          have hnonneg : 0 ≤ (outerWeightVariance r : ℝ) * ∑ i, a i ^ 2 := by
            apply mul_nonneg NNReal.zero_le_coe
            exact Finset.sum_nonneg fun i _ => sq_nonneg _
          calc
            (∫ z, Real.cos (L z) / 2 ∂μ) =
                ∫ u, Real.cos u / 2 ∂μ.map L := by
                  exact (MeasureTheory.integral_map hLmeas.aemeasurable
                    hcosMeas.aestronglyMeasurable).symm
            _ = ∫ u, Real.cos u / 2 ∂gaussianReal μ[L] Var[L; μ].toNNReal := by
                  rw [hGaussian.map_eq_gaussianReal]
            _ = Real.exp (-((outerWeightVariance r : ℝ) * ∑ i, a i ^ 2 / 2)) / 2 := by
                  change μ[L] = 0 at hmean
                  change Var[L; μ] = (outerWeightVariance r : ℝ) * ∑ i, a i ^ 2 at hvariance
                  rw [integral_div, hmean, hvariance]
                  have hcoe : ((((outerWeightVariance r : ℝ) * ∑ i, a i ^ 2).toNNReal :
                      NNReal) : ℝ) = (outerWeightVariance r : ℝ) * ∑ i, a i ^ 2 :=
                    Real.coe_toNNReal _ hnonneg
                  have hcos := integral_cos_mul_gaussianReal_zero
                    (((outerWeightVariance r : ℝ) * ∑ i, a i ^ 2).toNNReal) 1
                  have hcos' : (∫ u, Real.cos u ∂gaussianReal 0
                      ((outerWeightVariance r : ℝ) * ∑ i, a i ^ 2).toNNReal) =
                      Real.exp (-((((outerWeightVariance r : ℝ) * ∑ i, a i ^ 2).toNNReal :
                        NNReal) : ℝ) / 2) := by
                    convert hcos using 1 <;> ring
                  rw [hcos']
                  rw [hcoe]
                  congr 2
                  rw [← Finset.sum_div]
                  ring
    _ = Real.exp (-((outerWeightVariance r : ℝ) * ∑ i,
        (outerFeatureMatrixFiberHiddenCoordinate e i x -
          outerFeatureMatrixFiberHiddenCoordinate e i y) ^ 2 / 2)) / 2 := by
          rfl

end

end MMNNTrain
