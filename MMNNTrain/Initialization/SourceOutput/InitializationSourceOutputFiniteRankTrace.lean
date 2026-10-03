import MMNNTrain.Initialization.SourceOutput.InitializationSourceOutputContraction
import MMNNTrain.Initialization.SourceOutput.InitializationSourceAmplitudeGaussianCovariance
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
Finite-rank trace bookkeeping for the standardized source-output map.

The source map has one normalized outer feature per output coordinate.  The
sum of the squared norms of these images is at most one, which is the trace
input for the planned conditional Gaussian norm tail.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The squared Hilbert--Schmidt mass of the standardized source-output map
is at most one.  This uses only the existing pointwise outer-feature
contraction and is uniform in the frozen non-amplitude environment. -/
theorem sum_norm_sq_sourceInitialAmplitudeOutput_basisFun_le_one
    {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r) :
    ∑ k : Fin n,
      ‖sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e
        (EuclideanSpace.basisFun (Fin n) ℝ k)‖ ^ 2 ≤ 1 := by
  let fixed := (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
  let parameters := (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2
  have hn_real : (0 : ℝ) < n := by
    exact_mod_cast Nat.pos_of_ne_zero hn
  have hscale : ‖(Real.sqrt (n : ℝ))⁻¹‖ ^ 2 = (n : ℝ)⁻¹ := by
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.2 hn_real)),
      inv_pow, Real.sq_sqrt hn_real.le]
  calc
    ∑ k : Fin n,
        ‖sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e
          (EuclideanSpace.basisFun (Fin n) ℝ k)‖ ^ 2 =
        ∑ k : Fin n, (n : ℝ)⁻¹ * ‖outerFeatureL2 fixed parameters k‖ ^ 2 := by
          apply Finset.sum_congr rfl
          intro k _
          rw [sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap_basisFun,
            norm_smul, mul_pow, hscale]
    _ ≤ ∑ _k : Fin n, (n : ℝ)⁻¹ * 1 := by
      apply Finset.sum_le_sum
      intro k _
      have hsq : ‖outerFeatureL2 fixed parameters k‖ ^ 2 ≤ 1 := by
        simpa using
          ((sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr
            (norm_outerFeatureL2_le_one fixed parameters k))
      exact mul_le_mul_of_nonneg_left
        hsq (by positivity)
    _ = 1 := by
      simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp

/-- After the exact output-amplitude variance scaling, the source-output
Gram trace is at most `1 / 3`. -/
theorem sum_norm_sq_scaled_sourceInitialAmplitudeOutput_basisFun_le_one_third
    {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r) :
    ∑ k : Fin n,
      ‖Real.sqrt (1 / 3 : ℝ) •
        sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e
          (EuclideanSpace.basisFun (Fin n) ℝ k)‖ ^ 2 ≤ 1 / 3 := by
  have hsum := sum_norm_sq_sourceInitialAmplitudeOutput_basisFun_le_one hn e
  have hscale : ‖Real.sqrt (1 / 3 : ℝ)‖ ^ 2 = (1 / 3 : ℝ) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt]
    norm_num
  calc
    ∑ k : Fin n,
        ‖Real.sqrt (1 / 3 : ℝ) •
          sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e
            (EuclideanSpace.basisFun (Fin n) ℝ k)‖ ^ 2 =
        ∑ k : Fin n, (1 / 3 : ℝ) *
          ‖sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e
            (EuclideanSpace.basisFun (Fin n) ℝ k)‖ ^ 2 := by
          apply Finset.sum_congr rfl
          intro k _
          rw [norm_smul, mul_pow, hscale]
    _ = (1 / 3 : ℝ) * ∑ k : Fin n,
        ‖sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e
          (EuclideanSpace.basisFun (Fin n) ℝ k)‖ ^ 2 := by
      rw [Finset.mul_sum]
    _ ≤ (1 / 3 : ℝ) * 1 := by
      exact mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = 1 / 3 := by ring

/-- The trace of the finite-range source-output Gram operator is the sum of
the squared images of the Euclidean input basis. -/
theorem trace_sourceInitialAmplitudeOutputRange_gram_eq_sum_norm_sq_basisFun
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) :
    let T := sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e
    LinearMap.trace ℝ T.range
      (T.rangeRestrict.toLinearMap ∘ₗ
        (ContinuousLinearMap.adjoint T.rangeRestrict).toLinearMap) =
      ∑ k : Fin n, ‖T (EuclideanSpace.basisFun (Fin n) ℝ k)‖ ^ 2 := by
  let T := sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e
  calc
    LinearMap.trace ℝ T.range
        (T.rangeRestrict.toLinearMap ∘ₗ
          (ContinuousLinearMap.adjoint T.rangeRestrict).toLinearMap) =
        LinearMap.trace ℝ (InitialAmplitudeEuclideanSpace n)
          ((ContinuousLinearMap.adjoint T.rangeRestrict).toLinearMap ∘ₗ
            T.rangeRestrict.toLinearMap) := by
              symm
              exact LinearMap.trace_comp_comm'
                T.rangeRestrict.toLinearMap
                (ContinuousLinearMap.adjoint T.rangeRestrict).toLinearMap
    _ = ∑ k : Fin n,
        inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ k)
          ((ContinuousLinearMap.adjoint T.rangeRestrict)
            (T.rangeRestrict (EuclideanSpace.basisFun (Fin n) ℝ k))) := by
      change LinearMap.trace ℝ (InitialAmplitudeEuclideanSpace n)
          ((ContinuousLinearMap.adjoint T.rangeRestrict).toLinearMap ∘ₗ
            T.rangeRestrict.toLinearMap) =
        ∑ k : Fin n, inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ k)
          ((ContinuousLinearMap.adjoint T.rangeRestrict).toLinearMap
            (T.rangeRestrict.toLinearMap (EuclideanSpace.basisFun (Fin n) ℝ k)))
      simpa only [LinearMap.comp_apply] using
        (LinearMap.trace_eq_sum_inner
          ((ContinuousLinearMap.adjoint T.rangeRestrict).toLinearMap ∘ₗ
            T.rangeRestrict.toLinearMap)
          (EuclideanSpace.basisFun (Fin n) ℝ))
    _ = ∑ k : Fin n, ‖T (EuclideanSpace.basisFun (Fin n) ℝ k)‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro k _
      rw [ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
      rfl

/-- The exact covariance scaling turns the finite-range source-output Gram
trace into a uniform `1 / 3` bound. -/
theorem trace_scaled_sourceInitialAmplitudeOutputRange_gram_le_one_third
    {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r) :
    let T := sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e
    LinearMap.trace ℝ T.range
      ((Real.sqrt (1 / 3 : ℝ) • T.rangeRestrict).toLinearMap ∘ₗ
        (ContinuousLinearMap.adjoint
          (Real.sqrt (1 / 3 : ℝ) • T.rangeRestrict)).toLinearMap) ≤ 1 / 3 := by
  let T := sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e
  have hsum := sum_norm_sq_scaled_sourceInitialAmplitudeOutput_basisFun_le_one_third hn e
  change LinearMap.trace ℝ T.range
      ((Real.sqrt (1 / 3 : ℝ) • T.rangeRestrict).toLinearMap ∘ₗ
        (ContinuousLinearMap.adjoint
          (Real.sqrt (1 / 3 : ℝ) • T.rangeRestrict)).toLinearMap) ≤ 1 / 3
  -- The following equality is the standard scalar-adjoint normalization.
  have hscaled :
      LinearMap.trace ℝ T.range
        ((Real.sqrt (1 / 3 : ℝ) • T.rangeRestrict).toLinearMap ∘ₗ
          (ContinuousLinearMap.adjoint
            (Real.sqrt (1 / 3 : ℝ) • T.rangeRestrict)).toLinearMap) =
        ∑ k : Fin n,
          ‖Real.sqrt (1 / 3 : ℝ) • T
            (EuclideanSpace.basisFun (Fin n) ℝ k)‖ ^ 2 := by
    calc
      LinearMap.trace ℝ T.range
          ((Real.sqrt (1 / 3 : ℝ) • T.rangeRestrict).toLinearMap ∘ₗ
            (ContinuousLinearMap.adjoint
              (Real.sqrt (1 / 3 : ℝ) • T.rangeRestrict)).toLinearMap) =
          LinearMap.trace ℝ (InitialAmplitudeEuclideanSpace n)
            ((ContinuousLinearMap.adjoint
              (Real.sqrt (1 / 3 : ℝ) • T.rangeRestrict)).toLinearMap ∘ₗ
              (Real.sqrt (1 / 3 : ℝ) • T.rangeRestrict).toLinearMap) := by
                symm
                exact LinearMap.trace_comp_comm'
                  (Real.sqrt (1 / 3 : ℝ) • T.rangeRestrict).toLinearMap
                  (ContinuousLinearMap.adjoint
                    (Real.sqrt (1 / 3 : ℝ) • T.rangeRestrict)).toLinearMap
      _ = ∑ k : Fin n,
          inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ k)
            ((Real.sqrt (1 / 3 : ℝ) • T.rangeRestrict).adjoint
              ((Real.sqrt (1 / 3 : ℝ) • T.rangeRestrict)
                (EuclideanSpace.basisFun (Fin n) ℝ k))) := by
        change LinearMap.trace ℝ (InitialAmplitudeEuclideanSpace n)
            ((ContinuousLinearMap.adjoint
              (Real.sqrt (1 / 3 : ℝ) • T.rangeRestrict)).toLinearMap ∘ₗ
                (Real.sqrt (1 / 3 : ℝ) • T.rangeRestrict).toLinearMap) =
          ∑ k : Fin n, inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ k)
            ((ContinuousLinearMap.adjoint
              (Real.sqrt (1 / 3 : ℝ) • T.rangeRestrict)).toLinearMap
              ((Real.sqrt (1 / 3 : ℝ) • T.rangeRestrict).toLinearMap
                (EuclideanSpace.basisFun (Fin n) ℝ k)))
        simpa only [LinearMap.comp_apply] using
          (LinearMap.trace_eq_sum_inner
            ((ContinuousLinearMap.adjoint
              (Real.sqrt (1 / 3 : ℝ) • T.rangeRestrict)).toLinearMap ∘ₗ
                (Real.sqrt (1 / 3 : ℝ) • T.rangeRestrict).toLinearMap)
            (EuclideanSpace.basisFun (Fin n) ℝ))
      _ = ∑ k : Fin n,
          ‖Real.sqrt (1 / 3 : ℝ) • T
            (EuclideanSpace.basisFun (Fin n) ℝ k)‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro k _
        rw [ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
        rfl
  rw [hscaled]
  exact hsum

/-- With the non-amplitude environment frozen, the complete source-output
field is a Gaussian random variable in its finite-dimensional range. -/
theorem hasGaussianLaw_sourceInitialAmplitudeOutputRange
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) :
    let T := sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e
    letI : MeasurableSpace T.range := borel T.range
    letI : BorelSpace T.range := ⟨rfl⟩
    HasGaussianLaw
      (fun z ↦ T.rangeRestrict
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z))
      (initializationProbabilitySpace n r) := by
  let T := sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e
  let _ : MeasurableSpace T.range := borel T.range
  let _ : BorelSpace T.range := ⟨rfl⟩
  exact (initialization_standardizedOutputAmplitudeEuclideanVector_hasGaussianLaw n r).map_fun
    T.rangeRestrict

/-- The finite-range source output has covariance one third of its literal
Gram operator.  The range formulation avoids postulating measurable Gaussian
structure on the ambient normalized `L²` space. -/
theorem covariance_sourceInitialAmplitudeOutputRange
    {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (a b :
      (sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e).range) :
    let T := sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e
    letI : MeasurableSpace T.range := borel T.range
    letI : BorelSpace T.range := ⟨rfl⟩
    cov[fun z ↦ inner ℝ a
          (T.rangeRestrict (initializationStandardizedOutputAmplitudeEuclideanVector n r z)),
      fun z ↦ inner ℝ b
          (T.rangeRestrict (initializationStandardizedOutputAmplitudeEuclideanVector n r z));
      initializationProbabilitySpace n r] =
      (1 / 3 : ℝ) * inner ℝ a
        (T.rangeRestrict (ContinuousLinearMap.adjoint T.rangeRestrict b)) := by
  let T := sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e
  let _ : MeasurableSpace T.range := borel T.range
  let _ : BorelSpace T.range := ⟨rfl⟩
  exact covariance_initializationStandardizedOutputAmplitudeEuclidean_inner_comp hn
    T.rangeRestrict a b

end

end MMNNTrain
