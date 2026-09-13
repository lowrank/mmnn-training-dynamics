import MMNNTrain.FiniteFiveMinorAtlas
import MMNNTrain.InitializationSourceAmplitudePointChordPostcomposition

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real

noncomputable section

/-- Scaling a finite-dimensional linear map by `√(1/3)` turns its Gram operator
into the one-third covariance operator. -/
theorem inner_sqrtOneThird_smul_comp_adjoint_apply {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (L : E →L[ℝ] F) (a b : F) :
    inner ℝ a ((Real.sqrt (1 / 3 : ℝ) • L).toLinearMap
      ((Real.sqrt (1 / 3 : ℝ) • L).toLinearMap.adjoint b)) =
      (1 / 3 : ℝ) * inner ℝ a (L (L.adjoint b)) := by
  rw [ContinuousLinearMap.adjoint_toLinearMap]
  have hadjoint : ContinuousLinearMap.adjoint (Real.sqrt (1 / 3 : ℝ) • L) =
      Real.sqrt (1 / 3 : ℝ) • L.adjoint := by
    simp
  rw [hadjoint]
  change inner ℝ a (Real.sqrt (1 / 3 : ℝ) •
    L (Real.sqrt (1 / 3 : ℝ) • L.adjoint b)) = _
  rw [map_smul, inner_smul_right]
  rw [inner_smul_right]
  rw [← mul_assoc]
  rw [Real.mul_self_sqrt (by norm_num : 0 ≤ (1 / 3 : ℝ))]

/-- A finite diagonal adjoint-minor certificate for a standardized source
hidden-response section yields a norm small-ball estimate.  The certificate is
pure finite-dimensional algebra; this theorem does not claim it for a given
point/chord chart. -/
theorem measure_norm_le_of_sourceAmplitudeHiddenResponseSectionEuclidean_of_fiveAdjointCovarianceMinor_eq_diagonal
    {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (v : Lp ℝ 2 normalizedIntervalMeasure) (a : Fin 5 → EuclideanSpace ℝ (Fin r))
    (d : Fin 5 → ℝ) (ha_norm : ∀ i, ‖a i‖ ≤ 1)
    (hminor : fiveAdjointCovarianceMinor
      (Real.sqrt (1 / 3 : ℝ) •
        (sourceAmplitudeHiddenResponseSectionEuclideanPostcompose v).comp
          (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e)).toLinearMap a =
        Matrix.diagonal d)
    {σ u : ℝ} (hσ : 0 < σ) (hlower : ∀ i, σ ^ 2 ≤ d i) :
    (initializationProbabilitySpace n r)
      {z | ‖sourceAmplitudeHiddenResponseSectionEuclideanPostcompose v
        (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z))‖ ≤ u} ≤
      (ENNReal.ofReal ((√(2 * Real.pi) * σ)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5 := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin r) :=
    (sourceAmplitudeHiddenResponseSectionEuclideanPostcompose v).comp
      (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e)
  let H : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin r) :=
    (Real.sqrt (1 / 3 : ℝ) • L).toLinearMap
  have hGaussian : HasGaussianLaw
      (fun z ↦ sourceAmplitudeHiddenResponseSectionEuclideanPostcompose v
        (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)))
      (initializationProbabilitySpace n r) :=
    hasGaussianLaw_sourceAmplitudeHiddenResponseSectionEuclideanPostcompose e v
  have hcovariance : ∀ x y : EuclideanSpace ℝ (Fin r),
      cov[fun z ↦ inner ℝ x
            (sourceAmplitudeHiddenResponseSectionEuclideanPostcompose v
              (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
                (initializationStandardizedOutputAmplitudeEuclideanVector n r z))),
          fun z ↦ inner ℝ y
            (sourceAmplitudeHiddenResponseSectionEuclideanPostcompose v
              (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
                (initializationStandardizedOutputAmplitudeEuclideanVector n r z)));
          initializationProbabilitySpace n r] =
        inner ℝ x ((H ∘ₗ H.adjoint) y) := by
    intro x y
    rw [covariance_sourceAmplitudeHiddenResponseSectionEuclideanPostcompose_inner hn e v x y]
    change (1 / 3 : ℝ) * inner ℝ x (L (L.adjoint y)) =
      inner ℝ x ((Real.sqrt (1 / 3 : ℝ) • L).toLinearMap
        ((Real.sqrt (1 / 3 : ℝ) • L).toLinearMap.adjoint y))
    exact (inner_sqrtOneThird_smul_comp_adjoint_apply L x y).symm
  simpa [H] using
    measure_norm_le_of_gaussian_covariance_eq_gram_of_fiveAdjointCovarianceMinor_eq_diagonal
      hGaussian H hcovariance a d ha_norm (by simpa [H, L] using hminor) hσ hlower

end

end MMNNTrain
