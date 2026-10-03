import MMNNTrain.Model.Analysis.SourceEqualCellAverageL2Projection
import MMNNTrain.Initialization.Reference.InitializationStrictComplementHilbertSchmidtReduction
import MMNNTrain.Initialization.Compression.Spectral.InitializationRidgeEffectiveDimensionProjectionResidual
import MMNNTrain.Initialization.EntryKick.Reference.InitializationPostKickStrictReferenceCandidate

/-!
# Readable effective dimension from equal source cells

This is the operator/projection composition used in the manuscript's
readable-effective-dimension lemma.  Its only analytic input is an averaged
source-derivative energy bound for the literal normalized output features.
The theorem works directly at ridge `mu / 2`, retaining the manuscript's
factor `2` on the projection residual instead of passing through a separate
ridge-comparison estimate.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section

private instance readableEffectiveDimension_normalizedIntervalMeasure_isFinite :
    IsFiniteMeasure normalizedIntervalMeasure :=
  ⟨by rw [normalizedIntervalMeasure_univ]; norm_num⟩

/-- Equal source cells have the common width `2 / J`. -/
theorem sourceEqualCellEndpoint_sub_eq_two_div {J : ℕ} (hJ : 0 < J)
    (j : Fin J) :
    sourceEqualCellEndpoint J (j + 1) - sourceEqualCellEndpoint J j =
      2 / (J : ℝ) := by
  unfold sourceEqualCellEndpoint
  have hcast : (((j : ℕ) + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by norm_num
  rw [hcast]
  ring

/-- The equal half-open cells partition the normalized source integral.  The
closed-cell measure used by the local Poincare theorem differs only at null
endpoints. -/
theorem sum_integral_sourceEqualCellMeasure_eq
    {J : ℕ} (hJ : 0 < J) (g : ℝ → ℝ)
    (hg : Integrable g normalizedIntervalMeasure) :
    (∑ j : Fin J,
      ∫ x, g x ∂sourceCellMeasure (sourceEqualCellEndpoint J j)
        (sourceEqualCellEndpoint J (j + 1))) =
      ∫ x, g x ∂normalizedIntervalMeasure := by
  have hsplit := integral_iUnion_fintype
    (μ := normalizedIntervalMeasure) (f := g)
    (fun j : Fin J ↦ (measurableSet_Ioc : MeasurableSet (sourceEqualCell J j)))
    (pairwise_disjoint_sourceEqualCell hJ)
    (fun _ ↦ hg.integrableOn)
  change (∫ x in (⋃ j : Fin J, sourceEqualCell J j), g x
      ∂normalizedIntervalMeasure) = _ at hsplit
  rw [iUnion_sourceEqualCell hJ] at hsplit
  have hglobal :
      (∫ x in Ioc (-1 : ℝ) 1, g x ∂normalizedIntervalMeasure) =
        ∫ x, g x ∂normalizedIntervalMeasure := by
    change (∫ x, g x
        ∂normalizedIntervalMeasure.restrict (Ioc (-1 : ℝ) 1)) = _
    rw [normalizedIntervalMeasure_restrict_sourceIoc]
  haveI : NullSingletonClass normalizedIntervalMeasure := by
    refine ⟨fun x ↦ ?_⟩
    rw [normalizedIntervalMeasure, Measure.smul_apply]
    simp
  calc
    (∑ j : Fin J,
        ∫ x, g x ∂sourceCellMeasure (sourceEqualCellEndpoint J j)
          (sourceEqualCellEndpoint J (j + 1))) =
        ∑ j : Fin J,
          ∫ x, g x ∂normalizedIntervalMeasure.restrict (sourceEqualCell J j) := by
      apply Finset.sum_congr rfl
      intro j _
      unfold sourceCellMeasure sourceEqualCell
      rw [Measure.restrict_congr_set Ioc_ae_eq_Icc]
    _ = ∫ x in Ioc (-1 : ℝ) 1, g x ∂normalizedIntervalMeasure := hsplit.symm
    _ = ∫ x, g x ∂normalizedIntervalMeasure := hglobal

/-- The cell-average projector leaves at most `h² / 6` times the global
derivative energy, with `h = 2 / J`. -/
theorem sourceEqualCell_starProjection_residual_sq_le_globalDerivativeEnergy
    {J : ℕ} (hJ : 0 < J) (f derivative : ℝ → ℝ)
    (hf : MemLp f 2 normalizedIntervalMeasure)
    (hfderiv : ∀ t, HasDerivAt f (derivative t) t)
    (hderivative : Continuous derivative) :
    ‖hf.toLp f - (sourceEqualCellL2Subspace J).starProjection (hf.toLp f)‖ ^ 2 ≤
      ((2 : ℝ) / J) ^ 2 / 6 *
        ∫ x, derivative x ^ 2 ∂normalizedIntervalMeasure := by
  have hlocal := sourceEqualCell_starProjection_residual_sq_le
    hJ f derivative hf hfderiv hderivative
  calc
    ‖hf.toLp f - (sourceEqualCellL2Subspace J).starProjection (hf.toLp f)‖ ^ 2 ≤
        ∑ j : Fin J,
          (sourceEqualCellEndpoint J (j + 1) -
              sourceEqualCellEndpoint J j) ^ 2 / 6 *
            ∫ x, derivative x ^ 2
              ∂sourceCellMeasure (sourceEqualCellEndpoint J j)
                (sourceEqualCellEndpoint J (j + 1)) := hlocal
    _ = ((2 : ℝ) / J) ^ 2 / 6 *
        ∑ j : Fin J,
          ∫ x, derivative x ^ 2
            ∂sourceCellMeasure (sourceEqualCellEndpoint J j)
              (sourceEqualCellEndpoint J (j + 1)) := by
      simp_rw [sourceEqualCellEndpoint_sub_eq_two_div hJ]
      rw [Finset.mul_sum]
    _ = ((2 : ℝ) / J) ^ 2 / 6 *
        ∫ x, derivative x ^ 2 ∂normalizedIntervalMeasure := by
      rw [sum_integral_sourceEqualCellMeasure_eq hJ]
      rw [normalizedIntervalMeasure]
      exact ((hderivative.pow 2).integrableOn_Icc.smul_measure (by norm_num))

/-- The Hilbert--Schmidt residual of the concrete normalized output-feature
synthesis is controlled by the normalized average derivative energy. -/
theorem euclideanBasisHilbertSchmidtNorm_equalCellResidual_sq_le
    {n r J : ℕ} (hn : n ≠ 0) (hJ : 0 < J)
    (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    (derivative : Fin n → ℝ → ℝ)
    (hfderiv : ∀ k t,
      HasDerivAt (outerFeature fixed parameters k) (derivative k t) t)
    (hderivative : ∀ k, Continuous (derivative k)) :
    euclideanBasisHilbertSchmidtNorm
        ((ContinuousLinearMap.id ℝ (Lp ℝ 2 normalizedIntervalMeasure) -
          (sourceEqualCellL2Subspace J).starProjection).comp
          (normalizedOutputFeatureEuclideanSynthesis fixed parameters)) ^ 2 ≤
      ((2 : ℝ) / J) ^ 2 / 6 *
        ((n : ℝ)⁻¹ * ∑ k : Fin n,
          ∫ x, derivative k x ^ 2 ∂normalizedIntervalMeasure) := by
  have hnpos : 0 < (n : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hn
  have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnpos
  have hscale : (Real.sqrt (n : ℝ))⁻¹ ^ 2 = (n : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt hnpos.le]
  rw [euclideanBasisHilbertSchmidtNorm_sq]
  calc
    (∑ k : Fin n,
        ‖((ContinuousLinearMap.id ℝ (Lp ℝ 2 normalizedIntervalMeasure) -
          (sourceEqualCellL2Subspace J).starProjection).comp
          (normalizedOutputFeatureEuclideanSynthesis fixed parameters))
          (EuclideanSpace.basisFun (Fin n) ℝ k)‖ ^ 2) ≤
        ∑ k : Fin n, (n : ℝ)⁻¹ *
          (((2 : ℝ) / J) ^ 2 / 6 *
            ∫ x, derivative k x ^ 2 ∂normalizedIntervalMeasure) := by
      apply Finset.sum_le_sum
      intro k _
      rw [ContinuousLinearMap.comp_apply,
        normalizedOutputFeatureEuclideanSynthesis_basisFun]
      change ‖(Real.sqrt (n : ℝ))⁻¹ • outerFeatureL2 fixed parameters k -
          (sourceEqualCellL2Subspace J).starProjection
            ((Real.sqrt (n : ℝ))⁻¹ • outerFeatureL2 fixed parameters k)‖ ^ 2 ≤ _
      rw [map_smul, ← smul_sub, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hsqrt), mul_pow, hscale]
      exact mul_le_mul_of_nonneg_left
        (by
          simpa only [outerFeatureL2] using
            sourceEqualCell_starProjection_residual_sq_le_globalDerivativeEnergy
              hJ (outerFeature fixed parameters k) (derivative k)
              (outerFeature_memLpTwo fixed parameters k)
              (hfderiv k) (hderivative k))
        (inv_nonneg.mpr hnpos.le)
    _ = ((2 : ℝ) / J) ^ 2 / 6 *
        ((n : ℝ)⁻¹ * ∑ k : Fin n,
          ∫ x, derivative k x ^ 2 ∂normalizedIntervalMeasure) := by
      calc
        (∑ k : Fin n, (n : ℝ)⁻¹ *
            (((2 : ℝ) / J) ^ 2 / 6 *
              ∫ x, derivative k x ^ 2 ∂normalizedIntervalMeasure)) =
            (n : ℝ)⁻¹ * ∑ k : Fin n,
              (((2 : ℝ) / J) ^ 2 / 6 *
                ∫ x, derivative k x ^ 2 ∂normalizedIntervalMeasure) := by
          rw [Finset.mul_sum]
        _ = (n : ℝ)⁻¹ * (((2 : ℝ) / J) ^ 2 / 6 *
            ∑ k : Fin n,
              ∫ x, derivative k x ^ 2 ∂normalizedIntervalMeasure) := by
          exact congrArg ((n : ℝ)⁻¹ * ·) (by
            rw [Finset.mul_sum])
        _ = ((2 : ℝ) / J) ^ 2 / 6 *
            ((n : ℝ)⁻¹ * ∑ k : Fin n,
              ∫ x, derivative k x ^ 2 ∂normalizedIntervalMeasure) := by
          ring

/-- Rank-plus-residual bound for the existing finite-source effective
dimension.  This wrapper hides the positive source Gram used by the spectral
projection theorem. -/
theorem finiteSourceRidgeEffectiveDimension_le_finrank_add_projectionResidual
    {n : ℕ} (T : InitialAmplitudeEuclideanSpace n →L[ℝ]
      Lp ℝ 2 normalizedIntervalMeasure)
    (U : Submodule ℝ (Lp ℝ 2 normalizedIntervalMeasure))
    [U.HasOrthogonalProjection] [FiniteDimensional ℝ U]
    {ridge : ℝ} (hridge : 0 < ridge) :
    finiteSourceRidgeEffectiveDimension T ridge hridge ≤
      (Module.finrank ℝ U : ℝ) +
        euclideanBasisHilbertSchmidtNorm
          ((ContinuousLinearMap.id ℝ (Lp ℝ 2 normalizedIntervalMeasure) -
            U.starProjection).comp T) ^ 2 / ridge := by
  let C : InitialAmplitudeEuclideanSpace n →ₗ[ℝ]
      InitialAmplitudeEuclideanSpace n :=
    (T.adjoint).toLinearMap.comp T.toLinearMap
  have hC : C.IsPositive := by
    constructor
    · intro x y
      dsimp [C]
      change inner ℝ (T.adjoint (T x)) y =
        inner ℝ x (T.adjoint (T y))
      calc
        inner ℝ (T.adjoint (T x)) y =
            inner ℝ y (T.adjoint (T x)) := real_inner_comm _ _
        _ = inner ℝ (T y) (T x) :=
          ContinuousLinearMap.adjoint_inner_right T y (T x)
        _ = inner ℝ (T x) (T y) := real_inner_comm _ _
        _ = inner ℝ x (T.adjoint (T y)) :=
          (ContinuousLinearMap.adjoint_inner_right T x (T y)).symm
    · intro x
      dsimp [C]
      change 0 ≤ inner ℝ (T.adjoint (T x)) x
      calc
        0 ≤ ‖T x‖ ^ 2 := sq_nonneg _
        _ = inner ℝ (T x) (T x) := (real_inner_self_eq_norm_sq _).symm
        _ = inner ℝ x (T.adjoint (T x)) :=
          (ContinuousLinearMap.adjoint_inner_right T x (T x)).symm
        _ = inner ℝ (T.adjoint (T x)) x := real_inner_comm _ _
  rw [finiteSourceRidgeEffectiveDimension_eq_gramEigenvalueSum T C hC rfl hridge]
  exact finiteSourceTargetProjectionRidgeSpectrum_le_rank_add_residual
    T U C hC rfl hridge

/-- Concrete readable-effective-dimension estimate at the manuscript's
half-ridge.  The only non-algebraic premise is the averaged derivative-energy
bound for the actual normalized output features. -/
theorem normalizedOutputFeatureEuclideanSynthesis_effectiveDimension_half_le
    {n r J : ℕ} (hn : n ≠ 0) (hJ : 0 < J)
    (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    (derivative : Fin n → ℝ → ℝ)
    (hfderiv : ∀ k t,
      HasDerivAt (outerFeature fixed parameters k) (derivative k t) t)
    (hderivative : ∀ k, Continuous (derivative k))
    {mu energy : ℝ} (hmu : 0 < mu)
    (henergy : (n : ℝ)⁻¹ * ∑ k : Fin n,
      ∫ x, derivative k x ^ 2 ∂normalizedIntervalMeasure ≤ energy) :
    finiteSourceRidgeEffectiveDimension
        (normalizedOutputFeatureEuclideanSynthesis fixed parameters)
        (mu / 2) (by positivity) ≤
      (J : ℝ) +
        2 * ((((2 : ℝ) / J) ^ 2 / 6) * energy) / mu := by
  let T := normalizedOutputFeatureEuclideanSynthesis fixed parameters
  let U := sourceEqualCellL2Subspace J
  letI : FiniteDimensional ℝ U := finiteDimensional_sourceEqualCellL2Subspace J
  letI : CompleteSpace U := FiniteDimensional.complete ℝ U
  letI : U.HasOrthogonalProjection := inferInstance
  have hsplit :=
    finiteSourceRidgeEffectiveDimension_le_finrank_add_projectionResidual
      T U (show 0 < mu / 2 by positivity)
  have hrank : (Module.finrank ℝ U : ℝ) ≤ J := by
    exact_mod_cast finrank_sourceEqualCellL2Subspace_le J
  have hresidual :
      euclideanBasisHilbertSchmidtNorm
          ((ContinuousLinearMap.id ℝ (Lp ℝ 2 normalizedIntervalMeasure) -
            U.starProjection).comp T) ^ 2 ≤
        ((2 : ℝ) / J) ^ 2 / 6 * energy := by
    calc
      _ ≤ ((2 : ℝ) / J) ^ 2 / 6 *
          ((n : ℝ)⁻¹ * ∑ k : Fin n,
            ∫ x, derivative k x ^ 2 ∂normalizedIntervalMeasure) := by
        simpa only [T, U] using
          euclideanBasisHilbertSchmidtNorm_equalCellResidual_sq_le
            hn hJ fixed parameters derivative hfderiv hderivative
      _ ≤ ((2 : ℝ) / J) ^ 2 / 6 * energy := by
        exact mul_le_mul_of_nonneg_left henergy (by positivity)
  calc
    finiteSourceRidgeEffectiveDimension T (mu / 2) (by positivity) ≤
        (Module.finrank ℝ U : ℝ) +
          euclideanBasisHilbertSchmidtNorm
            ((ContinuousLinearMap.id ℝ (Lp ℝ 2 normalizedIntervalMeasure) -
              U.starProjection).comp T) ^ 2 / (mu / 2) := hsplit
    _ ≤ (J : ℝ) + ((((2 : ℝ) / J) ^ 2 / 6) * energy) / (mu / 2) := by
      exact add_le_add hrank (div_le_div_of_nonneg_right hresidual (by positivity))
    _ = (J : ℝ) +
        2 * ((((2 : ℝ) / J) ^ 2 / 6) * energy) / mu := by
      field_simp [ne_of_gt hmu]

end

end MMNNTrain
