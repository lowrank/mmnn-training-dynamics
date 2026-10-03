import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorConditionalCosineKernelAdaptedTests
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorConditionalReferenceCosineFiniteMargin

/-!
The finite residual-analysis Gram for cosine-kernel-adapted tests.

This is the exact finite algebraic realization of the manuscript's outer
cosine covariance around the section-weighted sine covariance.  It isolates
the three-factor Gram without making a determinant or probability claim.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- Coefficient matrix of the five kernel-adapted tests applied to the
amplitude-linear frozen residual section. -/
def frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMatrix
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r)
    (v : ℝ → ℝ) (hv : Continuous v)
    (phi : Fin 5 → Lp ℝ 2 normalizedIntervalMeasure) :
    Matrix (Fin 5) (Fin n) ℝ :=
  fun i k ↦ Real.sqrt (1 / 3 : ℝ) * (Real.sqrt (n : ℝ))⁻¹ *
    inner ℝ
      (frozenHiddenTaylorConditionalCosineCovariance n r M e (phi i))
      (frozenHiddenTaylorConditionalSineSectionL2 n r M e v hv k)

/-- Euclidean linear map represented by the kernel-adapted coefficient
matrix. -/
noncomputable def frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMap
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r)
    (v : ℝ → ℝ) (hv : Continuous v)
    (phi : Fin 5 → Lp ℝ 2 normalizedIntervalMeasure) :
    InitialAmplitudeEuclideanSpace n →ₗ[ℝ] EuclideanSpace ℝ (Fin 5) :=
  (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMatrix
    (n := n) (r := r) (M := M) e v hv phi).toEuclideanLin

/-- Coordinate formula for the kernel-adapted analysis map. -/
theorem frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMap_apply
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r)
    (v : ℝ → ℝ) (hv : Continuous v)
    (phi : Fin 5 → Lp ℝ 2 normalizedIntervalMeasure)
    (xi : InitialAmplitudeEuclideanSpace n) (i : Fin 5) :
    frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMap
        (n := n) (r := r) (M := M) e v hv phi xi i =
      ∑ k, frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMatrix
        (n := n) (r := r) (M := M) e v hv phi i k *
          (EuclideanSpace.equiv (Fin n) ℝ xi k) := by
  change (Matrix.toLin'
    (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMatrix
      (n := n) (r := r) (M := M) e v hv phi)
    ((EuclideanSpace.equiv (Fin n) ℝ) xi)) i = _
  rw [Matrix.toLin'_apply]
  rfl

/-- The finite matrix is exactly the covariance-scaled residual analysis map
for the kernel-adapted row combination. -/
theorem frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMap_eq_exact
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r)
    (v : ℝ → ℝ) (hv : Continuous v)
    (phi : Fin 5 → Lp ℝ 2 normalizedIntervalMeasure) :
    frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMap
        (n := n) (r := r) (M := M) e v hv phi =
      (Real.sqrt (1 / 3 : ℝ) •
        (RealTrigPolynomial.sourceInitialAmplitudeOutputFiniteTestPostcompose
          (frozenHiddenTaylorConditionalReferenceCosineRowCombinationTests
            (n := n) (r := r) (M := M) e
            (frozenHiddenTaylorConditionalCosineKernelAdaptedRowMatrix
              (n := n) (r := r) (M := M) e phi))).comp
          (frozenHiddenTaylorConditionalResidualSectionAmplitudeLinearMap
            n r M e v hv)).toLinearMap := by
  apply LinearMap.ext
  intro xi
  ext i
  rw [frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMap_apply]
  symm
  change Real.sqrt (1 / 3 : ℝ) *
    RealTrigPolynomial.sourceInitialAmplitudeOutputFiniteTestPostcompose
      (frozenHiddenTaylorConditionalReferenceCosineRowCombinationTests
        (n := n) (r := r) (M := M) e
        (frozenHiddenTaylorConditionalCosineKernelAdaptedRowMatrix
          (n := n) (r := r) (M := M) e phi))
      (frozenHiddenTaylorConditionalResidualSectionAmplitudeLinearMap
        n r M e v hv xi) i = _
  rw [RealTrigPolynomial.sourceInitialAmplitudeOutputFiniteTestPostcompose_apply,
    frozenHiddenTaylorConditionalReferenceCosineRowCombinationTests_kernelAdapted,
    frozenHiddenTaylorConditionalResidualSectionAmplitudeLinearMap_apply,
    inner_smul_right, inner_sum]
  simp only [inner_smul_right]
  unfold frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMatrix
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Row Gram of the kernel-adapted residual-analysis matrix. -/
def frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r)
    (v : ℝ → ℝ) (hv : Continuous v)
    (phi : Fin 5 → Lp ℝ 2 normalizedIntervalMeasure) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMatrix
      (n := n) (r := r) (M := M) e v hv phi *
    (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMatrix
      (n := n) (r := r) (M := M) e v hv phi).transpose

/-- Entrywise, the row Gram is the empirical sine covariance of the
section-weighted cosine-covariance images.  This is the finite
`K_c M_v K_s M_v K_c` formula. -/
theorem frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram_apply
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r)
    (v : ℝ → ℝ) (hv : Continuous v)
    (phi : Fin 5 → Lp ℝ 2 normalizedIntervalMeasure) (i j : Fin 5) :
    frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
        (n := n) (r := r) (M := M) e v hv phi i j =
      (1 / 3 : ℝ) * (n : ℝ)⁻¹ * ∑ k,
        inner ℝ
            (frozenHiddenTaylorConditionalCosineCovariance n r M e (phi i))
            (frozenHiddenTaylorConditionalSineSectionL2 n r M e v hv k) *
          inner ℝ
            (frozenHiddenTaylorConditionalCosineCovariance n r M e (phi j))
            (frozenHiddenTaylorConditionalSineSectionL2 n r M e v hv k) := by
  unfold frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply]
  unfold frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMatrix
  have hsqrt : (Real.sqrt (1 / 3 : ℝ)) ^ 2 = (1 / 3 : ℝ) := by
    rw [Real.sq_sqrt]
    norm_num
  have hnroot : ((Real.sqrt (n : ℝ))⁻¹) ^ 2 = (n : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  calc
    ∑ k,
        Real.sqrt (1 / 3 : ℝ) * (Real.sqrt (n : ℝ))⁻¹ *
            inner ℝ
              (frozenHiddenTaylorConditionalCosineCovariance n r M e (phi i))
              (frozenHiddenTaylorConditionalSineSectionL2 n r M e v hv k) *
          (Real.sqrt (1 / 3 : ℝ) * (Real.sqrt (n : ℝ))⁻¹ *
            inner ℝ
              (frozenHiddenTaylorConditionalCosineCovariance n r M e (phi j))
              (frozenHiddenTaylorConditionalSineSectionL2 n r M e v hv k)) =
        ∑ k, (Real.sqrt (1 / 3 : ℝ)) ^ 2 *
          ((Real.sqrt (n : ℝ))⁻¹) ^ 2 *
          (inner ℝ
              (frozenHiddenTaylorConditionalCosineCovariance n r M e (phi i))
              (frozenHiddenTaylorConditionalSineSectionL2 n r M e v hv k) *
            inner ℝ
              (frozenHiddenTaylorConditionalCosineCovariance n r M e (phi j))
              (frozenHiddenTaylorConditionalSineSectionL2 n r M e v hv k)) := by
          apply Finset.sum_congr rfl
          intro k _
          ring
    _ = _ := by
      rw [hsqrt, hnroot]
      simp only [Finset.mul_sum]

end

end MMNNTrain
