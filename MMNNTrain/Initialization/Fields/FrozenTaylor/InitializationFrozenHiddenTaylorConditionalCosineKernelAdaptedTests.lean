import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorConditionalReferenceCosineSmallBall
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorConditionalSineCovariance

/-!
Cosine-kernel-adapted finite tests on a frozen fibre.

For fixed input tests `phi`, use their empirical cosine coordinates as the
row-combination matrix.  With the two square-root width normalizations, the
resulting literal row-combination test is exactly the empirical cosine
covariance applied to `phi`.  This is the finite algebraic first step toward
the manuscript's `K_c M_v K_s M_v K_c` five-row Gram; no coercivity or
determinant margin is asserted here.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The width-scaled cosine coordinates of fixed input tests. -/
def frozenHiddenTaylorConditionalCosineKernelAdaptedRowMatrix
    {m n r M : ℕ} (e : NonAmplitudeEnvironment n r)
    (phi : Fin m → Lp ℝ 2 normalizedIntervalMeasure) :
    Matrix (Fin m) (Fin n) ℝ :=
  fun i k ↦ (Real.sqrt (n : ℝ))⁻¹ *
    inner ℝ
      (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) k)
      (phi i)

/-- Combining frozen cosine rows with the kernel-adapted coefficients gives
exactly the empirical cosine covariance applied to the original test. -/
theorem frozenHiddenTaylorConditionalReferenceCosineRowCombinationTests_kernelAdapted
    {m n r M : ℕ} (e : NonAmplitudeEnvironment n r)
    (phi : Fin m → Lp ℝ 2 normalizedIntervalMeasure) (i : Fin m) :
    frozenHiddenTaylorConditionalReferenceCosineRowCombinationTests
        (n := n) (r := r) (M := M) e
        (frozenHiddenTaylorConditionalCosineKernelAdaptedRowMatrix
          (n := n) (r := r) (M := M) e phi) i =
      frozenHiddenTaylorConditionalCosineCovariance n r M e (phi i) := by
  unfold frozenHiddenTaylorConditionalReferenceCosineRowCombinationTests
    frozenHiddenTaylorConditionalCosineKernelAdaptedRowMatrix
    frozenHiddenTaylorConditionalCosineCovariance finiteRankL2EnergyOperator
  simp only [sum_apply, InnerProductSpace.rankOne_apply, smul_apply]
  have hsqrt :
      (Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ))⁻¹ = (n : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n)]
  rw [Finset.smul_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [smul_smul, smul_smul]
  congr 1
  rw [← hsqrt]
  ring

/-- The five fixed trigonometric inputs therefore produce the literal tests
`K_c phi_i`, with no pointwise observability premise. -/
theorem frozenHiddenTaylorConditionalReferenceCosineRowCombinationTests_kernelAdapted_five
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (i : Fin 5) :
    frozenHiddenTaylorConditionalReferenceCosineRowCombinationTests
        (n := n) (r := r) (M := M) e
        (frozenHiddenTaylorConditionalCosineKernelAdaptedRowMatrix
          (n := n) (r := r) (M := M) e trigonometricFiveTests) i =
      frozenHiddenTaylorConditionalCosineCovariance n r M e
        (trigonometricFiveTests i) :=
  frozenHiddenTaylorConditionalReferenceCosineRowCombinationTests_kernelAdapted
    e trigonometricFiveTests i

end

end MMNNTrain
