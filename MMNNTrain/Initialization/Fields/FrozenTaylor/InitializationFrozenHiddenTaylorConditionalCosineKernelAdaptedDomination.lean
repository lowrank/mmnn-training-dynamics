import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorConditionalCosineKernelAdaptedTests
import MMNNTrain.Initialization.Covariance.InitializationTrigonometricFiveTests

/-!
Automatic row contraction for cosine-kernel-adapted finite tests.

The normalized synthesis of frozen cosine rows is contractive because every
row has `L²` norm at most one.  Bessel's inequality for fixed orthonormal
input tests then proves the Euclidean row-contraction premise used by the
reference-cosine finite-test domination theorem.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- Width-normalized synthesis of frozen cosine rows is contractive. -/
theorem norm_frozenHiddenTaylorConditionalCosineSynthesis_le
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r) (a : Fin n → ℝ) :
    ‖(Real.sqrt (n : ℝ))⁻¹ • ∑ k, a k •
        outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M
          (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
          (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) k‖ ≤
      ‖(EuclideanSpace.equiv (Fin n) ℝ).symm a‖ := by
  let phi : Fin n → Lp ℝ 2 normalizedIntervalMeasure := fun k ↦
    outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M
      (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
      (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) k
  have hnreal : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have htri : ‖∑ k, a k • phi k‖ ≤ ∑ k, |a k| := by
    calc
      ‖∑ k, a k • phi k‖ ≤ ∑ k, ‖a k • phi k‖ := norm_sum_le _ _
      _ = ∑ k, |a k| * ‖phi k‖ := by
        apply Finset.sum_congr rfl
        intro k _
        rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ k, |a k| := by
        apply Finset.sum_le_sum
        intro k _
        exact mul_le_of_le_one_right (abs_nonneg _)
          (frozenCosineFeatureL2_norm_le_one n r M
            (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
            (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) k)
  have hsq : (∑ k, |a k|) ^ 2 ≤ (n : ℝ) * ∑ k, a k ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k : Fin n ↦ |a k|)
      (fun _ ↦ (1 : ℝ))
    simpa [pow_two, nsmul_eq_mul, mul_comm] using h
  have hnorm : ∑ k, a k ^ 2 = ‖(EuclideanSpace.equiv (Fin n) ℝ).symm a‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp
  have hscaleSq :
      ((Real.sqrt (n : ℝ))⁻¹ * ∑ k, |a k|) ^ 2 ≤
        ‖(EuclideanSpace.equiv (Fin n) ℝ).symm a‖ ^ 2 := by
    calc
      ((Real.sqrt (n : ℝ))⁻¹ * ∑ k, |a k|) ^ 2 =
          (n : ℝ)⁻¹ * (∑ k, |a k|) ^ 2 := by
        rw [mul_pow, inv_pow, Real.sq_sqrt hnreal.le]
      _ ≤ (n : ℝ)⁻¹ * ((n : ℝ) * ∑ k, a k ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = ∑ k, a k ^ 2 := by field_simp
      _ = _ := hnorm
  have hscale :
      (Real.sqrt (n : ℝ))⁻¹ * ∑ k, |a k| ≤
        ‖(EuclideanSpace.equiv (Fin n) ℝ).symm a‖ :=
    (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hscaleSq
  change ‖(Real.sqrt (n : ℝ))⁻¹ • ∑ k, a k • phi k‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.2 hnreal))]
  exact (mul_le_mul_of_nonneg_left htri (by positivity)).trans hscale

/-- The kernel-adapted row matrix contracts Euclidean squared energy whenever
the fixed input tests are orthonormal. -/
theorem frozenHiddenTaylorConditionalCosineKernelAdaptedRowMatrix_rowContraction
    {m n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (phi : Fin m → Lp ℝ 2 normalizedIntervalMeasure) (hphi : Orthonormal ℝ phi)
    (a : Fin n → ℝ) :
    ∑ i, (∑ k,
      frozenHiddenTaylorConditionalCosineKernelAdaptedRowMatrix
        (n := n) (r := r) (M := M) e phi i k * a k) ^ 2 ≤
      ∑ k, a k ^ 2 := by
  let g : Lp ℝ 2 normalizedIntervalMeasure :=
    (Real.sqrt (n : ℝ))⁻¹ • ∑ k, a k •
      outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) k
  have hcoordinate (i : Fin m) :
      ∑ k, frozenHiddenTaylorConditionalCosineKernelAdaptedRowMatrix
          (n := n) (r := r) (M := M) e phi i k * a k =
        RealTrigPolynomial.sourceInitialAmplitudeOutputFiniteTestPostcompose phi g i := by
    rw [RealTrigPolynomial.sourceInitialAmplitudeOutputFiniteTestPostcompose_apply]
    dsimp only [g]
    rw [inner_smul_right, inner_sum]
    unfold frozenHiddenTaylorConditionalCosineKernelAdaptedRowMatrix
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [inner_smul_right, real_inner_comm]
    ring
  have hanalysis :=
    RealTrigPolynomial.norm_sourceInitialAmplitudeOutputFiniteTestPostcompose_le_of_orthonormal
      phi hphi g
  have hanalysisSq :
      ‖RealTrigPolynomial.sourceInitialAmplitudeOutputFiniteTestPostcompose phi g‖ ^ 2 ≤
        ‖g‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hanalysis
  have hsynthesis :=
    norm_frozenHiddenTaylorConditionalCosineSynthesis_le (M := M) hn e a
  have hsynthesisSq :
      ‖g‖ ^ 2 ≤ ‖(EuclideanSpace.equiv (Fin n) ℝ).symm a‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hsynthesis
  have hnorma : ‖(EuclideanSpace.equiv (Fin n) ℝ).symm a‖ ^ 2 = ∑ k, a k ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp
  rw [EuclideanSpace.real_norm_sq_eq] at hanalysisSq
  rw [hnorma] at hsynthesisSq
  simpa only [hcoordinate] using hanalysisSq.trans hsynthesisSq

/-- Consequently the five kernel-adapted trigonometric tests satisfy the
reference-cosine finite-test domination premise automatically. -/
theorem frozenHiddenTaylorConditionalCosineKernelAdaptedFiveTests_domination
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r) :
    frozenHiddenTaylorConditionalReferenceCosineFiniteTestDomination
      (n := n) (r := r) (M := M) e
      (frozenHiddenTaylorConditionalReferenceCosineRowCombinationTests
        (n := n) (r := r) (M := M) e
        (frozenHiddenTaylorConditionalCosineKernelAdaptedRowMatrix
          (n := n) (r := r) (M := M) e trigonometricFiveTests)) := by
  apply frozenHiddenTaylorConditionalReferenceCosineFiniteTestDomination_of_rowContraction
  exact frozenHiddenTaylorConditionalCosineKernelAdaptedRowMatrix_rowContraction
    hn e trigonometricFiveTests orthonormal_trigonometricFiveTests

end

end MMNNTrain
