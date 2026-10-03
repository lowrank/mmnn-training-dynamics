import MMNNTrain.Initialization.Covariance.InitializationCenteredCovarianceMatrixSecondMoment
import MMNNTrain.Initialization.Fields.FrozenResidual.InitializationFrozenCosineFeatureSpan

/-!
Finite orthonormal coordinates for frozen cosine rows.

This identifies the deterministic row-mass hypothesis of the finite matrix
second-moment calculation with the actual frozen cosine feature span.  The
remaining step is to identify the resulting matrix energy with the ambient
operator norm of the centered covariance.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- Coordinates of a frozen cosine row in a standard orthonormal basis of
its finite feature span. -/
noncomputable def frozenHiddenTaylorCosineFeatureCoordinateRow
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    [FiniteDimensional ℝ (frozenHiddenTaylorCosineFeatureSpan n r M e A)] :
    Fin n → Fin (Module.finrank ℝ (frozenHiddenTaylorCosineFeatureSpan n r M e A)) → ℝ :=
  fun k i ↦ inner ℝ
    (stdOrthonormalBasis ℝ (frozenHiddenTaylorCosineFeatureSpan n r M e A) i)
    ⟨outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A k,
      frozenHiddenTaylorCosineFeatureL2_mem_span n r M e A k⟩

/-- A coordinate row is the ambient inner product with its corresponding
orthonormal frozen-span basis vector. -/
theorem frozenHiddenTaylorCosineFeatureCoordinateRow_eq_inner
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    [FiniteDimensional ℝ (frozenHiddenTaylorCosineFeatureSpan n r M e A)]
    (k : Fin n) (i : Fin (Module.finrank ℝ (frozenHiddenTaylorCosineFeatureSpan n r M e A))) :
    frozenHiddenTaylorCosineFeatureCoordinateRow n r M e A k i =
      inner ℝ
        ((stdOrthonormalBasis ℝ (frozenHiddenTaylorCosineFeatureSpan n r M e A) i :
          frozenHiddenTaylorCosineFeatureSpan n r M e A) : Lp ℝ 2 normalizedIntervalMeasure)
        (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A k) := by
  change inner ℝ
      (stdOrthonormalBasis ℝ (frozenHiddenTaylorCosineFeatureSpan n r M e A) i)
      ⟨outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A k,
        frozenHiddenTaylorCosineFeatureL2_mem_span n r M e A k⟩ = _
  exact Submodule.coe_inner _ _ _

/-- Parseval identifies the squared coordinate mass of a frozen cosine row
with its ambient normalized-`L²` norm. -/
theorem sum_sq_frozenHiddenTaylorCosineFeatureCoordinateRow
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    [FiniteDimensional ℝ (frozenHiddenTaylorCosineFeatureSpan n r M e A)] (k : Fin n) :
    ∑ i, frozenHiddenTaylorCosineFeatureCoordinateRow n r M e A k i ^ 2 =
      ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A k‖ ^ 2 := by
  simpa only [frozenHiddenTaylorCosineFeatureCoordinateRow, Submodule.coe_norm] using
    (stdOrthonormalBasis ℝ (frozenHiddenTaylorCosineFeatureSpan n r M e A)).sum_sq_inner_right
      ⟨outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A k,
        frozenHiddenTaylorCosineFeatureL2_mem_span n r M e A k⟩

/-- Every actual frozen cosine coordinate row has squared mass at most one. -/
theorem sum_sq_frozenHiddenTaylorCosineFeatureCoordinateRow_le_one
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    [FiniteDimensional ℝ (frozenHiddenTaylorCosineFeatureSpan n r M e A)] (k : Fin n) :
    ∑ i, frozenHiddenTaylorCosineFeatureCoordinateRow n r M e A k i ^ 2 ≤ 1 := by
  rw [sum_sq_frozenHiddenTaylorCosineFeatureCoordinateRow]
  simpa only [one_pow] using
    (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr
      (frozenCosineFeatureL2_norm_le_one n r M e A k)

/-- The matrix entry in frozen orthonormal coordinates is exactly the
ambient centered covariance entry between the corresponding basis vectors. -/
theorem inner_frozenCenteredCosineCovariance_basis_eq_coordinateMatrix_apply
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    [FiniteDimensional ℝ (frozenHiddenTaylorCosineFeatureSpan n r M e A)]
    (z : InitializationCoordinate n r → ℝ)
    (i j : Fin (Module.finrank ℝ (frozenHiddenTaylorCosineFeatureSpan n r M e A))) :
    inner ℝ
      ((stdOrthonormalBasis ℝ (frozenHiddenTaylorCosineFeatureSpan n r M e A) i :
        frozenHiddenTaylorCosineFeatureSpan n r M e A) : Lp ℝ 2 normalizedIntervalMeasure)
      (outerWeightMatrixEnvironmentFrozenHiddenTaylorCenteredCosineCovariance n r M e A
        (fun k ↦ initializationStandardizedOutputAmplitudeVector n r z k)
        ((stdOrthonormalBasis ℝ (frozenHiddenTaylorCosineFeatureSpan n r M e A) j :
          frozenHiddenTaylorCosineFeatureSpan n r M e A) : Lp ℝ 2 normalizedIntervalMeasure)) =
      initializationStandardizedOutputAmplitudeCenteredCovarianceMatrix n r
        (Module.finrank ℝ (frozenHiddenTaylorCosineFeatureSpan n r M e A))
        (frozenHiddenTaylorCosineFeatureCoordinateRow n r M e A) z i j := by
  rw [outerWeightMatrixEnvironmentFrozenHiddenTaylorCenteredCosineCovariance_apply]
  unfold initializationStandardizedOutputAmplitudeCenteredCovarianceMatrix
  rw [inner_smul_right, inner_sum]
  simp only [inner_smul_right]
  apply congrArg ((n : ℝ)⁻¹ * ·)
  apply Finset.sum_congr rfl
  intro k _
  have hcoordinate (l : Fin (Module.finrank ℝ (frozenHiddenTaylorCosineFeatureSpan n r M e A))) :
      inner ℝ (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A k)
        ((stdOrthonormalBasis ℝ (frozenHiddenTaylorCosineFeatureSpan n r M e A) l :
          frozenHiddenTaylorCosineFeatureSpan n r M e A) : Lp ℝ 2 normalizedIntervalMeasure) =
        frozenHiddenTaylorCosineFeatureCoordinateRow n r M e A k l := by
    rw [real_inner_comm]
    exact (frozenHiddenTaylorCosineFeatureCoordinateRow_eq_inner n r M e A k l).symm
  rw [hcoordinate j,
    (frozenHiddenTaylorCosineFeatureCoordinateRow_eq_inner n r M e A k i).symm]
  ring

/-- The literal finite coordinate energy is the sum of squares of all
matrix entries of the centered frozen covariance on its feature span. -/
theorem initializationCenteredCovarianceMatrixEnergy_eq_sum_sq_inner_frozenCenteredCosineCovariance
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    [FiniteDimensional ℝ (frozenHiddenTaylorCosineFeatureSpan n r M e A)]
    (z : InitializationCoordinate n r → ℝ) :
    initializationStandardizedOutputAmplitudeCenteredCovarianceMatrixEnergy n r
      (Module.finrank ℝ (frozenHiddenTaylorCosineFeatureSpan n r M e A))
      (frozenHiddenTaylorCosineFeatureCoordinateRow n r M e A) z =
      ∑ i, ∑ j,
        (inner ℝ
          ((stdOrthonormalBasis ℝ (frozenHiddenTaylorCosineFeatureSpan n r M e A) i :
            frozenHiddenTaylorCosineFeatureSpan n r M e A) : Lp ℝ 2 normalizedIntervalMeasure)
          (outerWeightMatrixEnvironmentFrozenHiddenTaylorCenteredCosineCovariance n r M e A
            (fun k ↦ initializationStandardizedOutputAmplitudeVector n r z k)
            ((stdOrthonormalBasis ℝ (frozenHiddenTaylorCosineFeatureSpan n r M e A) j :
              frozenHiddenTaylorCosineFeatureSpan n r M e A) : Lp ℝ 2
                normalizedIntervalMeasure))) ^ 2 := by
  unfold initializationStandardizedOutputAmplitudeCenteredCovarianceMatrixEnergy
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [← inner_frozenCenteredCosineCovariance_basis_eq_coordinateMatrix_apply]

/-- The squared frozen-coordinate entries are equivalently the squared norms
of the centered covariance images of the frozen-span basis vectors. -/
theorem sum_sq_inner_frozenCenteredCosineCovariance_basis_eq_sum_sq_norm_apply
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    [FiniteDimensional ℝ (frozenHiddenTaylorCosineFeatureSpan n r M e A)]
    (z : InitializationCoordinate n r → ℝ) :
    ∑ i, ∑ j,
      (inner ℝ
        ((stdOrthonormalBasis ℝ (frozenHiddenTaylorCosineFeatureSpan n r M e A) i :
          frozenHiddenTaylorCosineFeatureSpan n r M e A) : Lp ℝ 2 normalizedIntervalMeasure)
        (outerWeightMatrixEnvironmentFrozenHiddenTaylorCenteredCosineCovariance n r M e A
          (fun k ↦ initializationStandardizedOutputAmplitudeVector n r z k)
          ((stdOrthonormalBasis ℝ (frozenHiddenTaylorCosineFeatureSpan n r M e A) j :
            frozenHiddenTaylorCosineFeatureSpan n r M e A) : Lp ℝ 2
              normalizedIntervalMeasure))) ^ 2 =
      ∑ j,
        ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorCenteredCosineCovariance n r M e A
          (fun k ↦ initializationStandardizedOutputAmplitudeVector n r z k)
          ((stdOrthonormalBasis ℝ (frozenHiddenTaylorCosineFeatureSpan n r M e A) j :
            frozenHiddenTaylorCosineFeatureSpan n r M e A) : Lp ℝ 2
              normalizedIntervalMeasure)‖ ^ 2 := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simpa only [Submodule.coe_inner, Submodule.coe_norm] using
    (stdOrthonormalBasis ℝ (frozenHiddenTaylorCosineFeatureSpan n r M e A)).sum_sq_inner_right
      ⟨outerWeightMatrixEnvironmentFrozenHiddenTaylorCenteredCosineCovariance n r M e A
          (fun k ↦ initializationStandardizedOutputAmplitudeVector n r z k)
          ((stdOrthonormalBasis ℝ (frozenHiddenTaylorCosineFeatureSpan n r M e A) j :
            frozenHiddenTaylorCosineFeatureSpan n r M e A) : Lp ℝ 2 normalizedIntervalMeasure),
        frozenCenteredCosineCovariance_mem_frozenHiddenTaylorCosineFeatureSpan n r M e A
          (fun k ↦ initializationStandardizedOutputAmplitudeVector n r z k)
          ((stdOrthonormalBasis ℝ (frozenHiddenTaylorCosineFeatureSpan n r M e A) j :
            frozenHiddenTaylorCosineFeatureSpan n r M e A) : Lp ℝ 2 normalizedIntervalMeasure)⟩

/-- The literal matrix energy is the squared-column Hilbert--Schmidt energy
of the centered covariance on its finite frozen cosine span. -/
theorem
    frozenCenteredCosineCovariance_coordinateMatrixEnergy_eq_columnEnergy
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    [FiniteDimensional ℝ (frozenHiddenTaylorCosineFeatureSpan n r M e A)]
    (z : InitializationCoordinate n r → ℝ) :
    initializationStandardizedOutputAmplitudeCenteredCovarianceMatrixEnergy n r
      (Module.finrank ℝ (frozenHiddenTaylorCosineFeatureSpan n r M e A))
      (frozenHiddenTaylorCosineFeatureCoordinateRow n r M e A) z =
      ∑ j,
        ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorCenteredCosineCovariance n r M e A
          (fun k ↦ initializationStandardizedOutputAmplitudeVector n r z k)
          ((stdOrthonormalBasis ℝ (frozenHiddenTaylorCosineFeatureSpan n r M e A) j :
            frozenHiddenTaylorCosineFeatureSpan n r M e A) : Lp ℝ 2
              normalizedIntervalMeasure)‖ ^ 2 := by
  rw [initializationCenteredCovarianceMatrixEnergy_eq_sum_sq_inner_frozenCenteredCosineCovariance,
    sum_sq_inner_frozenCenteredCosineCovariance_basis_eq_sum_sq_norm_apply]

/-- The finite-coordinate centered covariance of the actual frozen cosine
rows obeys the Markov Frobenius-energy tail from the exact fourth moment. -/
theorem measureReal_frozenHiddenTaylorCosineFeatureCoordinateMatrixEnergy_ge_le
    (n r M : ℕ) (hn : n ≠ 0) (e : OuterWeightMatrixEnvironment n r)
    (A : Fin n → Fin r → ℝ)
    [FiniteDimensional ℝ (frozenHiddenTaylorCosineFeatureSpan n r M e A)]
    {radius : ℝ} (hradius : 0 < radius) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      {z | radius ^ 2 ≤
        initializationStandardizedOutputAmplitudeCenteredCovarianceMatrixEnergy n r
          (Module.finrank ℝ (frozenHiddenTaylorCosineFeatureSpan n r M e A))
          (frozenHiddenTaylorCosineFeatureCoordinateRow n r M e A) z} ≤
      ((2 / 9 : ℝ) * (n : ℝ)⁻¹) / radius ^ 2 := by
  exact measureReal_initializationStandardizedOutputAmplitudeCenteredCovarianceMatrixEnergy_ge_le
    n r (Module.finrank ℝ (frozenHiddenTaylorCosineFeatureSpan n r M e A)) hn
    (frozenHiddenTaylorCosineFeatureCoordinateRow n r M e A)
    (sum_sq_frozenHiddenTaylorCosineFeatureCoordinateRow_le_one n r M e A) hradius

end

end MMNNTrain
