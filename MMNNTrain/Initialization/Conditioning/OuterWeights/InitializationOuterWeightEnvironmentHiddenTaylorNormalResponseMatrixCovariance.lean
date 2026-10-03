import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightEnvironmentHiddenTaylorNormalResponseCoordinateCovariance
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightNormalProjectionCoordinateTrace

/-!
The covariance matrix of a finite normal-response family in one frozen
outer-weight environment-and-phase fiber.  This records only its exact entries;
it does not assert a rank, eigenvalue, or uniform covariance margin.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The coordinate covariance matrix of the finite normal-response law in a
frozen environment-and-phase fiber. -/
def outerWeightMatrixNormalResponseCovarianceMatrix
    (n r M q : ℕ) (d : Fin q → Fin n → ℝ) (u : Fin q → Fin r → ℝ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) :
    Matrix (Fin q) (Fin q) ℝ :=
  fun i j ↦ cov[(fun x : Fin q → ℝ ↦ x i), (fun x : Fin q → ℝ ↦ x j);
    initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalResponseConditionalKernel
      n r M q d u ep]

/-- Each covariance-matrix entry is the outer-weight variance times the row
coefficient inner product and the corresponding normal-projection inner product. -/
theorem outerWeightMatrixNormalResponseCovarianceMatrix_apply
    (n r M q : ℕ) (d : Fin q → Fin n → ℝ) (u : Fin q → Fin r → ℝ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))
    (i j : Fin q) :
    outerWeightMatrixNormalResponseCovarianceMatrix n r M q d u ep i j =
      (outerWeightVariance r : ℝ) * (∑ k, d i k * d j k) *
        inner ℝ
          (outerWeightNormalProjection r
            (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)
            ((EuclideanSpace.equiv (Fin r) ℝ).symm (u i)))
          (outerWeightNormalProjection r
            (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)
            ((EuclideanSpace.equiv (Fin r) ℝ).symm (u j))) :=
  normalResponseCoordinate_covariance n r M q d u ep i j

/-- The trace of any finite normal-response covariance is the sum of its
projected coefficient energies. This form also applies to finite jet families,
not only to the five coordinates used for a small-ball estimate. -/
theorem outerWeightMatrixNormalResponseCovarianceMatrix_trace_eq
    (n r M q : ℕ) (d : Fin q → Fin n → ℝ) (u : Fin q → Fin r → ℝ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) :
    (outerWeightMatrixNormalResponseCovarianceMatrix n r M q d u ep).trace =
      ∑ i, (outerWeightVariance r : ℝ) * (∑ k, d i k ^ 2) *
        ‖outerWeightNormalProjection r
          (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)
          ((EuclideanSpace.equiv (Fin r) ℝ).symm (u i))‖ ^ 2 := by
  unfold Matrix.trace Matrix.diag
  apply Finset.sum_congr rfl
  intro i _
  rw [outerWeightMatrixNormalResponseCovarianceMatrix_apply]
  have hsum : (∑ k, d i k * d i k) = ∑ k, d i k ^ 2 := by
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hsum, real_inner_self_eq_norm_sq]

/-- A summable unprojected coefficient-energy budget bounds the trace of the
arbitrary finite normal-response family. Orthogonal projection adds no cost. -/
theorem outerWeightMatrixNormalResponseCovarianceMatrix_trace_le_of_energy
    (n r M q : ℕ) (d : Fin q → Fin n → ℝ) (u : Fin q → Fin r → ℝ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))
    (budget : Fin q → ℝ)
    (hbudget : ∀ i, (outerWeightVariance r : ℝ) * (∑ k, d i k ^ 2) *
      ‖(EuclideanSpace.equiv (Fin r) ℝ).symm (u i)‖ ^ 2 ≤ budget i) :
    (outerWeightMatrixNormalResponseCovarianceMatrix n r M q d u ep).trace ≤
      ∑ i, budget i := by
  rw [outerWeightMatrixNormalResponseCovarianceMatrix_trace_eq]
  apply Finset.sum_le_sum
  intro i _
  have henergy : 0 ≤ (outerWeightVariance r : ℝ) * (∑ k, d i k ^ 2) :=
    mul_nonneg NNReal.zero_le_coe (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)
  have hproj :
      ‖outerWeightNormalProjection r
        (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)
        ((EuclideanSpace.equiv (Fin r) ℝ).symm (u i))‖ ≤
      ‖(EuclideanSpace.equiv (Fin r) ℝ).symm (u i)‖ := by
    simp only [outerWeightNormalProjection]
    exact (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)ᗮ
      |>.norm_starProjection_apply_le _
  calc
    (outerWeightVariance r : ℝ) * (∑ k, d i k ^ 2) *
        ‖outerWeightNormalProjection r
          (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)
          ((EuclideanSpace.equiv (Fin r) ℝ).symm (u i))‖ ^ 2 ≤
      (outerWeightVariance r : ℝ) * (∑ k, d i k ^ 2) *
        ‖(EuclideanSpace.equiv (Fin r) ℝ).symm (u i)‖ ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ henergy
          exact pow_le_pow_left₀ (norm_nonneg _) hproj 2
    _ ≤ budget i := hbudget i

#print axioms outerWeightMatrixNormalResponseCovarianceMatrix_trace_le_of_energy

/-- Repeating one coefficient vector over every output coordinate gives a
normal-response covariance trace proportional to the dimension of the unused
outer-weight subspace. This is the finite-coordinate trace calculation for
one derivative of the manuscript's normal field. -/
theorem outerWeightMatrixNormalResponseCovarianceMatrix_coordinateTrace_eq
    (n r M : ℕ) (d : Fin n → ℝ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) :
    (outerWeightMatrixNormalResponseCovarianceMatrix n r M r (fun _ ↦ d)
      (fun i ↦ (EuclideanSpace.equiv (Fin r) ℝ)
        (EuclideanSpace.basisFun (Fin r) ℝ i)) ep).trace =
      (outerWeightVariance r : ℝ) * (∑ k, d k ^ 2) *
        (Module.finrank ℝ
          (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)ᗮ : ℝ) := by
  rw [outerWeightMatrixNormalResponseCovarianceMatrix_trace_eq]
  simp only [(EuclideanSpace.equiv (Fin r) ℝ).symm_apply_apply]
  rw [← Finset.mul_sum,
    sum_norm_sq_outerWeightNormalProjection_basisFun_eq_finrank_orthogonal]

/-- The outer-row variance cancels the ambient output dimension, so one
derivative coefficient vector costs at most one third of its squared energy
in the conditional normal-field covariance trace. -/
theorem outerWeightMatrixNormalResponseCovarianceMatrix_coordinateTrace_le
    (n r M : ℕ) (hr : 0 < r) (d : Fin n → ℝ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) :
    (outerWeightMatrixNormalResponseCovarianceMatrix n r M r (fun _ ↦ d)
      (fun i ↦ (EuclideanSpace.equiv (Fin r) ℝ)
        (EuclideanSpace.basisFun (Fin r) ℝ i)) ep).trace ≤
      (1 / 3 : ℝ) * ∑ k, d k ^ 2 := by
  let V := outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1
  have hrank : (Module.finrank ℝ Vᗮ : ℝ) ≤ (r : ℝ) := by
    exact_mod_cast (show Module.finrank ℝ Vᗮ ≤ r by
      simpa only [finrank_euclideanSpace_fin] using Submodule.finrank_le Vᗮ)
  have henergy : 0 ≤ (outerWeightVariance r : ℝ) * ∑ k, d k ^ 2 :=
    mul_nonneg NNReal.zero_le_coe (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)
  calc
    (outerWeightMatrixNormalResponseCovarianceMatrix n r M r (fun _ ↦ d)
        (fun i ↦ (EuclideanSpace.equiv (Fin r) ℝ)
          (EuclideanSpace.basisFun (Fin r) ℝ i)) ep).trace =
      (outerWeightVariance r : ℝ) * (∑ k, d k ^ 2) *
        (Module.finrank ℝ Vᗮ : ℝ) := by
          exact outerWeightMatrixNormalResponseCovarianceMatrix_coordinateTrace_eq n r M d ep
    _ ≤ (outerWeightVariance r : ℝ) * (∑ k, d k ^ 2) * (r : ℝ) :=
      mul_le_mul_of_nonneg_left hrank henergy
    _ = (1 / 3 : ℝ) * ∑ k, d k ^ 2 := by
      rw [outerWeightVariance_coe]
      field_simp [Nat.cast_ne_zero.mpr (Nat.ne_of_gt hr)]

#print axioms outerWeightMatrixNormalResponseCovarianceMatrix_coordinateTrace_le

/-- Repeat each coefficient vector across all output coordinates when a finite
family of chart derivatives is flattened into scalar normal responses. -/
def outerWeightNormalJetRowCoefficients {n r J : ℕ}
    (d : Fin J → Fin n → ℝ) : Fin (r * J) → Fin n → ℝ :=
  fun p ↦ d (finProdFinEquiv.symm p).2

/-- The matching output covector for a flattened derivative/output index. -/
def outerWeightNormalJetCoordinateCovectors (r J : ℕ) :
    Fin (r * J) → Fin r → ℝ :=
  fun p ↦ (EuclideanSpace.equiv (Fin r) ℝ)
    (EuclideanSpace.basisFun (Fin r) ℝ (finProdFinEquiv.symm p).1)

/-- A finite chart jet pays only the sum of the squared derivative-coefficient
energies in its normal-response covariance trace. In particular there is no
output-width factor in the trace budget. -/
theorem outerWeightMatrixNormalResponseCovarianceMatrix_jetTrace_le
    {n r J : ℕ} (hr : 0 < r) (M : ℕ) (d : Fin J → Fin n → ℝ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) :
    (outerWeightMatrixNormalResponseCovarianceMatrix n r M (r * J)
      (outerWeightNormalJetRowCoefficients d)
      (outerWeightNormalJetCoordinateCovectors r J) ep).trace ≤
        (1 / 3 : ℝ) * ∑ j : Fin J, ∑ k : Fin n, d j k ^ 2 := by
  let V := outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1
  let E : Fin J → ℝ := fun j ↦ ∑ k, d j k ^ 2
  let v : ℝ := outerWeightVariance r
  have hrank : (Module.finrank ℝ Vᗮ : ℝ) ≤ (r : ℝ) := by
    exact_mod_cast (show Module.finrank ℝ Vᗮ ≤ r by
      simpa only [finrank_euclideanSpace_fin] using Submodule.finrank_le Vᗮ)
  have hterm (j : Fin J) : v * E j * (Module.finrank ℝ Vᗮ : ℝ) ≤
      (1 / 3 : ℝ) * E j := by
    have henergy : 0 ≤ v * E j :=
      mul_nonneg NNReal.zero_le_coe (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)
    calc
      v * E j * (Module.finrank ℝ Vᗮ : ℝ) ≤ v * E j * (r : ℝ) :=
        mul_le_mul_of_nonneg_left hrank henergy
      _ = (1 / 3 : ℝ) * E j := by
        dsimp [v]
        rw [outerWeightVariance_coe]
        field_simp [Nat.cast_ne_zero.mpr (Nat.ne_of_gt hr)]
  rw [outerWeightMatrixNormalResponseCovarianceMatrix_trace_eq]
  change (∑ p : Fin (r * J), v * E (finProdFinEquiv.symm p).2 *
    ‖outerWeightNormalProjection r V
      (EuclideanSpace.basisFun (Fin r) ℝ (finProdFinEquiv.symm p).1)‖ ^ 2) ≤
    (1 / 3 : ℝ) * ∑ j : Fin J, E j
  calc
    (∑ p : Fin (r * J), v * E (finProdFinEquiv.symm p).2 *
        ‖outerWeightNormalProjection r V
          (EuclideanSpace.basisFun (Fin r) ℝ (finProdFinEquiv.symm p).1)‖ ^ 2) =
      ∑ pair : Fin r × Fin J, v * E pair.2 *
        ‖outerWeightNormalProjection r V (EuclideanSpace.basisFun (Fin r) ℝ pair.1)‖ ^ 2 := by
          simpa only [Equiv.symm_apply_apply] using
            (Equiv.sum_comp (finProdFinEquiv : Fin r × Fin J ≃ Fin (r * J))
            (fun p ↦ v * E (finProdFinEquiv.symm p).2 *
              ‖outerWeightNormalProjection r V
                (EuclideanSpace.basisFun (Fin r) ℝ (finProdFinEquiv.symm p).1)‖ ^ 2)).symm
    _ = ∑ j : Fin J, ∑ i : Fin r, v * E j *
        ‖outerWeightNormalProjection r V (EuclideanSpace.basisFun (Fin r) ℝ i)‖ ^ 2 := by
          rw [← Finset.univ_product_univ, Finset.sum_product, Finset.sum_comm]
    _ = ∑ j : Fin J, v * E j * (Module.finrank ℝ Vᗮ : ℝ) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [← Finset.mul_sum,
            sum_norm_sq_outerWeightNormalProjection_basisFun_eq_finrank_orthogonal]
    _ ≤ ∑ j : Fin J, (1 / 3 : ℝ) * E j :=
      Finset.sum_le_sum fun j _ ↦ hterm j
    _ = (1 / 3 : ℝ) * ∑ j : Fin J, E j := by rw [Finset.mul_sum]

#print axioms outerWeightMatrixNormalResponseCovarianceMatrix_jetTrace_le

end

end MMNNTrain
