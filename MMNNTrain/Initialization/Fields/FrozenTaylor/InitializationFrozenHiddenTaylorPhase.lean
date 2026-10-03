import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryFactorialOuterSineTail
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightEnvironmentHiddenTaylorGramSelector

/-!
Frozen algebra for the source-rescaled hidden Taylor phase.  The construction
uses an arbitrary exposed outer matrix; it is not an identification with the
actual nonlinear phase or score.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- The degree-`M` source-rescaled hidden Taylor polynomial carried by the
outer-free environment. -/
def outerWeightMatrixEnvironmentHiddenTaylorPolynomial (n r M : ℕ)
    (e : OuterWeightMatrixEnvironment n r) (i : Fin r) (t : ℝ) : ℝ :=
  ∑ m : Fin (M + 1),
    (m.1.factorial : ℝ)⁻¹ *
      outerWeightMatrixEnvironmentHiddenTaylorMatrix n r M e i m * t ^ m.1

/-- The frozen outer phase obtained by pairing the environment Taylor curve
with an arbitrary exposed outer matrix. -/
def outerWeightMatrixEnvironmentFrozenHiddenTaylorPhase (n r M : ℕ)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (k : Fin n) (t : ℝ) : ℝ :=
  (uniformFixedBlockFromOuterWeightMatrixEnvironment n r e).2.2 k +
    ∑ i, A k i * outerWeightMatrixEnvironmentHiddenTaylorPolynomial n r M e i t

/-- The environmental Taylor polynomial as a vector in the hidden-row
Euclidean space. -/
def outerWeightMatrixEnvironmentHiddenTaylorVector (n r M : ℕ)
    (e : OuterWeightMatrixEnvironment n r) (t : ℝ) : OuterWeightRowEuclideanSpace r :=
  (EuclideanSpace.equiv (Fin r) ℝ).symm
    (fun i => outerWeightMatrixEnvironmentHiddenTaylorPolynomial n r M e i t)

/-- Every evaluation of the environmental hidden Taylor polynomial belongs to
the finite hidden-Taylor subspace. -/
theorem outerWeightMatrixEnvironmentHiddenTaylorVector_mem_subspace
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (t : ℝ) :
    outerWeightMatrixEnvironmentHiddenTaylorVector n r M e t ∈
      outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e := by
  refine ⟨WithLp.toLp 2 (fun m : Fin (M + 1) =>
    (m.1.factorial : ℝ)⁻¹ * t ^ m.1), ?_⟩
  apply (EuclideanSpace.equiv (Fin r) ℝ).injective
  ext i
  change (∑ m, outerWeightMatrixEnvironmentHiddenTaylorMatrix n r M e i m *
      ((m.1.factorial : ℝ)⁻¹ * t ^ m.1)) =
    outerWeightMatrixEnvironmentHiddenTaylorPolynomial n r M e i t
  unfold outerWeightMatrixEnvironmentHiddenTaylorPolynomial
  apply Finset.sum_congr rfl
  intro m _
  ring

/-- Pairing a hidden-Taylor vector with a tangentially projected outer row is
the same as pairing it with the full row. -/
theorem outerWeightMatrixEnvironmentHiddenTaylorProjection_pairing_eq
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r)
    (A : Fin n → Fin r → ℝ) (k : Fin n) (t : ℝ) :
    ∑ i, (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M e).mulVec
        (A k) i * outerWeightMatrixEnvironmentHiddenTaylorPolynomial n r M e i t =
      ∑ i, A k i * outerWeightMatrixEnvironmentHiddenTaylorPolynomial n r M e i t := by
  let V := outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e
  let x : OuterWeightRowEuclideanSpace r := (EuclideanSpace.equiv (Fin r) ℝ).symm (A k)
  let p := outerWeightMatrixEnvironmentHiddenTaylorVector n r M e t
  have hp : p ∈ V := outerWeightMatrixEnvironmentHiddenTaylorVector_mem_subspace n r M e t
  rw [outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix_eq_starProjectionMatrix,
    outerWeightStarProjectionMatrix_mulVec]
  have hinner : inner ℝ (V.starProjection x) p = inner ℝ x p := by
    rw [Submodule.inner_starProjection_left_eq_right]
    rw [Submodule.starProjection_eq_self_iff.mpr hp]
  have hsum : ∑ i, outerWeightMatrixEnvironmentHiddenTaylorPolynomial n r M e i t *
      ((outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e).starProjection
        ((EuclideanSpace.equiv (Fin r) ℝ).symm (A k))).ofLp i =
      ∑ i, outerWeightMatrixEnvironmentHiddenTaylorPolynomial n r M e i t * A k i := by
    simpa [V, x, p, outerWeightMatrixEnvironmentHiddenTaylorVector,
      outerWeightTangentialProjection, PiLp.inner_apply, Real.inner_apply] using hinner
  calc
    _ = ∑ i, outerWeightMatrixEnvironmentHiddenTaylorPolynomial n r M e i t *
        ((outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e).starProjection
          ((EuclideanSpace.equiv (Fin r) ℝ).symm (A k))).ofLp i := by
      apply Finset.sum_congr rfl
      intro i _
      change (V.starProjection x).ofLp i *
        outerWeightMatrixEnvironmentHiddenTaylorPolynomial n r M e i t =
          outerWeightMatrixEnvironmentHiddenTaylorPolynomial n r M e i t *
            (V.starProjection x).ofLp i
      ring
    _ = _ := hsum
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      ring

/-- Replacing an exposed outer matrix by its hidden-Taylor tangential part
does not change the frozen Taylor phase. -/
theorem outerWeightMatrixEnvironmentFrozenHiddenTaylorPhase_tangential_eq
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r)
    (A : Fin n → Fin r → ℝ) (k : Fin n) (t : ℝ) :
    outerWeightMatrixEnvironmentFrozenHiddenTaylorPhase n r M e
      (fun l => (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M e).mulVec (A l))
      k t =
    outerWeightMatrixEnvironmentFrozenHiddenTaylorPhase n r M e A k t := by
  unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorPhase
  rw [outerWeightMatrixEnvironmentHiddenTaylorProjection_pairing_eq]

/-- At a raw initialization sample, the environmental polynomial is exactly
the corresponding `taylorWithinEval` of the hidden coordinate. -/
theorem outerWeightMatrixEnvironmentHiddenTaylorPolynomial_apply
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) (M : ℕ)
    (i : Fin r) (t : ℝ) :
    outerWeightMatrixEnvironmentHiddenTaylorPolynomial n r M
      (outerWeightMatrixEnvironmentTuple n r z) i t =
      taylorWithinEval
        (sourceTaylorRescaled (hiddenCoordinate (decodeInitialization z).1
          (decodeInitialization z).2 i)) M (Icc 0 1) 0 t := by
  unfold outerWeightMatrixEnvironmentHiddenTaylorPolynomial
  simp only [taylor_within_apply, sub_zero]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro m _
  rw [outerWeightMatrixEnvironmentHiddenTaylorMatrix_apply z M i m]
  simp only [smul_eq_mul]
  ring

/-- In the original source coordinate, the environmental polynomial agrees
with the existing degree-`M` hidden Taylor candidate. -/
theorem outerWeightMatrixEnvironmentHiddenTaylorPolynomial_apply_eq_candidate
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) (M : ℕ)
    (i : Fin r) (t : ℝ) :
    outerWeightMatrixEnvironmentHiddenTaylorPolynomial n r M
      (outerWeightMatrixEnvironmentTuple n r z) i t =
      sourcePolynomialTest
        (sourceTaylorPolynomial
          (hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i) M)
        (2 * t - 1) := by
  rw [outerWeightMatrixEnvironmentHiddenTaylorPolynomial_apply]
  rw [sourcePolynomialTest_sourceTaylorPolynomial]
  congr 1
  ring

/-- With the unprojected raw outer matrix, the frozen phase is exactly the
previously defined degree-`M` hidden Taylor phase candidate. -/
theorem outerWeightMatrixEnvironmentFrozenHiddenTaylorPhase_apply
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) (M : ℕ)
    (k : Fin n) (t : ℝ) :
    outerWeightMatrixEnvironmentFrozenHiddenTaylorPhase n r M
      (outerWeightMatrixEnvironmentTuple n r z) (initializationOuterWeightMatrix n r z) k t =
      outerPhaseHiddenTaylorCandidate (decodeInitialization z).1 (decodeInitialization z).2 k M
        (2 * t - 1) := by
  unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorPhase
  rw [uniformFixedBlockFromOuterWeightMatrixEnvironment_apply]
  unfold initializationUniformFixedBlock initializationOuterWeightMatrix
    outerPhaseHiddenTaylorCandidate
  rw [decodeInitialization_outerBias]
  apply congrArg (fun a : ℝ => z (.outerBias k) + a)
  apply Finset.sum_congr rfl
  intro i _
  rw [decodeInitialization_outerWeight]
  rw [outerWeightMatrixEnvironmentHiddenTaylorPolynomial_apply_eq_candidate]

end

end MMNNTrain
