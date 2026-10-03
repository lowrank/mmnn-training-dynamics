import MMNNTrain.Initialization.Reference.InitializationFixedSubspaceOuterWeightProjectionIndependence

/-!
Coordinate matrices for the tangential and normal orthogonal projections of a
fixed outer-weight row subspace.
-/

namespace MMNNTrain

noncomputable section

/-- The coordinate matrix, in `EuclideanSpace.equiv`, of the orthogonal projection onto `V`. -/
noncomputable def outerWeightStarProjectionMatrix (r : ℕ)
    (V : Submodule ℝ (OuterWeightRowEuclideanSpace r)) : Matrix (Fin r) (Fin r) ℝ :=
  LinearMap.toMatrix'
    ((EuclideanSpace.equiv (Fin r) ℝ).toLinearMap.comp
      ((outerWeightTangentialProjection r V).toLinearMap.comp
        (EuclideanSpace.equiv (Fin r) ℝ).symm.toLinearMap))

/-- The coordinate matrix, in `EuclideanSpace.equiv`, of the orthogonal projection onto `Vᗮ`. -/
noncomputable def outerWeightNormalProjectionMatrix (r : ℕ)
    (V : Submodule ℝ (OuterWeightRowEuclideanSpace r)) : Matrix (Fin r) (Fin r) ℝ :=
  LinearMap.toMatrix'
    ((EuclideanSpace.equiv (Fin r) ℝ).toLinearMap.comp
      ((outerWeightNormalProjection r V).toLinearMap.comp
        (EuclideanSpace.equiv (Fin r) ℝ).symm.toLinearMap))

theorem outerWeightStarProjectionMatrix_mulVec (r : ℕ)
    (V : Submodule ℝ (OuterWeightRowEuclideanSpace r)) (row : Fin r → ℝ) :
    (outerWeightStarProjectionMatrix r V).mulVec row =
      (EuclideanSpace.equiv (Fin r) ℝ)
        (outerWeightTangentialProjection r V ((EuclideanSpace.equiv (Fin r) ℝ).symm row)) := by
  simp [outerWeightStarProjectionMatrix]

/- The coordinate formula above is often consumed in the opposite direction:
the projected Euclidean row is the inverse-coordinate image of the finite
matrix multiplication.  Keeping this bridge named avoids repeating the
equivalence bookkeeping in conditional-kernel applications. -/
theorem outerWeightTangentialProjection_eq_equiv_symm_mulVec (r : ℕ)
    (V : Submodule ℝ (OuterWeightRowEuclideanSpace r)) (row : Fin r → ℝ) :
    outerWeightTangentialProjection r V ((EuclideanSpace.equiv (Fin r) ℝ).symm row) =
      (EuclideanSpace.equiv (Fin r) ℝ).symm
        ((outerWeightStarProjectionMatrix r V).mulVec row) := by
  rw [outerWeightStarProjectionMatrix_mulVec]
  exact (EuclideanSpace.equiv (Fin r) ℝ).symm_apply_apply _

theorem outerWeightNormalProjectionMatrix_mulVec (r : ℕ)
    (V : Submodule ℝ (OuterWeightRowEuclideanSpace r)) (row : Fin r → ℝ) :
    (outerWeightNormalProjectionMatrix r V).mulVec row =
      (EuclideanSpace.equiv (Fin r) ℝ)
        (outerWeightNormalProjection r V ((EuclideanSpace.equiv (Fin r) ℝ).symm row)) := by
  simp [outerWeightNormalProjectionMatrix]

theorem outerWeightNormalProjection_eq_equiv_symm_mulVec (r : ℕ)
    (V : Submodule ℝ (OuterWeightRowEuclideanSpace r)) (row : Fin r → ℝ) :
    outerWeightNormalProjection r V ((EuclideanSpace.equiv (Fin r) ℝ).symm row) =
      (EuclideanSpace.equiv (Fin r) ℝ).symm
        ((outerWeightNormalProjectionMatrix r V).mulVec row) := by
  rw [outerWeightNormalProjectionMatrix_mulVec]
  exact (EuclideanSpace.equiv (Fin r) ℝ).symm_apply_apply _

theorem outerWeightNormalProjection_eq_sub (r : ℕ)
    (V : Submodule ℝ (OuterWeightRowEuclideanSpace r))
    (x : OuterWeightRowEuclideanSpace r) :
    outerWeightNormalProjection r V x = x - outerWeightTangentialProjection r V x := by
  let _ : CompleteSpace V := FiniteDimensional.complete ℝ V
  simp only [outerWeightNormalProjection, outerWeightTangentialProjection]
  exact DFunLike.congr_fun (Submodule.starProjection_orthogonal' V) x

theorem outerWeightNormalProjectionMatrix_mulVec_eq_sub (r : ℕ)
    (V : Submodule ℝ (OuterWeightRowEuclideanSpace r)) (row : Fin r → ℝ) :
    (outerWeightNormalProjectionMatrix r V).mulVec row =
      row - (outerWeightStarProjectionMatrix r V).mulVec row := by
  calc
    (outerWeightNormalProjectionMatrix r V).mulVec row =
        (EuclideanSpace.equiv (Fin r) ℝ)
          (outerWeightNormalProjection r V ((EuclideanSpace.equiv (Fin r) ℝ).symm row)) := by
            rw [outerWeightNormalProjectionMatrix_mulVec]
    _ = (EuclideanSpace.equiv (Fin r) ℝ)
        ((EuclideanSpace.equiv (Fin r) ℝ).symm row -
          outerWeightTangentialProjection r V ((EuclideanSpace.equiv (Fin r) ℝ).symm row)) := by
            rw [outerWeightNormalProjection_eq_sub]
    _ = (EuclideanSpace.equiv (Fin r) ℝ) ((EuclideanSpace.equiv (Fin r) ℝ).symm row) -
        (EuclideanSpace.equiv (Fin r) ℝ)
          (outerWeightTangentialProjection r V ((EuclideanSpace.equiv (Fin r) ℝ).symm row)) := by
            rw [map_sub]
    _ = row - (EuclideanSpace.equiv (Fin r) ℝ)
        (outerWeightTangentialProjection r V ((EuclideanSpace.equiv (Fin r) ℝ).symm row)) := by
            rw [(EuclideanSpace.equiv (Fin r) ℝ).apply_symm_apply]
    _ = row - (outerWeightStarProjectionMatrix r V).mulVec row := by
            rw [outerWeightStarProjectionMatrix_mulVec]

theorem outerWeightNormalProjectionMatrix_eq_one_sub (r : ℕ)
    (V : Submodule ℝ (OuterWeightRowEuclideanSpace r)) :
    outerWeightNormalProjectionMatrix r V = 1 - outerWeightStarProjectionMatrix r V := by
  rw [Matrix.ext_iff_mulVec]
  intro row
  rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  exact outerWeightNormalProjectionMatrix_mulVec_eq_sub r V row

end

end MMNNTrain
