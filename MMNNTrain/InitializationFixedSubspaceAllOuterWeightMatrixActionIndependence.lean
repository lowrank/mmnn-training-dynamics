import MMNNTrain.InitializationFixedSubspaceAllOuterWeightMatrixIndependence

/-!
Independence of the two matrix-valued actions of the fixed-subspace outer-row
projections.  The componentwise theorem is transported back from coordinates
to the native Euclidean row space by the measurable inverse equivalence.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

private def outerWeightRowCoordinateToEuclidean (n r : ℕ) :
    (Fin n → Fin r → ℝ) → Fin n → OuterWeightRowEuclideanSpace r :=
  fun a k => (EuclideanSpace.equiv (Fin r) ℝ).symm (a k)

private theorem measurable_outerWeightRowCoordinateToEuclidean (n r : ℕ) :
    Measurable (outerWeightRowCoordinateToEuclidean n r) := by
  refine measurable_pi_lambda _ fun k => ?_
  exact (EuclideanSpace.equiv (Fin r) ℝ).symm.continuous.measurable.comp
    (measurable_pi_apply k)

/-- The fixed-subspace tangential and normal matrix actions are independent in
their native `Fin n → OuterWeightRowEuclideanSpace r` codomain. -/
theorem initializationOuterWeightTangentialNormalMatrixProjection_indepFun
    (n r : ℕ) (V : Submodule ℝ (OuterWeightRowEuclideanSpace r)) :
    IndepFun
      (fun z => outerWeightTangentialMatrixProjection n r V
        (initializationOuterWeightMatrixVector n r z))
      (fun z => outerWeightNormalMatrixProjection n r V
        (initializationOuterWeightMatrixVector n r z))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  have h := (initializationOuterWeightTangentialNormalMatrix_indepFun n r V).comp
    (measurable_outerWeightRowCoordinateToEuclidean n r)
    (measurable_outerWeightRowCoordinateToEuclidean n r)
  have hTangential :
      (fun z => outerWeightRowCoordinateToEuclidean n r
        (fun (k : Fin n) => (EuclideanSpace.equiv (Fin r) ℝ)
          (outerWeightTangentialProjection r V
            (initializationOuterWeightRowEuclideanVector n r k z)))) =
        (fun z => outerWeightTangentialMatrixProjection n r V
          (initializationOuterWeightMatrixVector n r z)) := by
    funext z
    funext k
    rfl
  have hNormal :
      (fun z => outerWeightRowCoordinateToEuclidean n r
        (fun (k : Fin n) => (EuclideanSpace.equiv (Fin r) ℝ)
          (outerWeightNormalProjection r V
            (initializationOuterWeightRowEuclideanVector n r k z)))) =
        (fun z => outerWeightNormalMatrixProjection n r V
          (initializationOuterWeightMatrixVector n r z)) := by
    funext z
    funext k
    rfl
  have hTangential' :
      outerWeightRowCoordinateToEuclidean n r ∘
          (fun z k => (EuclideanSpace.equiv (Fin r) ℝ)
            (outerWeightTangentialProjection r V
              (initializationOuterWeightRowEuclideanVector n r k z))) =
        (fun z => outerWeightTangentialMatrixProjection n r V
          (initializationOuterWeightMatrixVector n r z)) := by
    simpa only [Function.comp_def] using hTangential
  have hNormal' :
      outerWeightRowCoordinateToEuclidean n r ∘
          (fun z k => (EuclideanSpace.equiv (Fin r) ℝ)
            (outerWeightNormalProjection r V
              (initializationOuterWeightRowEuclideanVector n r k z))) =
        (fun z => outerWeightNormalMatrixProjection n r V
          (initializationOuterWeightMatrixVector n r z)) := by
    simpa only [Function.comp_def] using hNormal
  rw [hTangential', hNormal'] at h
  exact h

end

end MMNNTrain
