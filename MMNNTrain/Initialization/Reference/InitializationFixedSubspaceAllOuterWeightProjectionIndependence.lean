import MMNNTrain.Initialization.Reference.InitializationFixedSubspaceOuterWeightProjectionIndependence

/-!
Independence interfaces for fixed-subspace projections of distinct initialized
outer rows.  The subspace is deterministic throughout this file.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

private theorem initializationOuterWeightRowCoordinates_disjoint_of_ne {n r : ℕ}
    (k l : Fin n) (hkl : k ≠ l) :
    Disjoint (initializationOuterWeightRowCoordinates n r k)
      (initializationOuterWeightRowCoordinates n r l) := by
  rw [Finset.disjoint_left]
  intro x hxk hxl
  rcases Finset.mem_image.mp hxk with ⟨i, -, hi⟩
  rcases Finset.mem_image.mp hxl with ⟨j, -, hj⟩
  apply hkl
  have h : InitializationCoordinate.outerWeight k i = InitializationCoordinate.outerWeight l j :=
    hi.trans hj.symm
  injection h

private theorem measurable_initializationOuterWeightRowSubtupleToEuclidean
    (n r : ℕ) (k : Fin n) :
    Measurable ((EuclideanSpace.equiv (Fin r) ℝ).symm ∘
      initializationOuterWeightRowSubtupleToVector n r k) := by
  apply (EuclideanSpace.equiv (Fin r) ℝ).symm.continuous.measurable.comp
  change Measurable (fun a : initializationOuterWeightRowCoordinates n r k → ℝ =>
    fun i : Fin r => a (initializationOuterWeightRowCoordinate n r k i))
  exact measurable_pi_lambda _
    (fun i => measurable_pi_apply (initializationOuterWeightRowCoordinate n r k i))

/-- Distinct initialized outer rows are independent as Euclidean Gaussian
vectors. -/
theorem initializationOuterWeightRowEuclideanVector_indepFun_of_ne {n r : ℕ}
    (k l : Fin n) (hkl : k ≠ l) :
    IndepFun (initializationOuterWeightRowEuclideanVector n r k)
      (initializationOuterWeightRowEuclideanVector n r l)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  have h := (initialization_iIndepFun n r).indepFun_finset
    (initializationOuterWeightRowCoordinates n r k)
    (initializationOuterWeightRowCoordinates n r l)
    (initializationOuterWeightRowCoordinates_disjoint_of_ne k l hkl)
    (fun q => measurable_pi_apply (q : InitializationCoordinate n r))
  let h' := h.comp (measurable_initializationOuterWeightRowSubtupleToEuclidean n r k)
    (measurable_initializationOuterWeightRowSubtupleToEuclidean n r l)
  refine h'.congr (Filter.Eventually.of_forall ?_) (Filter.Eventually.of_forall ?_)
  · intro z
    change (EuclideanSpace.equiv (Fin r) ℝ).symm
      (initializationOuterWeightRowSubtupleToVector n r k (fun i => z i)) =
      (EuclideanSpace.equiv (Fin r) ℝ).symm (initializationOuterWeightRowVector n r k z)
    congr 1
  · intro z
    change (EuclideanSpace.equiv (Fin r) ℝ).symm
      (initializationOuterWeightRowSubtupleToVector n r l (fun i => z i)) =
      (EuclideanSpace.equiv (Fin r) ℝ).symm (initializationOuterWeightRowVector n r l z)
    congr 1

/-- Fixed tangential and normal images from distinct initialized outer rows
are independent. -/
theorem initializationOuterWeightTangentialNormal_crossRow_indepFun_of_ne {n r : ℕ}
    (k l : Fin n) (hkl : k ≠ l) (V : Submodule ℝ (OuterWeightRowEuclideanSpace r)) :
    IndepFun
      (fun z => outerWeightTangentialProjection r V
        (initializationOuterWeightRowEuclideanVector n r k z))
      (fun z => outerWeightNormalProjection r V
        (initializationOuterWeightRowEuclideanVector n r l z))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  exact (initializationOuterWeightRowEuclideanVector_indepFun_of_ne k l hkl).comp
    (outerWeightTangentialProjection r V).continuous.measurable
    (outerWeightNormalProjection r V).continuous.measurable

end

end MMNNTrain
