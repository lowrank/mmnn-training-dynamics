import MMNNTrain.Initialization.Reference.InitializationFixedSubspaceAllOuterWeightComponentIndependence

/-!
Independence of the complete tangential and normal outer-weight matrix fields
for one frozen subspace.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The complete coordinate tangential and normal outer matrix fields are independent
for a fixed row subspace. -/
theorem initializationOuterWeightTangentialNormalMatrix_indepFun
    (n r : ℕ) (V : Submodule ℝ (OuterWeightRowEuclideanSpace r)) :
    IndepFun
      (fun z k => (EuclideanSpace.equiv (Fin r) ℝ)
        (outerWeightTangentialProjection r V
          (initializationOuterWeightRowEuclideanVector n r k z)))
      (fun z k => (EuclideanSpace.equiv (Fin r) ℝ)
        (outerWeightNormalProjection r V
          (initializationOuterWeightRowEuclideanVector n r k z)))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  let S : Finset (Fin 2 × Fin n) :=
    Finset.univ.image (fun k : Fin n => (0, k))
  let T : Finset (Fin 2 × Fin n) :=
    Finset.univ.image (fun k : Fin n => (1, k))
  have hST : Disjoint S T := by
    simp [S, T, Finset.disjoint_left]
  have hRow : ∀ k : Fin n,
      Measurable (initializationOuterWeightRowEuclideanVector n r k) := by
    intro k
    unfold initializationOuterWeightRowEuclideanVector
    exact (EuclideanSpace.equiv (Fin r) ℝ).symm.continuous.measurable.comp
      (measurable_pi_lambda _ fun i => measurable_pi_apply _)
  have hComponent : ∀ p : Fin 2 × Fin n,
      Measurable (initializationOuterWeightTangentialNormalComponent n r V p) := by
    rintro ⟨s, k⟩
    unfold initializationOuterWeightTangentialNormalComponent
    exact (outerWeightTangentialNormalComponentProjection r V s).continuous.measurable.comp
      (hRow k)
  have hGrouped := iIndepFun.indepFun_finset S T hST
    (initializationOuterWeightTangentialNormalComponent_iIndepFun n r V) hComponent
  let tangentialCoordinates : (S → OuterWeightRowEuclideanSpace r) →
      (Fin n → Fin r → ℝ) := fun a k =>
    (EuclideanSpace.equiv (Fin r) ℝ) (a ⟨(0, k), by simp [S]⟩)
  let normalCoordinates : (T → OuterWeightRowEuclideanSpace r) →
      (Fin n → Fin r → ℝ) := fun a k =>
    (EuclideanSpace.equiv (Fin r) ℝ) (a ⟨(1, k), by simp [T]⟩)
  have hTangentialCoordinates : Measurable tangentialCoordinates := by
    dsimp [tangentialCoordinates]
    refine measurable_pi_lambda _ fun k => ?_
    exact (EuclideanSpace.equiv (Fin r) ℝ).continuous.measurable.comp
      (measurable_pi_apply (⟨(0, k), by simp [S]⟩ : S))
  have hNormalCoordinates : Measurable normalCoordinates := by
    dsimp [normalCoordinates]
    refine measurable_pi_lambda _ fun k => ?_
    exact (EuclideanSpace.equiv (Fin r) ℝ).continuous.measurable.comp
      (measurable_pi_apply (⟨(1, k), by simp [T]⟩ : T))
  refine (hGrouped.comp hTangentialCoordinates hNormalCoordinates).congr
    (Filter.Eventually.of_forall ?_) (Filter.Eventually.of_forall ?_)
  · intro z
    funext k
    simp [Function.comp_apply, tangentialCoordinates,
      initializationOuterWeightTangentialNormalComponent,
      outerWeightTangentialNormalComponentProjection]
  · intro z
    funext k
    simp [Function.comp_apply, normalCoordinates,
      initializationOuterWeightTangentialNormalComponent,
      outerWeightTangentialNormalComponentProjection]

end

end MMNNTrain
