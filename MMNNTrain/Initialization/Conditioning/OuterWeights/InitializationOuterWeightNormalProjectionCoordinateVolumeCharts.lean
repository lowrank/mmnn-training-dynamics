import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightNormalProjectionCoordinateChartSchurMargin

/-!
Measurable fixed coordinate-volume charts for the hidden-Taylor normal space.

For a fixed five-coordinate tuple, the determinant of the Gram matrix of its
normal projections is a measurable environment quantity.  A later volume
selection argument must prove a uniform lower threshold whose finite charts
cover the relevant environments.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped Matrix

noncomputable section

/-- A fixed covector's normal component is measurable in the exposed
environment.  This public form is used by normal-coordinate volume charts. -/
theorem measurable_outerWeightMatrixEnvironmentHiddenTaylorNormalProjection_apply
    (n r M : ℕ) (u : Fin r → ℝ) :
    Measurable (fun e : OuterWeightMatrixEnvironment n r ↦
      outerWeightNormalProjection r
        (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e)
        ((EuclideanSpace.equiv (Fin r) ℝ).symm u)) := by
  let N := outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M
  let f : OuterWeightMatrixEnvironment n r → Fin r → ℝ := fun e ↦ (N e).mulVec u
  have hN : Measurable N :=
    measurable_outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M
  have hf : Measurable f := by
    refine measurable_pi_lambda _ fun i ↦ ?_
    change Measurable (fun e ↦ ∑ j, N e i j * u j)
    apply Finset.measurable_sum
    intro j _
    exact (hN.eval_matrix (i := i) (j := j)).mul measurable_const
  have heq : (fun e : OuterWeightMatrixEnvironment n r ↦
      outerWeightNormalProjection r
        (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e)
        ((EuclideanSpace.equiv (Fin r) ℝ).symm u)) =
      fun e ↦ (EuclideanSpace.equiv (Fin r) ℝ).symm (f e) := by
    funext e
    apply (EuclideanSpace.equiv (Fin r) ℝ).injective
    have hright : (EuclideanSpace.equiv (Fin r) ℝ)
        ((EuclideanSpace.equiv (Fin r) ℝ).symm (f e)) = f e :=
      (EuclideanSpace.equiv (Fin r) ℝ).apply_symm_apply _
    rw [hright]
    change (EuclideanSpace.equiv (Fin r) ℝ)
        (outerWeightNormalProjection r
          (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e)
          ((EuclideanSpace.equiv (Fin r) ℝ).symm u)) =
      (N e).mulVec u
    symm
    dsimp only [N]
    rw [outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix_eq_normalProjectionMatrix,
      outerWeightNormalProjectionMatrix_mulVec]
  rw [heq]
  exact (EuclideanSpace.equiv (Fin r) ℝ).symm.toContinuousLinearMap.continuous.measurable.comp hf

/-- The Gram matrix of the five normal-projected coordinate covectors. -/
def outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateGram
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (a : Fin 5 → Fin r) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.gram ℝ (fun i ↦
    outerWeightNormalProjection r
      (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e)
      (EuclideanSpace.basisFun (Fin r) ℝ (a i)))

/-- The fixed normal-coordinate Gram is measurable in the exposed
environment. -/
theorem measurable_outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateGram
    (n r M : ℕ) (a : Fin 5 → Fin r) :
    Measurable (fun e ↦
      outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateGram n r M e a) := by
  have hnormal (i : Fin 5) :
      Measurable (fun e : OuterWeightMatrixEnvironment n r ↦
        outerWeightNormalProjection r
          (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e)
          (EuclideanSpace.basisFun (Fin r) ℝ (a i))) := by
    have h := measurable_outerWeightMatrixEnvironmentHiddenTaylorNormalProjection_apply n r M
      ((EuclideanSpace.equiv (Fin r) ℝ)
        (EuclideanSpace.basisFun (Fin r) ℝ (a i)))
    convert h using 1
    funext e
    rw [(EuclideanSpace.equiv (Fin r) ℝ).symm_apply_apply]
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  exact continuous_inner.measurable2 (hnormal i) (hnormal j)

/-- The normal-coordinate Gram determinant is measurable. -/
theorem measurable_outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateGram_det
    (n r M : ℕ) (a : Fin 5 → Fin r) :
    Measurable (fun e ↦
      (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateGram n r M e a).det) := by
  let G := outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateGram n r M
  have hG : Measurable (fun e ↦ G e a) :=
    measurable_outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateGram n r M a
  simp_rw [Matrix.det_apply']
  apply Finset.measurable_sum
  intro sigma _
  exact measurable_const.mul <|
    Finset.measurable_prod (s := Finset.univ)
      (fun i _ ↦ hG.eval_matrix (i := sigma i) (j := i))

/-- The fixed chart on which a coordinate normal Gram has determinant at
least the supplied volume threshold. -/
def outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateVolumeChart
    (n r M : ℕ) (a : Fin 5 → Fin r) (gamma : ℝ) : Set (OuterWeightMatrixEnvironment n r) :=
  {e | gamma ≤
    (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateGram n r M e a).det}

/-- Every fixed normal-coordinate volume chart is measurable. -/
theorem measurableSet_outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateVolumeChart
    (n r M : ℕ) (a : Fin 5 → Fin r) (gamma : ℝ) :
    MeasurableSet
      (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateVolumeChart n r M a gamma) := by
  change MeasurableSet ((fun e ↦
    (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateGram n r M e a).det) ⁻¹' Ici gamma)
  exact measurableSet_Ici.preimage
    (measurable_outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateGram_det n r M a)

/-- The fixed coordinate-volume Gram is exactly the normal Gram occurring in
the conditional covariance factorization; the retained phase coordinate is
irrelevant to this factor. -/
theorem outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateGram_eq_candidateNormalGram
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r)
    (A : Fin n → Fin r → ℝ) (a : Fin 5 → Fin r) :
    outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateGram n r M e a =
      Matrix.gram ℝ (initializationEnvironmentDependentFrozenCandidateNormalCovectors n r M
        (outerWeightNormalCoordinateTuple r a) (e, A)) := by
  ext i j
  change inner ℝ
      (outerWeightNormalProjection r
        (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e)
        (EuclideanSpace.basisFun (Fin r) ℝ (a i)))
      (outerWeightNormalProjection r
        (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e)
        (EuclideanSpace.basisFun (Fin r) ℝ (a j))) =
    inner ℝ
      (initializationEnvironmentDependentFrozenCandidateNormalCovectors n r M
        (outerWeightNormalCoordinateTuple r a) (e, A) i)
      (initializationEnvironmentDependentFrozenCandidateNormalCovectors n r M
        (outerWeightNormalCoordinateTuple r a) (e, A) j)
  rw [initializationEnvironmentDependentFrozenCandidateNormalCovectors_coordinateTuple_eq,
    initializationEnvironmentDependentFrozenCandidateNormalCovectors_coordinateTuple_eq]

end

end MMNNTrain
