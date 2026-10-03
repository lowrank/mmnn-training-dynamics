import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightEnvironmentHiddenTaylorGramSelector
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightNormalProjectionCoordinateTrace

/-!
Measurable finite coordinate charts for the normal complement of the
environment-selected hidden-Taylor phase space.

The trace argument supplies five good coordinates pointwise.  This file keeps
the coordinates fixed within each chart and takes their finite union, so a
later conditional-probability argument never conditions on an adaptively
chosen coordinate tuple.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The diagonal coordinate mass of the measurable normal projector. -/
def outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateMass (n r M : ℕ)
    (e : OuterWeightMatrixEnvironment n r) (i : Fin r) : ℝ :=
  (outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M e) i i

/-- The diagonal matrix mass is the squared norm of the corresponding normal
coordinate projection. -/
theorem outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateMass_eq_normSq
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (i : Fin r) :
    outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateMass n r M e i =
      ‖outerWeightNormalProjection r
        (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e)
        (EuclideanSpace.basisFun (Fin r) ℝ i)‖ ^ 2 := by
  let V := outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e
  let b := EuclideanSpace.basisFun (Fin r) ℝ i
  let N := outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M
  have haction : (N e).toEuclideanLin b = outerWeightNormalProjection r V b := by
    rw [outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix_toEuclideanLin_eq,
      outerWeightNormalProjection_eq_sub]
    rfl
  calc
    outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateMass n r M e i =
        inner ℝ b ((N e).toEuclideanLin b) := by
          symm
          change inner ℝ (EuclideanSpace.basisFun (Fin r) ℝ i)
              (Matrix.toEuclideanLin
                (outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M e)
                (EuclideanSpace.basisFun (Fin r) ℝ i)) = _
          rw [EuclideanSpace.basisFun_inner, EuclideanSpace.basisFun_apply,
            Matrix.ofLp_toLpLin, PiLp.ofLp_single, Matrix.toLin'_apply',
            Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
          rfl
    _ = inner ℝ b (outerWeightNormalProjection r V b) := by rw [haction]
    _ = inner ℝ (outerWeightNormalProjection r V b) b := real_inner_comm _ _
    _ = ‖outerWeightNormalProjection r V b‖ ^ 2 := by
      symm
      exact norm_sq_outerWeightNormalProjection_basisFun_eq_inner r V i

/-- The normal coordinate mass is measurable in the exposed environment. -/
theorem measurable_outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateMass
    (n r M : ℕ) (i : Fin r) :
    Measurable (fun e ↦
      outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateMass n r M e i) := by
  simpa only [outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateMass] using
    Measurable.eval_matrix (i := i) (j := i)
      (measurable_outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M)

/-- The chart on which a fixed five-tuple of coordinates has normal mass
strictly above one half. -/
def outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChart (n r M : ℕ)
    (a : Fin 5 → Fin r) : Set (OuterWeightMatrixEnvironment n r) :=
  {e | ∀ i, (1 / 2 : ℝ) <
    outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateMass n r M e (a i)}

/-- Every fixed normal-coordinate chart is measurable. -/
theorem measurableSet_outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChart
    (n r M : ℕ) (a : Fin 5 → Fin r) :
    MeasurableSet (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChart n r M a) := by
  rw [show outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChart n r M a = ⋂ i : Fin 5,
    (fun e ↦ outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateMass n r M e (a i)) ⁻¹'
      Ioi (1 / 2 : ℝ) by
        ext e
        simp only [outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChart,
          Set.mem_iInter, Set.mem_preimage, Set.mem_Ioi, Set.mem_ofPred_eq]]
  apply MeasurableSet.iInter
  intro i
  exact measurableSet_Ioi.preimage
    (measurable_outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateMass n r M (a i))

/-- Above the rank threshold, the finite family of fixed coordinate charts
covers every environment.  This is the measurable replacement for choosing
five normal coordinates adaptively. -/
theorem univ_subset_iUnion_outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChart
    (n r M : ℕ) (hrank : 2 * (M + 3) < r) :
    (Set.univ : Set (OuterWeightMatrixEnvironment n r)) ⊆
      ⋃ a : Fin 5 → Fin r,
        outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChart n r M a := by
  intro e _
  obtain ⟨a, _, hfloor⟩ :=
    exists_injective_outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinates n r M e hrank
  apply Set.mem_iUnion.2
  refine ⟨a, ?_⟩
  change ∀ i, (1 / 2 : ℝ) <
    outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateMass n r M e (a i)
  intro i
  rw [outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateMass_eq_normSq]
  exact hfloor i

end

end MMNNTrain
