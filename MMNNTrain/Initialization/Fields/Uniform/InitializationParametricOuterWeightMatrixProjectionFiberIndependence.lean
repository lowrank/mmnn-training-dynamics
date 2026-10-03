import MMNNTrain.Initialization.Reference.InitializationFixedSubspaceAllOuterWeightMatrixIndependence
import MMNNTrain.Initialization.Fields.Uniform.InitializationParametricOuterWeightMatrixPairConditionalLaw

/-!
Fiberwise independence for an all-row parametric projection pair once its
environment is frozen and its coordinate action is identified with the two
orthogonal projections of a fixed subspace.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

abbrev OuterWeightMatrixCoordinateEnvironment (n r : ℕ) :=
  (Finset.univ \ initializationOuterWeightCoordinates n r :
    Finset (InitializationCoordinate n r)) → ℝ

private theorem indepFun_fst_snd_map_pair {Ω A B : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure Ω) [IsFiniteMeasure μ] (X : Ω → A) (Y : Ω → B)
    (hX : Measurable X) (hY : Measurable Y) (hXY : IndepFun X Y μ) :
    IndepFun Prod.fst Prod.snd (μ.map fun ω => (X ω, Y ω)) := by
  have hPair : Measurable (fun ω => (X ω, Y ω)) := hX.prodMk hY
  rw [indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)]
  calc
    (μ.map (fun ω => (X ω, Y ω))).map (fun p => (p.1, p.2)) =
        μ.map (fun ω => (X ω, Y ω)) := by
          rw [Measure.map_map (by fun_prop) hPair]
          rfl
    _ = (μ.map X).prod (μ.map Y) :=
      hXY.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable
    _ = ((μ.map (fun ω => (X ω, Y ω))).map Prod.fst).prod
        ((μ.map (fun ω => (X ω, Y ω))).map Prod.snd) := by
          congr 1
          · rw [Measure.map_map measurable_fst hPair]
            rfl
          · rw [Measure.map_map measurable_snd hPair]
            rfl

/-- At each frozen environment, a matrix pair realizing the tangential and normal
coordinate actions has independent all-row components in its conditional fiber. -/
theorem initializationOuterWeightMatrixPairConditionalKernel_fiber_indepFun_of_starProjection
    {n r : ℕ}
    (P Q : OuterWeightMatrixCoordinateEnvironment n r → Matrix (Fin r) (Fin r) ℝ)
    (hP : Measurable P) (hQ : Measurable Q)
    (V : OuterWeightMatrixCoordinateEnvironment n r →
      Submodule ℝ (OuterWeightRowEuclideanSpace r))
    (hProjection : ∀ e row,
      outerWeightMatrixParametricMatrixPairFunctional n r P Q (e, row) =
        (fun k => (EuclideanSpace.equiv (Fin r) ℝ)
          (outerWeightTangentialProjection r (V e)
            ((EuclideanSpace.equiv (Fin r) ℝ).symm (row k))),
          fun k => (EuclideanSpace.equiv (Fin r) ℝ)
            (outerWeightNormalProjection r (V e)
              ((EuclideanSpace.equiv (Fin r) ℝ).symm (row k)))))
    (e : OuterWeightMatrixCoordinateEnvironment n r) :
    IndepFun Prod.fst Prod.snd
      (initializationOuterWeightMatrixParametricMatrixPairConditionalKernel n r P Q e) := by
  rw [initializationOuterWeightMatrixParametricMatrixPairConditionalKernel_apply n r P Q hP hQ e]
  let X : (InitializationCoordinate n r → ℝ) → Fin n → Fin r → ℝ := fun z k =>
    (EuclideanSpace.equiv (Fin r) ℝ)
      (outerWeightTangentialProjection r (V e)
        (initializationOuterWeightRowEuclideanVector n r k z))
  let Y : (InitializationCoordinate n r → ℝ) → Fin n → Fin r → ℝ := fun z k =>
    (EuclideanSpace.equiv (Fin r) ℝ)
      (outerWeightNormalProjection r (V e)
        (initializationOuterWeightRowEuclideanVector n r k z))
  have hRawRow : ∀ k : Fin n,
      Measurable (initializationOuterWeightRowEuclideanVector n r k) := by
    intro k
    unfold initializationOuterWeightRowEuclideanVector
    exact (EuclideanSpace.equiv (Fin r) ℝ).symm.continuous.measurable.comp
      (measurable_pi_lambda _ fun i => measurable_pi_apply _)
  have hEquiv : Measurable (EuclideanSpace.equiv (Fin r) ℝ) :=
    (EuclideanSpace.equiv (Fin r) ℝ).continuous.measurable
  have hX : Measurable X := by
    dsimp only [X]
    refine measurable_pi_lambda _ fun k =>
      hEquiv.comp ((outerWeightTangentialProjection r (V e)).continuous.measurable.comp
        (hRawRow k))
  have hY : Measurable Y := by
    dsimp only [Y]
    refine measurable_pi_lambda _ fun k =>
      hEquiv.comp ((outerWeightNormalProjection r (V e)).continuous.measurable.comp
        (hRawRow k))
  have hXY : IndepFun X Y
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
    simpa only [X, Y] using
      initializationOuterWeightTangentialNormalMatrix_indepFun n r (V e)
  have hPair : (fun z : InitializationCoordinate n r → ℝ =>
      outerWeightMatrixParametricMatrixPairFunctional n r P Q
        (e, initializationOuterWeightMatrix n r z)) =
      fun z => (X z, Y z) := by
    funext z
    rw [hProjection e (initializationOuterWeightMatrix n r z)]
    rfl
  rw [hPair]
  exact indepFun_fst_snd_map_pair _ X Y hX hY hXY

end

end MMNNTrain
