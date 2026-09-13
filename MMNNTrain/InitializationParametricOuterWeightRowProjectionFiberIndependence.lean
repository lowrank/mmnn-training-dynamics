import MMNNTrain.InitializationFixedSubspaceOuterWeightProjectionIndependence
import MMNNTrain.InitializationParametricOuterWeightRowMatrixPairConditionalLaw

/-!
Fiberwise independence for a measurable pair kernel whose two matrices realize
the orthogonal projections onto a deterministic subspace after the environment
is frozen.  No assertion is made here about conditional independence for an
adaptive, random subspace.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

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

/-- At each frozen environment, a measurable matrix pair which realizes the
two star projections has independent coordinates under its conditional-kernel
fiber.  The subspace selector itself is deliberately not required measurable. -/
theorem initializationOuterWeightRowParametricMatrixPairConditionalKernel_fiber_indepFun_of_starProjection
    {n r : ℕ} (k : Fin n)
    (P Q : ((Finset.univ \ initializationOuterWeightRowCoordinates n r k :
      Finset (InitializationCoordinate n r)) → ℝ) → Matrix (Fin r) (Fin r) ℝ)
    (hP : Measurable P) (hQ : Measurable Q)
    (V : ((Finset.univ \ initializationOuterWeightRowCoordinates n r k :
      Finset (InitializationCoordinate n r)) → ℝ) →
      Submodule ℝ (OuterWeightRowEuclideanSpace r))
    (hProjection : ∀ e row,
      outerWeightRowParametricMatrixPairFunctional r P Q (e, row) =
        ((EuclideanSpace.equiv (Fin r) ℝ)
          (outerWeightTangentialProjection r (V e)
            ((EuclideanSpace.equiv (Fin r) ℝ).symm row)),
          (EuclideanSpace.equiv (Fin r) ℝ)
            (outerWeightNormalProjection r (V e)
              ((EuclideanSpace.equiv (Fin r) ℝ).symm row))))
    (e : (Finset.univ \ initializationOuterWeightRowCoordinates n r k :
      Finset (InitializationCoordinate n r)) → ℝ) :
    IndepFun Prod.fst Prod.snd
      (initializationOuterWeightRowParametricMatrixPairConditionalKernel n r k P Q e) := by
  rw [initializationOuterWeightRowParametricMatrixPairConditionalKernel_apply n r k P Q hP hQ e]
  let X : (InitializationCoordinate n r → ℝ) → Fin r → ℝ := fun z =>
    (EuclideanSpace.equiv (Fin r) ℝ)
      (outerWeightTangentialProjection r (V e)
        (initializationOuterWeightRowEuclideanVector n r k z))
  let Y : (InitializationCoordinate n r → ℝ) → Fin r → ℝ := fun z =>
    (EuclideanSpace.equiv (Fin r) ℝ)
      (outerWeightNormalProjection r (V e)
        (initializationOuterWeightRowEuclideanVector n r k z))
  have hEquiv : Measurable (EuclideanSpace.equiv (Fin r) ℝ) :=
    Continuous.measurable (EuclideanSpace.equiv (Fin r) ℝ).continuous
  have hRawRow : Measurable (initializationOuterWeightRowVector n r k) := by
    unfold initializationOuterWeightRowVector
    exact measurable_pi_lambda _ fun i => measurable_pi_apply _
  have hRow : Measurable (initializationOuterWeightRowEuclideanVector n r k) := by
    unfold initializationOuterWeightRowEuclideanVector
    exact (EuclideanSpace.equiv (Fin r) ℝ).symm.continuous.measurable.comp hRawRow
  have hX : Measurable X := by
    dsimp only [X]
    exact hEquiv.comp ((outerWeightTangentialProjection r (V e)).continuous.measurable.comp hRow)
  have hY : Measurable Y := by
    dsimp only [Y]
    exact hEquiv.comp ((outerWeightNormalProjection r (V e)).continuous.measurable.comp hRow)
  have hXY : IndepFun X Y
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
    simpa only [X, Y, Function.comp_def] using
      (initializationOuterWeightTangentialNormal_indepFun k (V e)).comp hEquiv hEquiv
  have hPair : (fun z : InitializationCoordinate n r → ℝ =>
      outerWeightRowParametricMatrixPairFunctional r P Q
        (e, initializationOuterWeightRowVector n r k z)) =
      fun z => (X z, Y z) := by
    funext z
    simpa only [X, Y, initializationOuterWeightRowEuclideanVector] using
      hProjection e (initializationOuterWeightRowVector n r k z)
  rw [hPair]
  exact indepFun_fst_snd_map_pair _ X Y hX hY hXY

end

end MMNNTrain
