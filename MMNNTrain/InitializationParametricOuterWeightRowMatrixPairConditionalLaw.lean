import MMNNTrain.InitializationParametricOuterWeightRowMatrixConditionalLaw

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

def outerWeightRowParametricMatrixPairFunctional {E : Type*} (r : ℕ)
    (P Q : E → Matrix (Fin r) (Fin r) ℝ) :
    E × (Fin r → ℝ) → (Fin r → ℝ) × (Fin r → ℝ) :=
  fun er =>
    (fun i => ∑ j, P er.1 i j * er.2 j,
      fun i => ∑ j, Q er.1 i j * er.2 j)

theorem measurable_outerWeightRowParametricMatrixPairFunctional
    {E : Type*} [MeasurableSpace E] (r : ℕ)
    (P Q : E → Matrix (Fin r) (Fin r) ℝ) (hP : Measurable P) (hQ : Measurable Q) :
    Measurable (outerWeightRowParametricMatrixPairFunctional r P Q) := by
  unfold outerWeightRowParametricMatrixPairFunctional
  apply Measurable.prodMk
  · refine measurable_pi_lambda _ ?_
    intro i
    apply Finset.measurable_sum
    intro j _
    exact ((hP.eval_matrix.comp measurable_fst).mul
      ((measurable_pi_apply j).comp measurable_snd))
  · refine measurable_pi_lambda _ ?_
    intro i
    apply Finset.measurable_sum
    intro j _
    exact ((hQ.eval_matrix.comp measurable_fst).mul
      ((measurable_pi_apply j).comp measurable_snd))

def initializationOuterWeightRowParametricMatrixPairConditionalKernel
    (n r : ℕ) (k : Fin n)
    (P Q : ((Finset.univ \ initializationOuterWeightRowCoordinates n r k :
      Finset (InitializationCoordinate n r)) → ℝ) → Matrix (Fin r) (Fin r) ℝ) :
    Kernel ((Finset.univ \ initializationOuterWeightRowCoordinates n r k :
      Finset (InitializationCoordinate n r)) → ℝ) ((Fin r → ℝ) × (Fin r → ℝ)) :=
  ((Kernel.id ×ₖ Kernel.const _
    ((initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
      (initializationOuterWeightRowVector n r k))).map
    (outerWeightRowParametricMatrixPairFunctional r P Q))

theorem initialization_outerWeightRowParametricMatrixPairFunctional_hasCondDistrib
    (n r : ℕ) (k : Fin n)
    (P Q : ((Finset.univ \ initializationOuterWeightRowCoordinates n r k :
      Finset (InitializationCoordinate n r)) → ℝ) → Matrix (Fin r) (Fin r) ℝ)
    (hP : Measurable P) (hQ : Measurable Q) :
    HasCondDistrib
      (fun z : InitializationCoordinate n r → ℝ =>
        outerWeightRowParametricMatrixPairFunctional r P Q
          (outerWeightRowEnvironmentTuple n r k z,
            initializationOuterWeightRowVector n r k z))
      (outerWeightRowEnvironmentTuple n r k)
      (initializationOuterWeightRowParametricMatrixPairConditionalKernel n r k P Q)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  exact IndepFun.hasCondDistrib_parametric_map
    (initialization_outerWeightRowVector_indepFun_environment n r k)
    (by
      unfold outerWeightRowEnvironmentTuple
      exact measurable_pi_lambda _
        (fun j => measurable_pi_apply (j : InitializationCoordinate n r)))
    (by
      unfold initializationOuterWeightRowVector
      exact measurable_pi_lambda _ (fun i => measurable_pi_apply _))
    (outerWeightRowParametricMatrixPairFunctional r P Q)
    (measurable_outerWeightRowParametricMatrixPairFunctional r P Q hP hQ)

theorem initializationOuterWeightRowParametricMatrixPairConditionalKernel_apply
    (n r : ℕ) (k : Fin n)
    (P Q : ((Finset.univ \ initializationOuterWeightRowCoordinates n r k :
      Finset (InitializationCoordinate n r)) → ℝ) → Matrix (Fin r) (Fin r) ℝ)
    (hP : Measurable P) (hQ : Measurable Q)
    (e : (Finset.univ \ initializationOuterWeightRowCoordinates n r k :
      Finset (InitializationCoordinate n r)) → ℝ) :
    initializationOuterWeightRowParametricMatrixPairConditionalKernel n r k P Q e =
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
        (fun z => outerWeightRowParametricMatrixPairFunctional r P Q
          (e, initializationOuterWeightRowVector n r k z)) := by
  unfold initializationOuterWeightRowParametricMatrixPairConditionalKernel
  rw [Kernel.map_apply _
    (measurable_outerWeightRowParametricMatrixPairFunctional r P Q hP hQ),
    Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod]
  have hmk : Measurable (fun row : Fin r → ℝ => (e, row)) :=
    measurable_const.prodMk measurable_id
  have hfun := measurable_outerWeightRowParametricMatrixPairFunctional r P Q hP hQ
  have hrow : Measurable (initializationOuterWeightRowVector n r k) := by
    unfold initializationOuterWeightRowVector
    exact measurable_pi_lambda _ fun i => measurable_pi_apply _
  rw [Measure.map_map hfun hmk]
  rw [Measure.map_map (hfun.comp hmk) hrow]
  rfl

theorem initializationOuterWeightRowParametricMatrixPairConditionalKernel_hasGaussianLaw
    (n r : ℕ) (k : Fin n)
    (P Q : ((Finset.univ \ initializationOuterWeightRowCoordinates n r k :
      Finset (InitializationCoordinate n r)) → ℝ) → Matrix (Fin r) (Fin r) ℝ)
    (hP : Measurable P) (hQ : Measurable Q)
    (e : (Finset.univ \ initializationOuterWeightRowCoordinates n r k :
      Finset (InitializationCoordinate n r)) → ℝ) :
    HasGaussianLaw id
      (initializationOuterWeightRowParametricMatrixPairConditionalKernel n r k P Q e) := by
  rw [initializationOuterWeightRowParametricMatrixPairConditionalKernel_apply
    n r k P Q hP hQ e]
  let L : (Fin r → ℝ) →L[ℝ] ((Fin r → ℝ) × (Fin r → ℝ)) :=
    ⟨(Matrix.toLin' (P e)).prod (Matrix.toLin' (Q e)),
      ((Matrix.toLin' (P e)).prod (Matrix.toLin' (Q e))).continuous_of_finiteDimensional⟩
  have hGaussian := (initialization_outerWeightRowVector_hasGaussianLaw n r k).map_fun L
  refine ⟨?_⟩
  rw [Measure.map_id]
  have hmap :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (fun z => outerWeightRowParametricMatrixPairFunctional r P Q
            (e, initializationOuterWeightRowVector n r k z)) =
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (L ∘ initializationOuterWeightRowVector n r k) := by
    apply Measure.map_congr
    filter_upwards with z
    apply Prod.ext <;> funext i
    · simp only [Function.comp_apply, L, Matrix.toLin'_apply']
      rfl
    · simp only [Function.comp_apply, L, Matrix.toLin'_apply']
      rfl
  rw [hmap]
  exact hGaussian.isGaussian_map

end

end MMNNTrain
