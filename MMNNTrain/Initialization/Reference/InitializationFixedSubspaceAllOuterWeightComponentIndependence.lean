import MMNNTrain.Initialization.Reference.InitializationFixedSubspaceAllOuterWeightProjectionGaussian
import MMNNTrain.Initialization.Reference.InitializationFixedSubspaceAllOuterWeightProjectionIndependence

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

def outerWeightTangentialNormalComponentProjection (r : ℕ)
    (V : Submodule ℝ (OuterWeightRowEuclideanSpace r)) (s : Fin 2) :
    OuterWeightRowEuclideanSpace r →L[ℝ] OuterWeightRowEuclideanSpace r :=
  if s = 0 then outerWeightTangentialProjection r V else outerWeightNormalProjection r V

def initializationOuterWeightTangentialNormalComponent (n r : ℕ)
    (V : Submodule ℝ (OuterWeightRowEuclideanSpace r)) (p : Fin 2 × Fin n)
    (z : InitializationCoordinate n r → ℝ) : OuterWeightRowEuclideanSpace r :=
  outerWeightTangentialNormalComponentProjection r V p.1
    (initializationOuterWeightRowEuclideanVector n r p.2 z)

def outerWeightTangentialNormalComponentFamilyAction (n r : ℕ)
    (V : Submodule ℝ (OuterWeightRowEuclideanSpace r)) :
    (Fin n × Fin r → ℝ) →L[ℝ] (Fin 2 × Fin n → OuterWeightRowEuclideanSpace r) :=
  ContinuousLinearMap.pi fun p =>
    (outerWeightTangentialNormalComponentProjection r V p.1).comp
      (outerWeightMatrixRowEuclideanMap n r p.2)

theorem initializationOuterWeightTangentialNormalComponent_family_hasGaussianLaw
    (n r : ℕ) (V : Submodule ℝ (OuterWeightRowEuclideanSpace r)) :
    HasGaussianLaw
      (fun z p => initializationOuterWeightTangentialNormalComponent n r V p z)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  change HasGaussianLaw
    (fun z => outerWeightTangentialNormalComponentFamilyAction n r V
      (initializationOuterWeightMatrixVector n r z)) _
  exact (initializationOuterWeightMatrixVector_hasGaussianLaw n r).map_fun
    (outerWeightTangentialNormalComponentFamilyAction n r V)

theorem initializationOuterWeightTangentialNormalComponent_iIndepFun
    (n r : ℕ) (V : Submodule ℝ (OuterWeightRowEuclideanSpace r)) :
    iIndepFun (fun p z => initializationOuterWeightTangentialNormalComponent n r V p z)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  refine HasGaussianLaw.iIndepFun_of_covariance_inner
    (initializationOuterWeightTangentialNormalComponent_family_hasGaussianLaw n r V) ?_
  intro p q hpq x y
  rcases p with ⟨s, k⟩
  rcases q with ⟨t, l⟩
  by_cases hkl : k = l
  · subst l
    fin_cases s <;> fin_cases t
    · exact (hpq rfl).elim
    · have hIndep := (initializationOuterWeightTangentialNormal_indepFun k V).comp
        (innerSL ℝ x).continuous.measurable (innerSL ℝ y).continuous.measurable
      simpa [Function.comp_def, initializationOuterWeightTangentialNormalComponent,
        outerWeightTangentialNormalComponentProjection] using hIndep.covariance_eq_zero
          ((initializationOuterWeightTangentialNormal_pair_hasGaussianLaw k V).fst.map_fun
            (innerSL ℝ x)).memLp_two
          ((initializationOuterWeightTangentialNormal_pair_hasGaussianLaw k V).snd.map_fun
            (innerSL ℝ y)).memLp_two
    · have hIndep := (initializationOuterWeightTangentialNormal_indepFun k V).symm.comp
        (innerSL ℝ x).continuous.measurable (innerSL ℝ y).continuous.measurable
      simpa [Function.comp_def, initializationOuterWeightTangentialNormalComponent,
        outerWeightTangentialNormalComponentProjection] using hIndep.covariance_eq_zero
          ((initializationOuterWeightTangentialNormal_pair_hasGaussianLaw k V).snd.map_fun
            (innerSL ℝ x)).memLp_two
          ((initializationOuterWeightTangentialNormal_pair_hasGaussianLaw k V).fst.map_fun
            (innerSL ℝ y)).memLp_two
    · exact (hpq rfl).elim
  · have hIndep : IndepFun
        (fun z => initializationOuterWeightTangentialNormalComponent n r V (s, k) z)
        (fun z => initializationOuterWeightTangentialNormalComponent n r V (t, l) z)
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)) :=
      (initializationOuterWeightRowEuclideanVector_indepFun_of_ne k l hkl).comp
        (outerWeightTangentialNormalComponentProjection r V s).continuous.measurable
        (outerWeightTangentialNormalComponentProjection r V t).continuous.measurable
    have hScalar := hIndep.comp (innerSL ℝ x).continuous.measurable
      (innerSL ℝ y).continuous.measurable
    exact hScalar.covariance_eq_zero
      ((initializationOuterWeightTangentialNormalComponent_family_hasGaussianLaw n r V).eval
        (s, k) |>.map_fun (innerSL ℝ x)).memLp_two
      ((initializationOuterWeightTangentialNormalComponent_family_hasGaussianLaw n r V).eval
        (t, l) |>.map_fun (innerSL ℝ y)).memLp_two

end

end MMNNTrain
