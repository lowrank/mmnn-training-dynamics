import MMNNTrain.Initialization.Reference.InitializationFixedSubspaceAllOuterWeightProjectionGaussian
import MMNNTrain.Initialization.Fields.Uniform.InitializationParametricOuterWeightMatrixPairConditionalLaw
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

def outerWeightMatrixFrozenRowMatrixAction (n r : ℕ)
    (P : Matrix (Fin r) (Fin r) ℝ) (k : Fin n) :
    (Fin n × Fin r → ℝ) →L[ℝ] (Fin r → ℝ) :=
  (ContinuousLinearMap.mk (Matrix.toLin' P)
    (Matrix.toLin' P).continuous_of_finiteDimensional).comp
    (Pi.compRightL ℝ (fun _ : Fin n × Fin r ↦ ℝ) (fun i ↦ (k, i)))

theorem outerWeightMatrixFrozenRowMatrixAction_apply (n r : ℕ)
    (P : Matrix (Fin r) (Fin r) ℝ) (k : Fin n) (i : Fin r)
    (a : Fin n × Fin r → ℝ) :
    outerWeightMatrixFrozenRowMatrixAction n r P k a i = ∑ j, P i j * a (k, j) := by
  unfold outerWeightMatrixFrozenRowMatrixAction
  change (P.mulVec ((Pi.compRightL ℝ (fun _ : Fin n × Fin r ↦ ℝ)
    (fun j ↦ (k, j))) a)) i = _
  simp [Matrix.mulVec, dotProduct]

def outerWeightMatrixFrozenMatrixPairAction (n r : ℕ)
    (P Q : Matrix (Fin r) (Fin r) ℝ) :
    (Fin n × Fin r → ℝ) →L[ℝ]
      ((Fin n → Fin r → ℝ) × (Fin n → Fin r → ℝ)) :=
  (ContinuousLinearMap.pi fun k => outerWeightMatrixFrozenRowMatrixAction n r P k).prod
    (ContinuousLinearMap.pi fun k => outerWeightMatrixFrozenRowMatrixAction n r Q k)

theorem initializationOuterWeightMatrixParametricMatrixPairConditionalKernel_hasGaussianLaw
    (n r : ℕ)
    (P Q : ((Finset.univ \ initializationOuterWeightCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) → Matrix (Fin r) (Fin r) ℝ)
    (hP : Measurable P) (hQ : Measurable Q)
    (e : (Finset.univ \ initializationOuterWeightCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) :
    HasGaussianLaw id
      (initializationOuterWeightMatrixParametricMatrixPairConditionalKernel n r P Q e) := by
  rw [initializationOuterWeightMatrixParametricMatrixPairConditionalKernel_apply n r P Q hP hQ e]
  let L := outerWeightMatrixFrozenMatrixPairAction n r (P e) (Q e)
  have hGaussian := (initializationOuterWeightMatrixVector_hasGaussianLaw n r).map_fun L
  refine ⟨?_⟩
  rw [Measure.map_id]
  have hmap :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (fun z => outerWeightMatrixParametricMatrixPairFunctional n r P Q
            (e, initializationOuterWeightMatrix n r z)) =
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).map
          (fun z => L (initializationOuterWeightMatrixVector n r z)) := by
    apply Measure.map_congr
    filter_upwards with z
    apply Prod.ext <;> funext k i
    · change (∑ j, P e i j * z (.outerWeight k j)) =
        outerWeightMatrixFrozenRowMatrixAction n r (P e) k
          (initializationOuterWeightMatrixVector n r z) i
      rw [outerWeightMatrixFrozenRowMatrixAction_apply]
      rfl
    · change (∑ j, Q e i j * z (.outerWeight k j)) =
        outerWeightMatrixFrozenRowMatrixAction n r (Q e) k
          (initializationOuterWeightMatrixVector n r z) i
      rw [outerWeightMatrixFrozenRowMatrixAction_apply]
      rfl
  rw [hmap]
  exact hGaussian.isGaussian_map

end

end MMNNTrain
