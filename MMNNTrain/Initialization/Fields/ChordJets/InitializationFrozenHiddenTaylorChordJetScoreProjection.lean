import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetFrozenScoreSplit

/-!
# The sampled normal chord score is a projection of the full frozen score

This identifies the concrete sampled field, not merely its conditional law.
-/

namespace MMNNTrain

noncomputable section

/-- The concrete sampled normal chord vector is the selected orthogonal
projection of the full frozen candidate-score vector. -/
theorem frozenChordSampledNormalJet_zero_eq_normalProjection_fullScore
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r)
    (A : Fin n → Fin r → ℝ) (target : ℝ → ℝ) (htarget : Continuous target)
    (u v : ℝ) :
    (fun i : Fin r ↦ frozenChordSampledNormalJet (M := M)
      (fixedParametersOfUniformFixedBlock (r := r)
        (uniformFixedBlockFromOuterWeightMatrixEnvironment n r e))
      e (fun k ↦ (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M e).mulVec
        (A k)) target (outerWeightMatrixEuclideanCoordinates n r A) i 0 (u, v)) =
      (outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M e).mulVec
        (fun i : Fin r ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorScore n r M e A
          target (outerWeightMatrixEnvironmentCompactifiedChordSection n r u v e)
          ((EuclideanSpace.equiv (Fin r) ℝ)
            (EuclideanSpace.basisFun (Fin r) ℝ i))) := by
  classical
  let T : Fin n → Fin r → ℝ := fun k ↦
    (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M e).mulVec (A k)
  let c : Fin n → ℝ := outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A
    target (outerWeightMatrixEnvironmentCompactifiedChordSection n r u v e)
  let Q := outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M e
  have hv := continuous_outerWeightMatrixEnvironmentCompactifiedChordSection n r u v e
  funext i
  rw [frozenChordSampledNormalJet_zero_eq_frozenNormalScore e T target htarget
    (outerWeightMatrixEuclideanCoordinates n r A) i u v]
  rw [outerWeightMatrixEnvironmentFrozenHiddenTaylorNormalScore_eq_response_of_continuous
    n r M e T (outerWeightNormalFlatMap n r M e
      (outerWeightMatrixEuclideanCoordinates n r A)) htarget hv]
  rw [outerWeightNormalFlatMap_coordinates_eq_normalMatrix]
  have hb (j : Fin r) :
      (EuclideanSpace.equiv (Fin r) ℝ)
        (EuclideanSpace.basisFun (Fin r) ℝ j) = Pi.single j 1 := by
    rw [EuclideanSpace.basisFun_apply]
    rfl
  simp only [outerWeightMatrixEnvironmentFrozenHiddenTaylorNormalResponse,
    outerWeightMatrixEnvironmentFrozenHiddenTaylorScore,
    outerWeightMatrixEnvironmentFrozenHiddenTaylorNormalScore_eq_response_of_continuous
      n r M e A A htarget hv]
  simp only [T, outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient_tangential_eq,
    hb, Pi.single_apply, Matrix.mulVec, dotProduct]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Orthogonal projection gives a lower bound for the full frozen score
from any bound on the sampled normal field. -/
theorem norm_frozenChordSampledNormalJet_zero_le_fullScore
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r)
    (A : Fin n → Fin r → ℝ) (target : ℝ → ℝ) (htarget : Continuous target)
    (u v : ℝ) :
    ‖(EuclideanSpace.equiv (Fin r) ℝ).symm
      (fun i : Fin r ↦ frozenChordSampledNormalJet (M := M)
        (fixedParametersOfUniformFixedBlock (r := r)
          (uniformFixedBlockFromOuterWeightMatrixEnvironment n r e))
        e (fun k ↦ (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M e).mulVec
          (A k)) target (outerWeightMatrixEuclideanCoordinates n r A) i 0 (u, v))‖ ≤
      ‖(EuclideanSpace.equiv (Fin r) ℝ).symm
        (fun i : Fin r ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorScore n r M e A
          target (outerWeightMatrixEnvironmentCompactifiedChordSection n r u v e)
          ((EuclideanSpace.equiv (Fin r) ℝ)
            (EuclideanSpace.basisFun (Fin r) ℝ i)))‖ := by
  rw [frozenChordSampledNormalJet_zero_eq_normalProjection_fullScore
    n r M e A target htarget u v,
    outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix_eq_normalProjectionMatrix]
  rw [← outerWeightNormalProjection_eq_equiv_symm_mulVec]
  simp only [outerWeightNormalProjection]
  exact (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e)ᗮ.norm_starProjection_apply_le _

#print axioms frozenChordSampledNormalJet_zero_eq_normalProjection_fullScore
#print axioms norm_frozenChordSampledNormalJet_zero_le_fullScore

end

end MMNNTrain
