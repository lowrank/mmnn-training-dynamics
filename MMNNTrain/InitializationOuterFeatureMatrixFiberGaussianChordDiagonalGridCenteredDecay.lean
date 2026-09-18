import MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordDiagonalGridProfileDecay
import MMNNTrain.InitializationOuterFeatureMatrixFiberTargetBasisTestCenteredTailExplicit

/-!
The simultaneous centered two-target Hoeffding charge is also compatible with
the diagonal compactified mesh.
-/

namespace MMNNTrain

open Filter Topology

noncomputable section

namespace RealTrigPolynomial

/-- The squared diagonal mesh cardinality times the explicit centered
two-target Hoeffding charge tends to zero at every positive tolerance. -/
theorem tendsto_diagonalMesh_gridSquared_mul_targetBasisCenteredCharge_zero
    (target : RealTrigPolynomial) {a epsilon : ℝ} (ha : 0 < a) (hepsilon : 0 < epsilon) :
    Tendsto (fun t : ℕ ↦
      ((initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
        t t (t : ℝ) a + 1 : ℕ) : ℝ) ^ 2 *
        (8 * Real.exp (-epsilon ^ 2 /
          (2 * (target.centeredTargetL2BasisRepresentativeEnvelope ^ 4 / (t : ℝ))))))
      atTop (𝓝 0) := by
  let C := target.centeredTargetL2BasisRepresentativeEnvelope
  have hC : 0 < C := by
    dsimp only [C]
    exact target.centeredTargetL2BasisRepresentativeEnvelope_pos
  let c : ℝ := epsilon ^ 2 / (2 * C ^ 4)
  have hc : 0 < c := by
    dsimp only [c]
    positivity
  have hdecay := tendsto_diagonalMesh_gridSquared_mul_exp_neg_mul_zero ha
    (by norm_num : (0 : ℝ) ≤ 8) hc
  apply hdecay.congr'
  filter_upwards [eventually_gt_atTop 0] with t ht
  have htReal : (t : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt ht)
  have hCpow : C ^ 4 ≠ 0 := pow_ne_zero _ hC.ne'
  have hexponent :
      -epsilon ^ 2 / (2 * (C ^ 4 / (t : ℝ))) = -(c * (t : ℝ)) := by
    dsimp only [c]
    field_simp
  change ((initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
      t t (t : ℝ) a + 1 : ℕ) : ℝ) ^ 2 *
      (8 * Real.exp (-(c * (t : ℝ)))) =
    ((initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
      t t (t : ℝ) a + 1 : ℕ) : ℝ) ^ 2 *
      (8 * Real.exp (-epsilon ^ 2 / (2 * (C ^ 4 / (t : ℝ)))))
  rw [hexponent]

/-- The grid-weighted centered two-target Hoeffding charge obeys every fixed
inverse-logarithmic failure budget. -/
theorem
    eventually_diagonalMesh_gridSquared_mul_targetBasisCenteredCharge_lt_logarithmicTailTolerance
    (target : RealTrigPolynomial) {a epsilon D : ℝ} (ha : 0 < a) (hepsilon : 0 < epsilon)
    (hD : 0 ≤ D) :
    ∀ᶠ t : ℕ in atTop,
      ((initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
        t t (t : ℝ) a + 1 : ℕ) : ℝ) ^ 2 *
        (8 * Real.exp (-epsilon ^ 2 /
          (2 * (target.centeredTargetL2BasisRepresentativeEnvelope ^ 4 / (t : ℝ))))) <
        logarithmicTailTolerance t D := by
  let C := target.centeredTargetL2BasisRepresentativeEnvelope
  have hC : 0 < C := by
    dsimp only [C]
    exact target.centeredTargetL2BasisRepresentativeEnvelope_pos
  let c : ℝ := epsilon ^ 2 / (2 * C ^ 4)
  have hc : 0 < c := by
    dsimp only [c]
    positivity
  have hrate :=
    eventually_diagonalMesh_gridSquared_mul_exp_neg_mul_lt_logarithmicTailTolerance
      ha (by norm_num : (0 : ℝ) ≤ 8) hc hD
  filter_upwards [eventually_gt_atTop 0, hrate] with t ht hrate
  have htReal : (t : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt ht)
  have hCpow : C ^ 4 ≠ 0 := pow_ne_zero _ hC.ne'
  have hexponent :
      -epsilon ^ 2 / (2 * (C ^ 4 / (t : ℝ))) = -(c * (t : ℝ)) := by
    dsimp only [c]
    field_simp
  change ((initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
      t t (t : ℝ) a + 1 : ℕ) : ℝ) ^ 2 *
      (8 * Real.exp (-epsilon ^ 2 / (2 * (C ^ 4 / (t : ℝ))))) <
    logarithmicTailTolerance t D
  rw [hexponent]
  exact hrate

end RealTrigPolynomial

end

end MMNNTrain
