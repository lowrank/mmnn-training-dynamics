import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberGaussianChordReferenceTailMesh
import Mathlib.Algebra.Order.Floor.Semiring

/-!
An explicit ceiling resolution for the compactified Gaussian-chord mesh.
-/

namespace MMNNTrain

noncomputable section

/-- The coefficient of the inverse-resolution term in the compactified mesh
excess. -/
def initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshCoefficient
    (n r : ℕ) (tau : ℝ) : ℝ :=
  2 * ((outerWeightVariance r : ℝ) * (r : ℝ) * (n : ℝ) * tau * 4)

/-- The explicit ceiling resolution reserving half the mesh budget for its
inverse-resolution term. -/
def initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
    (n r : ℕ) (tau a : ℝ) : ℕ :=
  Nat.ceil
    (2 * (initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshCoefficient n r tau + 1) /
      a) + 1

/-- The explicit mesh resolution is always positive. -/
theorem initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice_pos
    (n r : ℕ) (tau a : ℝ) :
    0 < initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
      n r tau a := by
  unfold initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
  omega

/-- The ceiling resolution has its expected explicit upper bound. -/
theorem initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice_lt
    (n r : ℕ) {tau a : ℝ} (htau : 0 ≤ tau) (ha : 0 < a) :
    (initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
      n r tau a : ℝ) <
      2 * (initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshCoefficient n r tau + 1) /
        a + 2 := by
  let A : ℝ := initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshCoefficient n r tau
  have hA : 0 ≤ A := by
    dsimp only [A, initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshCoefficient]
    positivity
  have hsource : 0 ≤ 2 * (A + 1) / a := by positivity
  have hceil : (Nat.ceil (2 * (A + 1) / a) : ℝ) < 2 * (A + 1) / a + 1 :=
    Nat.ceil_lt_add_one hsource
  change ((Nat.ceil (2 * (A + 1) / a) + 1 : ℕ) : ℝ) < 2 * (A + 1) / a + 2
  calc
    ((Nat.ceil (2 * (A + 1) / a) + 1 : ℕ) : ℝ) =
        (Nat.ceil (2 * (A + 1) / a) : ℝ) + 1 := by norm_num
    _ < (2 * (A + 1) / a + 1) + 1 := by linarith
    _ = 2 * (A + 1) / a + 2 := by ring

/-- When the exponential part already spends at most half the budget, the
explicit ceiling resolution makes the full compactified mesh excess smaller
than the remaining budget. -/
theorem initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess_lt_of_choice
    {n r : ℕ} (hn : 0 < n) (hr : 0 < r) {tau a : ℝ}
    (htau : 0 ≤ tau) (ha : 0 < a)
    (henergy : 2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2)) < a / 2) :
    initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess n r
      (initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice n r tau a)
      tau < a := by
  let A : ℝ := initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshCoefficient n r tau
  let N : ℕ :=
    initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice n r tau a
  have hA : 0 ≤ A := by
    dsimp only [A, initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshCoefficient]
    positivity
  have hAone : 0 < A + 1 := by linarith
  have hN : 0 < N := by
    dsimp only [N]
    exact initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice_pos
      n r tau a
  have hNReal : 0 < (N : ℝ) := by exact_mod_cast hN
  have hselection : 2 * (A + 1) / a ≤ (N : ℝ) := by
    change 2 * (A + 1) / a ≤
      (Nat.ceil (2 * (A + 1) / a) + 1 : ℕ)
    calc
      2 * (A + 1) / a ≤ (Nat.ceil (2 * (A + 1) / a) : ℝ) := Nat.le_ceil _
      _ ≤ (Nat.ceil (2 * (A + 1) / a) + 1 : ℕ) := by norm_num
  have hAdiv : A / (N : ℝ) ≤ a / 2 := by
    apply (div_le_iff₀ hNReal).mpr
    have hscaled : 2 * (A + 1) ≤ (N : ℝ) * a := by
      exact (div_le_iff₀ ha).mp hselection
    nlinarith
  have hfirst :
      2 * ((outerWeightVariance r : ℝ) * (r : ℝ) * (n : ℝ) * tau * (4 / (N : ℝ))) ≤
        a / 2 := by
    rw [show 2 * ((outerWeightVariance r : ℝ) * (r : ℝ) * (n : ℝ) * tau *
        (4 / (N : ℝ))) = A / (N : ℝ) by
      dsimp only [A, initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshCoefficient]
      rw [div_eq_mul_inv]
      ring]
    exact hAdiv
  change 2 * ((outerWeightVariance r : ℝ) * (r : ℝ) * (n : ℝ) * tau *
      (4 / (N : ℝ))) + 2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2)) < a
  linarith

end

end MMNNTrain
