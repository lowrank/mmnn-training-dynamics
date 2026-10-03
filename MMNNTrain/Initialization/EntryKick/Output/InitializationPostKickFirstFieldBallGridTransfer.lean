import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickFirstFieldOffNetModulus
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickMatrixFieldFineGridTransfer

/-!
# Deterministic first-field transfer from finite grids

The same explicit hidden-site and fine unit-direction grids used for the
matrix field control the cosine response over the whole hidden ball. This
is a deterministic statement: probability bounds for the grid nodes are
separate.
-/

namespace MMNNTrain

noncomputable section

/-- First-field control at every paired grid node extends to every hidden
site in the ball and every unit direction, with explicit mesh error. -/
theorem postKickAnchoredResponseProjection_le_of_fineBallDirectionGrid
    {n r : ℕ} (W : Fin n → Fin r → ℝ) (B A : Fin n → ℝ)
    {R ε δ E T : ℝ} (hR : 0 ≤ R) (hε : 0 < ε)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hrow : ∀ k, ∑ i, W k i ^ 2 ≤ 1)
    (henergy : ∑ k, A k ^ 2 ≤ E)
    (hgrid : ∀ (s : hiddenSiteBallGridIndex r R ε)
        (v : fineUnitSphereGridIndex r δ),
      |postKickAnchoredResponseProjection W B
        (hiddenSiteBallGridNode r R ε s)
        (fineUnitSphereGridFunction r δ v) A| ≤ T)
    (z u : Fin r → ℝ)
    (hz : ∑ i, z i ^ 2 ≤ R ^ 2)
    (hu : ∑ i, u i ^ 2 = 1) :
    |postKickAnchoredResponseProjection W B z u A| ≤
      T + Real.sqrt (n : ℝ) * Real.sqrt E * (ε + δ) := by
  obtain ⟨s, hs⟩ := exists_hiddenSiteBallGridNode_dist_le hR hε z hz
  obtain ⟨v, hv⟩ := exists_fineUnitSphereGridFunction_dist_le hδ hδ1 u hu
  have hmod := postKickAnchoredResponseProjection_joint_offNet_modulus
    W B A z (hiddenSiteBallGridNode r R ε s) u
      (fineUnitSphereGridFunction r δ v) hrow hu.le henergy
  have hcoef : 0 ≤ Real.sqrt (n : ℝ) * Real.sqrt E := by positivity
  have herr :
      Real.sqrt (n : ℝ) * Real.sqrt E *
        (Real.sqrt (∑ i, (z i - hiddenSiteBallGridNode r R ε s i) ^ 2) +
          Real.sqrt (∑ i, (u i - fineUnitSphereGridFunction r δ v i) ^ 2)) ≤
      Real.sqrt (n : ℝ) * Real.sqrt E * (ε + δ) :=
    mul_le_mul_of_nonneg_left (by linarith) hcoef
  calc
    |postKickAnchoredResponseProjection W B z u A| =
        |(postKickAnchoredResponseProjection W B z u A -
          postKickAnchoredResponseProjection W B
            (hiddenSiteBallGridNode r R ε s)
            (fineUnitSphereGridFunction r δ v) A) +
          postKickAnchoredResponseProjection W B
            (hiddenSiteBallGridNode r R ε s)
            (fineUnitSphereGridFunction r δ v) A| := by
      congr 1
      ring
    _ ≤ |postKickAnchoredResponseProjection W B z u A -
          postKickAnchoredResponseProjection W B
            (hiddenSiteBallGridNode r R ε s)
            (fineUnitSphereGridFunction r δ v) A| +
        |postKickAnchoredResponseProjection W B
          (hiddenSiteBallGridNode r R ε s)
          (fineUnitSphereGridFunction r δ v) A| := abs_add_le _ _
    _ ≤ T + Real.sqrt (n : ℝ) * Real.sqrt E * (ε + δ) := by
      linarith [hgrid s v]

/-- The matrix-field common mesh also budgets the first-field off-net error
at the requested additive tolerance `H`. -/
theorem postKickAnchoredResponseProjection_le_of_calibratedFineGrid
    {n r : ℕ} (W : Fin n → Fin r → ℝ) (B A : Fin n → ℝ)
    {R E T H : ℝ} (hR : 0 ≤ R) (hH : 0 < H)
    (hrow : ∀ k, ∑ i, W k i ^ 2 ≤ 1)
    (henergy : ∑ k, A k ^ 2 ≤ E)
    (hgrid : ∀ (s : hiddenSiteBallGridIndex r R
        (postKickMatrixFieldFineMesh n E H))
        (v : fineUnitSphereGridIndex r
          (postKickMatrixFieldFineMesh n E H)),
      |postKickAnchoredResponseProjection W B
        (hiddenSiteBallGridNode r R (postKickMatrixFieldFineMesh n E H) s)
        (fineUnitSphereGridFunction r (postKickMatrixFieldFineMesh n E H) v) A| ≤ T)
    (z u : Fin r → ℝ)
    (hz : ∑ i, z i ^ 2 ≤ R ^ 2)
    (hu : ∑ i, u i ^ 2 = 1) :
    |postKickAnchoredResponseProjection W B z u A| ≤ T + H := by
  let m := postKickMatrixFieldFineMesh n E H
  have hm := postKickMatrixFieldFineMesh_pos_le_one n E H hH
  have hbase := postKickAnchoredResponseProjection_le_of_fineBallDirectionGrid
    W B A hR hm.1 hm.1 hm.2 hrow henergy hgrid z u hz hu
  have hcoef : 0 ≤ Real.sqrt (n : ℝ) * Real.sqrt E := by positivity
  have hmnonneg : 0 ≤ m := hm.1.le
  have he := postKickMatrixFieldFineMesh_error_le n E H hH
  change Real.sqrt (n : ℝ) * Real.sqrt E * (m + 2 * m) ≤ H at he
  calc
    |postKickAnchoredResponseProjection W B z u A| ≤
        T + Real.sqrt (n : ℝ) * Real.sqrt E * (m + m) := hbase
    _ ≤ T + H := by
      nlinarith [mul_nonneg hcoef hmnonneg]

#print axioms postKickAnchoredResponseProjection_le_of_fineBallDirectionGrid
#print axioms postKickAnchoredResponseProjection_le_of_calibratedFineGrid

end

end MMNNTrain
