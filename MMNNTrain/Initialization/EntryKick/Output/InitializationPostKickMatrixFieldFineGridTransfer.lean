import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickFineUnitSphereGrid
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickMatrixFieldOffNetModulus

/-!
# Scale-tunable deterministic matrix-field grid transfer

The direction grid is arbitrarily fine, so its off-net error is no longer
forced to be `√n/√r`. The site and direction meshes are explicit inputs and
may be chosen at the target `L₁/(√n √r)` scale. This is deterministic;
probability and entropy budgets are separate.
-/

namespace MMNNTrain

noncomputable section

theorem postKickMatrixFieldFineGrid_card_le
    (r : ℕ) (R ε δ : ℝ) :
    Fintype.card (hiddenSiteBallGridIndex r R ε × fineUnitSphereGridIndex r δ) ≤
      (hiddenSiteBallGridResolution r R ε + 1) ^ r *
        (hiddenSiteBallGridResolution r 1 (δ / 2) + 1) ^ r := by
  rw [Fintype.card_prod, hiddenSiteBallGridIndex_card]
  exact Nat.mul_le_mul_left _ (fineUnitSphereGridIndex_card_le r δ)

theorem postKickAnchoredMatrixField_le_of_fineBallDirectionGrid
    {n r : ℕ} (W : Fin n → Fin r → ℝ) (B A : Fin n → ℝ)
    {R ε δ E T : ℝ} (hR : 0 ≤ R) (hε : 0 < ε)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hrow : ∀ k, ∑ i, W k i ^ 2 ≤ 1)
    (henergy : ∑ k, A k ^ 2 ≤ E)
    (hgrid : ∀ (s : hiddenSiteBallGridIndex r R ε)
        (v : fineUnitSphereGridIndex r δ),
      |postKickAnchoredMatrixFieldQuadratic W B
        (hiddenSiteBallGridNode r R ε s)
        (fineUnitSphereGridFunction r δ v) A| ≤ T)
    (z u : Fin r → ℝ)
    (hz : ∑ i, z i ^ 2 ≤ R ^ 2)
    (hu : ∑ i, u i ^ 2 = 1) :
    |postKickAnchoredMatrixFieldQuadratic W B z u A| ≤
      T + Real.sqrt (n : ℝ) * Real.sqrt E * (ε + 2 * δ) := by
  obtain ⟨s, hs⟩ := exists_hiddenSiteBallGridNode_dist_le hR hε z hz
  obtain ⟨v, hv⟩ := exists_fineUnitSphereGridFunction_dist_le hδ hδ1 u hu
  have hvunit : ∑ i, fineUnitSphereGridFunction r δ v i ^ 2 ≤ 1 := by
    rw [fineUnitSphereGridFunction_unit]
  have hmod := postKickAnchoredMatrixField_joint_offNet_modulus
    W B A z (hiddenSiteBallGridNode r R ε s) u
    (fineUnitSphereGridFunction r δ v) hrow hu.le hvunit henergy
  have hcoef : 0 ≤ Real.sqrt (n : ℝ) * Real.sqrt E := by positivity
  have herr :
      Real.sqrt (n : ℝ) * Real.sqrt E *
        (Real.sqrt (∑ i, (z i - hiddenSiteBallGridNode r R ε s i) ^ 2) +
          2 * Real.sqrt
            (∑ i, (u i - fineUnitSphereGridFunction r δ v i) ^ 2)) ≤
      Real.sqrt (n : ℝ) * Real.sqrt E * (ε + 2 * δ) := by
    exact mul_le_mul_of_nonneg_left (by linarith) hcoef
  calc
    |postKickAnchoredMatrixFieldQuadratic W B z u A| =
        |(postKickAnchoredMatrixFieldQuadratic W B z u A -
          postKickAnchoredMatrixFieldQuadratic W B
            (hiddenSiteBallGridNode r R ε s)
            (fineUnitSphereGridFunction r δ v) A) +
          postKickAnchoredMatrixFieldQuadratic W B
            (hiddenSiteBallGridNode r R ε s)
            (fineUnitSphereGridFunction r δ v) A| := by
      congr 1
      ring
    _ ≤ |postKickAnchoredMatrixFieldQuadratic W B z u A -
          postKickAnchoredMatrixFieldQuadratic W B
            (hiddenSiteBallGridNode r R ε s)
            (fineUnitSphereGridFunction r δ v) A| +
        |postKickAnchoredMatrixFieldQuadratic W B
          (hiddenSiteBallGridNode r R ε s)
          (fineUnitSphereGridFunction r δ v) A| := abs_add_le _ _
    _ ≤ T + Real.sqrt (n : ℝ) * Real.sqrt E * (ε + 2 * δ) := by
      linarith [hgrid s v]

/-- A concrete common mesh that budgets at most `H` for both off-net errors,
without any hypothesis relating sample width and hidden rank. -/
def postKickMatrixFieldFineMesh (n : ℕ) (E H : ℝ) : ℝ :=
  min 1 (H / (3 * (Real.sqrt (n : ℝ) * Real.sqrt E + 1)))

theorem postKickMatrixFieldFineMesh_pos_le_one
    (n : ℕ) (E H : ℝ) (hH : 0 < H) :
    0 < postKickMatrixFieldFineMesh n E H ∧
      postKickMatrixFieldFineMesh n E H ≤ 1 := by
  dsimp [postKickMatrixFieldFineMesh]
  constructor
  · exact lt_min (by norm_num) (by positivity)
  · exact min_le_left _ _

theorem postKickMatrixFieldFineMesh_error_le
    (n : ℕ) (E H : ℝ) (hH : 0 < H) :
    Real.sqrt (n : ℝ) * Real.sqrt E *
        (postKickMatrixFieldFineMesh n E H +
          2 * postKickMatrixFieldFineMesh n E H) ≤ H := by
  let C := Real.sqrt (n : ℝ) * Real.sqrt E
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hden : 0 < C + 1 := by linarith
  have hmesh : postKickMatrixFieldFineMesh n E H ≤ H / (3 * (C + 1)) :=
    min_le_right _ _
  have hratio : C / (C + 1) ≤ 1 :=
    (div_le_iff₀ hden).2 (by linarith)
  have hbudget : 3 * C * (H / (3 * (C + 1))) ≤ H := by
    calc
      3 * C * (H / (3 * (C + 1))) = H * (C / (C + 1)) := by
        field_simp [ne_of_gt hden]
      _ ≤ H * 1 := mul_le_mul_of_nonneg_left hratio hH.le
      _ = H := by ring
  have hscaled := mul_le_mul_of_nonneg_left hmesh (show 0 ≤ 3 * C by positivity)
  change C * (postKickMatrixFieldFineMesh n E H +
    2 * postKickMatrixFieldFineMesh n E H) ≤ H
  nlinarith

/-- With this explicit mesh, finite grid-node control transfers at exactly
the requested additive tolerance `H`; one may set `H = L₁ / √r`. -/
theorem postKickAnchoredMatrixField_le_of_calibratedFineGrid
    {n r : ℕ} (W : Fin n → Fin r → ℝ) (B A : Fin n → ℝ)
    {R E T H : ℝ} (hR : 0 ≤ R) (hH : 0 < H)
    (hrow : ∀ k, ∑ i, W k i ^ 2 ≤ 1)
    (henergy : ∑ k, A k ^ 2 ≤ E)
    (hgrid : ∀ (s : hiddenSiteBallGridIndex r R
        (postKickMatrixFieldFineMesh n E H))
        (v : fineUnitSphereGridIndex r
          (postKickMatrixFieldFineMesh n E H)),
      |postKickAnchoredMatrixFieldQuadratic W B
        (hiddenSiteBallGridNode r R (postKickMatrixFieldFineMesh n E H) s)
        (fineUnitSphereGridFunction r (postKickMatrixFieldFineMesh n E H) v) A| ≤ T)
    (z u : Fin r → ℝ)
    (hz : ∑ i, z i ^ 2 ≤ R ^ 2)
    (hu : ∑ i, u i ^ 2 = 1) :
    |postKickAnchoredMatrixFieldQuadratic W B z u A| ≤ T + H := by
  let m := postKickMatrixFieldFineMesh n E H
  have hm := postKickMatrixFieldFineMesh_pos_le_one n E H hH
  have hbase := postKickAnchoredMatrixField_le_of_fineBallDirectionGrid
    W B A hR hm.1 hm.1 hm.2 hrow henergy hgrid z u hz hu
  calc
    |postKickAnchoredMatrixFieldQuadratic W B z u A| ≤
        T + Real.sqrt (n : ℝ) * Real.sqrt E * (m + 2 * m) := hbase
    _ ≤ T + H := by
      have he := postKickMatrixFieldFineMesh_error_le n E H hH
      dsimp [m]
      linarith

/-- Exact explicit cardinality budget for the calibrated paired grid. -/
theorem postKickMatrixFieldCalibratedFineGrid_card_le
    (n r : ℕ) (R E H : ℝ) :
    Fintype.card
      (hiddenSiteBallGridIndex r R (postKickMatrixFieldFineMesh n E H) ×
        fineUnitSphereGridIndex r (postKickMatrixFieldFineMesh n E H)) ≤
      (hiddenSiteBallGridResolution r R (postKickMatrixFieldFineMesh n E H) + 1) ^ r *
        (hiddenSiteBallGridResolution r 1
          (postKickMatrixFieldFineMesh n E H / 2) + 1) ^ r :=
  postKickMatrixFieldFineGrid_card_le r R _ _

#print axioms postKickAnchoredMatrixField_le_of_fineBallDirectionGrid
#print axioms postKickAnchoredMatrixField_le_of_calibratedFineGrid

end

end MMNNTrain
