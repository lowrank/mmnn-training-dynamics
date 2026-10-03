import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickHiddenSiteBallGrid

/-!
# An arbitrary-mesh explicit unit-sphere grid

Normalize the nonzero points of an explicit coordinate grid of the unit ball.
Unlike the fixed sphere net, its mesh can be chosen as small as the target
matrix-field scale requires. The cardinality remains explicit.
-/

namespace MMNNTrain

noncomputable section

def fineUnitSphereGridRaw (r : ℕ) (δ : ℝ)
    (s : hiddenSiteBallGridIndex r 1 (δ / 2)) : EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 (hiddenSiteBallGridNode r 1 (δ / 2) s)

def fineUnitSphereGridIndex (r : ℕ) (δ : ℝ) :=
  {s : hiddenSiteBallGridIndex r 1 (δ / 2) // fineUnitSphereGridRaw r δ s ≠ 0}

noncomputable instance fineUnitSphereGridIndexFintype (r : ℕ) (δ : ℝ) :
    Fintype (fineUnitSphereGridIndex r δ) := by
  classical
  unfold fineUnitSphereGridIndex
  infer_instance

def fineUnitSphereGridPoint (r : ℕ) (δ : ℝ)
    (s : fineUnitSphereGridIndex r δ) : EuclideanSpace ℝ (Fin r) :=
  (‖fineUnitSphereGridRaw r δ s.1‖⁻¹ : ℝ) • fineUnitSphereGridRaw r δ s.1

def fineUnitSphereGridFunction (r : ℕ) (δ : ℝ)
    (s : fineUnitSphereGridIndex r δ) : Fin r → ℝ :=
  fun i ↦ fineUnitSphereGridPoint r δ s i

theorem fineUnitSphereGridIndex_card_le (r : ℕ) (δ : ℝ) :
    Fintype.card (fineUnitSphereGridIndex r δ) ≤
      (hiddenSiteBallGridResolution r 1 (δ / 2) + 1) ^ r := by
  calc
    Fintype.card (fineUnitSphereGridIndex r δ) ≤
      Fintype.card (hiddenSiteBallGridIndex r 1 (δ / 2)) :=
        Fintype.card_subtype_le _
    _ = _ := hiddenSiteBallGridIndex_card r 1 (δ / 2)

theorem fineUnitSphereGridFunction_unit {r : ℕ} {δ : ℝ}
    (s : fineUnitSphereGridIndex r δ) :
    ∑ i, fineUnitSphereGridFunction r δ s i ^ 2 = 1 := by
  have hnorm : ‖fineUnitSphereGridPoint r δ s‖ = 1 :=
    norm_smul_inv_norm s.2
  change ∑ i, fineUnitSphereGridPoint r δ s i ^ 2 = 1
  rw [← EuclideanSpace.real_norm_sq_eq, hnorm]
  norm_num

private theorem fine_norm_sub_normalized_le_two {r : ℕ}
    (x y : EuclideanSpace ℝ (Fin r)) (hx : ‖x‖ = 1) (hy : y ≠ 0) :
    ‖x - (‖y‖⁻¹ : ℝ) • y‖ ≤ 2 * ‖x - y‖ := by
  have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hradial : ‖y - (‖y‖⁻¹ : ℝ) • y‖ = |‖y‖ - 1| := by
    have hdecomp : y - (‖y‖⁻¹ : ℝ) • y = (1 - ‖y‖⁻¹) • y := by
      calc
        y - (‖y‖⁻¹ : ℝ) • y = (1 : ℝ) • y - (‖y‖⁻¹ : ℝ) • y := by rw [one_smul]
        _ = (1 - ‖y‖⁻¹) • y := by rw [sub_smul]
    calc
      ‖y - (‖y‖⁻¹ : ℝ) • y‖ = |1 - ‖y‖⁻¹| * ‖y‖ := by
        rw [hdecomp, norm_smul, Real.norm_eq_abs]
      _ = |‖y‖ - 1| := by
        rw [show 1 - ‖y‖⁻¹ = (‖y‖ - 1) / ‖y‖ by
          field_simp [ne_of_gt hypos]]
        rw [abs_div, abs_of_pos hypos]
        field_simp [ne_of_gt hypos]
  calc
    ‖x - (‖y‖⁻¹ : ℝ) • y‖ = ‖(x - y) + (y - (‖y‖⁻¹ : ℝ) • y)‖ := by
      congr 1
      abel
    _ ≤ ‖x - y‖ + ‖y - (‖y‖⁻¹ : ℝ) • y‖ := norm_add_le _ _
    _ ≤ ‖x - y‖ + ‖y - x‖ := add_le_add
      (le_rfl : ‖x - y‖ ≤ ‖x - y‖) (by
      calc
        ‖y - (‖y‖⁻¹ : ℝ) • y‖ = |‖y‖ - ‖x‖| := by rw [hradial, hx]
        _ ≤ ‖y - x‖ := abs_norm_sub_norm_le y x)
    _ = 2 * ‖x - y‖ := by rw [norm_sub_rev y x]; ring

/-- Every unit direction is within arbitrary mesh `δ` of an indexed unit
grid point, with the explicit cardinality above. -/
theorem exists_fineUnitSphereGridFunction_dist_le
    {r : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (u : Fin r → ℝ) (hu : ∑ i, u i ^ 2 = 1) :
    ∃ s : fineUnitSphereGridIndex r δ,
      Real.sqrt (∑ i, (u i - fineUnitSphereGridFunction r δ s i) ^ 2) ≤ δ := by
  let x : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 u
  have hx : ‖x‖ = 1 := by
    have hsq : ‖x‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simpa [x] using hu
    nlinarith [norm_nonneg x]
  obtain ⟨s, hs⟩ := exists_hiddenSiteBallGridNode_dist_le
    (r := r) (R := 1) (ε := δ / 2) (by norm_num) (by positivity) u (by simpa using hu.le)
  let y := fineUnitSphereGridRaw r δ s
  have hraw_eq : ‖x - y‖ =
      Real.sqrt (∑ i, (u i - hiddenSiteBallGridNode r 1 (δ / 2) s i) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    rfl
  have hraw : ‖x - y‖ ≤ δ / 2 := by rw [hraw_eq]; exact hs
  have hy : y ≠ 0 := by
    intro hyzero
    have : ‖x - y‖ = 1 := by rw [hyzero, sub_zero, hx]
    linarith
  let t : fineUnitSphereGridIndex r δ := ⟨s, hy⟩
  have hnear : ‖x - fineUnitSphereGridPoint r δ t‖ ≤ δ := by
    calc
      ‖x - fineUnitSphereGridPoint r δ t‖ ≤ 2 * ‖x - y‖ := by
        simpa [fineUnitSphereGridPoint, y, t] using
          fine_norm_sub_normalized_le_two x y hx hy
      _ ≤ δ := by linarith
  refine ⟨t, ?_⟩
  have hnorm : Real.sqrt
      (∑ i, (u i - fineUnitSphereGridFunction r δ t i) ^ 2) =
      ‖x - fineUnitSphereGridPoint r δ t‖ := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    rfl
  rw [hnorm]
  exact hnear

#print axioms exists_fineUnitSphereGridFunction_dist_le

end

end MMNNTrain
