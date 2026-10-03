import MMNNTrain.Initialization.Compression.Taylor.InitializationDeterministicAnalyticCoefficientGrid
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Tactic

/-!
# An explicit finite net for the Euclidean unit sphere

Coordinatewise flooring in the deterministic coefficient grid gives a
constructive net for the unit sphere after normalizing each nonzero grid
point.  The mesh is chosen so the normalized approximation has squared
Euclidean error at most `1 / (4 * r)`.
-/

namespace MMNNTrain

noncomputable section

/-- The coordinate mesh used for the explicit unit-sphere grid. -/
def finiteUnitSphereGridStep (r : ℕ) : ℝ := 1 / (4 * (r : ℝ))

/-- A grid index for the box `[-1, 1]^r`, with mesh `1 / (4r)`. -/
abbrev finiteUnitSphereGridBoxIndex (r : ℕ) := analyticCoefficientGridIndex r (8 * r)

/-- The raw coordinate-grid point corresponding to an index. -/
def finiteUnitSphereGridRawPoint (r : ℕ) (u : finiteUnitSphereGridBoxIndex r) :
    EuclideanSpace ℝ (Fin r) :=
  analyticCoefficientGridCenter r (8 * r) 1 (finiteUnitSphereGridStep r) u

/-- Indices whose grid points are nonzero, so they can be normalized. -/
def finiteUnitSphereGridIndex (r : ℕ) :=
  {u : finiteUnitSphereGridBoxIndex r // finiteUnitSphereGridRawPoint r u ≠ 0}

noncomputable instance finiteUnitSphereGridIndexFintype (r : ℕ) :
    Fintype (finiteUnitSphereGridIndex r) := by
  classical
  exact Fintype.subtype (Finset.univ.filter
    fun u : finiteUnitSphereGridBoxIndex r => finiteUnitSphereGridRawPoint r u ≠ 0) (by simp)

/-- Normalize a nonzero raw grid point to obtain a unit-sphere net point. -/
def finiteUnitSphereGridPoint (r : ℕ) (u : finiteUnitSphereGridIndex r) :
    EuclideanSpace ℝ (Fin r) :=
  (‖finiteUnitSphereGridRawPoint r u.1‖⁻¹ : ℝ) • finiteUnitSphereGridRawPoint r u.1

theorem finiteUnitSphereGridIndex_card_le (r : ℕ) :
    Fintype.card (finiteUnitSphereGridIndex r) ≤ (8 * r + 1) ^ r := by
  calc
    Fintype.card (finiteUnitSphereGridIndex r) ≤
        Fintype.card (finiteUnitSphereGridBoxIndex r) := Fintype.card_subtype_le _
    _ = (8 * r + 1) ^ r := by
      simp [finiteUnitSphereGridBoxIndex]

theorem norm_finiteUnitSphereGridPoint {r : ℕ} (u : finiteUnitSphereGridIndex r) :
    ‖finiteUnitSphereGridPoint r u‖ = 1 := by
  exact norm_smul_inv_norm u.2

private theorem norm_sub_normalized_le_two {r : ℕ}
    (x y : EuclideanSpace ℝ (Fin r)) (hx : ‖x‖ = 1) (hy : y ≠ 0) :
    ‖x - (‖y‖⁻¹ : ℝ) • y‖ ≤ 2 * ‖x - y‖ := by
  have hy_norm_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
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
          field_simp [ne_of_gt hy_norm_pos]]
        rw [abs_div, abs_of_pos hy_norm_pos]
        field_simp [ne_of_gt hy_norm_pos]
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

/-- Every unit vector has a nonzero normalized grid point within squared
Euclidean distance `1 / (4r)`.  The box grid uses `8r + 1` values per
coordinate, and `finiteUnitSphereGridIndex_card_le` bounds the net size. -/
theorem exists_finiteUnitSphereGridPoint_sq_dist_le
    {r : ℕ} (hr : 0 < r) (x : EuclideanSpace ℝ (Fin r)) (hx : ‖x‖ = 1) :
    ∃ u : finiteUnitSphereGridIndex r,
      ‖x - finiteUnitSphereGridPoint r u‖ ^ 2 ≤ 1 / (4 * (r : ℝ)) := by
  have hr_real : 0 < (r : ℝ) := by exact_mod_cast hr
  have hstep : 0 < finiteUnitSphereGridStep r := by
    unfold finiteUnitSphereGridStep
    positivity
  have hreach : 2 * (1 : ℝ) ≤ finiteUnitSphereGridStep r * ((8 * r : ℕ) : ℝ) := by
    have hproduct : finiteUnitSphereGridStep r * ((8 * r : ℕ) : ℝ) = 2 := by
      have hr_ne : (r : ℝ) ≠ 0 := ne_of_gt hr_real
      rw [Nat.cast_mul]
      change (1 / (4 * (r : ℝ))) * (8 * (r : ℝ)) = 2
      field_simp [hr_ne] <;> ring
    rw [hproduct]
    norm_num
  have hsum : (∑ j : Fin r, x j ^ 2) = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, hx]
    norm_num
  have hcoordinate : ∀ i, |x i| ≤ 1 := by
    intro i
    have hi : x i ^ 2 ≤ 1 := by
      calc
        x i ^ 2 ≤ ∑ j : Fin r, x j ^ 2 :=
          Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)
        _ = 1 := hsum
    exact (sq_le_one_iff_abs_le_one (x i)).mp hi
  obtain ⟨u, hu⟩ := exists_analyticCoefficientGridCenter_norm_sub_le
    r (8 * r) (R := 1) (step := finiteUnitSphereGridStep r)
      hstep hreach x hcoordinate
  let y := finiteUnitSphereGridRawPoint r u
  have hsqrt_pos : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.2 hr_real
  have hsqrt_sq : Real.sqrt (r : ℝ) ^ 2 = (r : ℝ) := Real.sq_sqrt hr_real.le
  have hgrid_radius : Real.sqrt (r : ℝ) * finiteUnitSphereGridStep r =
      1 / (4 * Real.sqrt (r : ℝ)) := by
    unfold finiteUnitSphereGridStep
    field_simp [ne_of_gt hr_real, ne_of_gt hsqrt_pos]
    nlinarith [hsqrt_sq]
  have hy_distance : ‖x - y‖ ≤ 1 / (4 * Real.sqrt (r : ℝ)) := by
    simpa only [y, finiteUnitSphereGridRawPoint, hgrid_radius] using hu
  have hr_nat_ge_one : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hr)
  have hr_real_ge_one : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_nat_ge_one
  have hsqrt_ge_one : 1 ≤ Real.sqrt (r : ℝ) := by
    nlinarith [Real.sqrt_nonneg (r : ℝ), hsqrt_sq]
  have hsmall : 1 / (4 * Real.sqrt (r : ℝ)) ≤ (1 / 4 : ℝ) := by
    rw [div_le_iff₀ (by positivity : 0 < 4 * Real.sqrt (r : ℝ))]
    nlinarith
  have hy_ne : y ≠ 0 := by
    intro hy_zero
    have hunit_distance : ‖x - y‖ = 1 := by rw [hy_zero, sub_zero, hx]
    linarith
  let u' : finiteUnitSphereGridIndex r := ⟨u, hy_ne⟩
  have hnormalized_distance : ‖x - finiteUnitSphereGridPoint r u'‖ ≤
      1 / (2 * Real.sqrt (r : ℝ)) := by
    calc
      ‖x - finiteUnitSphereGridPoint r u'‖ ≤ 2 * ‖x - y‖ := by
        simpa [finiteUnitSphereGridPoint, y, u'] using norm_sub_normalized_le_two x y hx hy_ne
      _ ≤ 2 * (1 / (4 * Real.sqrt (r : ℝ))) :=
        mul_le_mul_of_nonneg_left hy_distance (by norm_num)
      _ = 1 / (2 * Real.sqrt (r : ℝ)) := by ring
  have hbound_nonneg : 0 ≤ 1 / (2 * Real.sqrt (r : ℝ)) := by positivity
  have hsq : ‖x - finiteUnitSphereGridPoint r u'‖ ^ 2 ≤
      (1 / (2 * Real.sqrt (r : ℝ))) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) hbound_nonneg).2 hnormalized_distance
  refine ⟨u', ?_⟩
  calc
    ‖x - finiteUnitSphereGridPoint r u'‖ ^ 2 ≤
        (1 / (2 * Real.sqrt (r : ℝ))) ^ 2 := hsq
    _ = 1 / (4 * (r : ℝ)) := by
      rw [div_pow, mul_pow, Real.sq_sqrt hr_real.le]
      norm_num

end

end MMNNTrain
