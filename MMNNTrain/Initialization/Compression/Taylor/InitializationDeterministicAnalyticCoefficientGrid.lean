import MMNNTrain.Initialization.Compression.Taylor.InitializationDeterministicAnalyticCurveNet
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Explicit finite coefficient grids for analytic-curve Taylor jets

The Taylor jet of a curve has finitely many real coordinates.  This file gives
a constructive product grid for those coordinates, proves its exact
cardinality and logarithmic entropy, and proves the required Euclidean
covering radius by coordinatewise flooring.
-/

namespace MMNNTrain

noncomputable section

/-- Indices for a `q`-dimensional grid with `L + 1` sites in each coordinate. -/
abbrev analyticCoefficientGridIndex (q L : ℕ) := Fin q → Fin (L + 1)

/-- The rectangular grid on `[-R, -R + step * L]`. -/
def analyticCoefficientGridCenter (q L : ℕ) (R step : ℝ)
    (u : analyticCoefficientGridIndex q L) : EuclideanSpace ℝ (Fin q) :=
  WithLp.toLp 2 (fun i ↦ -R + step * (u i : ℝ))

/-- The constructive coefficient grid has exactly `(L + 1)^q` indexed centers. -/
theorem card_analyticCoefficientGridIndex (q L : ℕ) :
    Fintype.card (analyticCoefficientGridIndex q L) = (L + 1) ^ q := by
  simp [analyticCoefficientGridIndex]

/-- Exact logarithmic entropy of the coefficient grid. -/
theorem log_card_analyticCoefficientGridIndex (q L : ℕ) :
    Real.log (Fintype.card (analyticCoefficientGridIndex q L) : ℝ) =
      (q : ℝ) * Real.log (L + 1 : ℕ) := by
  rw [card_analyticCoefficientGridIndex, Nat.cast_pow, Real.log_pow]

/-- A box of coordinate radius `R` is covered by the explicit grid whenever
the last grid point reaches the other side of the box.  The Euclidean radius
is `√q * step`; no compactness or choice of abstract covering is used. -/
theorem exists_analyticCoefficientGridCenter_norm_sub_le
    (q L : ℕ) {R step : ℝ} (hstep : 0 < step)
    (hreach : 2 * R ≤ step * L) (x : EuclideanSpace ℝ (Fin q))
    (hx : ∀ i, |x i| ≤ R) :
    ∃ u : analyticCoefficientGridIndex q L,
      ‖x - analyticCoefficientGridCenter q L R step u‖ ≤ Real.sqrt q * step := by
  let y : Fin q → ℝ := fun i ↦ x i + R
  have hy_nonneg (i : Fin q) : 0 ≤ y i := by
    dsimp only [y]
    linarith [neg_le_of_abs_le (hx i)]
  have hy_le (i : Fin q) : y i ≤ 2 * R := by
    dsimp only [y]
    linarith [le_of_abs_le (hx i)]
  let k : Fin q → ℕ := fun i ↦ ⌊y i / step⌋₊
  have hk_le (i : Fin q) : k i ≤ L := by
    have hdiv_nonneg : 0 ≤ y i / step := div_nonneg (hy_nonneg i) hstep.le
    have hdiv_le : y i / step ≤ (L : ℝ) := by
      rw [div_le_iff₀ hstep]
      exact (hy_le i).trans (by simpa [mul_comm] using hreach)
    dsimp only [k]
    exact_mod_cast (Nat.floor_le hdiv_nonneg).trans hdiv_le
  let u : analyticCoefficientGridIndex q L :=
    fun i ↦ ⟨k i, Nat.lt_succ_iff.mpr (hk_le i)⟩
  refine ⟨u, ?_⟩
  have hcoordinate (i : Fin q) :
      |x i - analyticCoefficientGridCenter q L R step u i| ≤ step := by
    have hdiv_nonneg : 0 ≤ y i / step := div_nonneg (hy_nonneg i) hstep.le
    have hfrac_nonneg : 0 ≤ y i / step - (k i : ℝ) := by
      dsimp only [k]
      exact Nat.zero_le_self_sub_floor hdiv_nonneg
    have hfrac_lt : y i / step - (k i : ℝ) < 1 := by
      dsimp only [k]
      exact Nat.self_sub_floor_lt_one _
    have heq : x i - (-R + step * (k i : ℝ)) =
        step * (y i / step - (k i : ℝ)) := by
      dsimp only [y]
      field_simp
      ring
    change |x i - (-R + step * (k i : ℝ))| ≤ step
    rw [heq, abs_mul, abs_of_pos hstep, abs_of_nonneg hfrac_nonneg]
    nlinarith
  rw [EuclideanSpace.norm_eq]
  have henergy :
      (∑ i : Fin q, ‖(x - analyticCoefficientGridCenter q L R step u) i‖ ^ 2) ≤
        (q : ℝ) * step ^ 2 := by
    calc
      _ ≤ ∑ _i : Fin q, step ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [PiLp.sub_apply, Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hcoordinate i) 2
      _ = (q : ℝ) * step ^ 2 := by simp
  calc
    Real.sqrt (∑ i : Fin q, ‖(x - analyticCoefficientGridCenter q L R step u) i‖ ^ 2) ≤
        Real.sqrt ((q : ℝ) * step ^ 2) := Real.sqrt_le_sqrt henergy
    _ = Real.sqrt q * step := by
      rw [Real.sqrt_mul (Nat.cast_nonneg q), Real.sqrt_sq_eq_abs, abs_of_pos hstep]

/-- Specialization to the Taylor-jet coordinate dimension `r * (d + 1)`. -/
theorem exists_analyticTaylorJetCoefficientGridCenter_norm_sub_le
    (r d L : ℕ) {R step : ℝ} (hstep : 0 < step)
    (hreach : 2 * R ≤ step * L)
    (x : EuclideanSpace ℝ (Fin (r * (d + 1))))
    (hx : ∀ i, |x i| ≤ R) :
    ∃ u : analyticCoefficientGridIndex (r * (d + 1)) L,
      ‖x - analyticCoefficientGridCenter (r * (d + 1)) L R step u‖ ≤
        Real.sqrt (r * (d + 1) : ℕ) * step :=
  exists_analyticCoefficientGridCenter_norm_sub_le
    (r * (d + 1)) L hstep hreach x hx

end

end MMNNTrain
