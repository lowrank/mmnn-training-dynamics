import MMNNTrain.Initialization.Compression.Taylor.InitializationGeometricTaylorH10Tail
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
A deterministic Taylor-series majorant for the source-rescaled coordinate.

Bounds on derivatives at the expansion point control Taylor coefficients, but
do not by themselves identify a smooth function with its Taylor series.  The
separate `HasRescaledTaylorExpansionOn` premise below records exactly that
missing analyticity input.  Under it, a Cauchy-scale coefficient envelope gives
an explicit finite Taylor remainder on every subcritical real point.

This module makes no claim that an initialized MMNN coordinate satisfies the
Taylor-series premise or a uniform all-order envelope.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- The coefficient of the source-rescaled Taylor series at zero. -/
def sourceTaylorCoefficient (f : ℝ → ℝ) (m : ℕ) : ℝ :=
  (m.factorial : ℝ)⁻¹ *
    iteratedDerivWithin m (sourceTaylorRescaled f) (Icc 0 1) 0

/-- The `m`-th source-rescaled Taylor-series term at a real point. -/
def sourceTaylorSeriesTerm (f : ℝ → ℝ) (t : ℝ) (m : ℕ) : ℝ :=
  sourceTaylorCoefficient f m * t ^ m

/-- The finite source-rescaled Taylor-series partial sum. -/
def sourceTaylorPartialSum (f : ℝ → ℝ) (M : ℕ) (t : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (M + 1), sourceTaylorSeriesTerm f t m

/-- Exact recovery of the rescaled function by its Taylor series on a set.

This is strictly stronger than differentiability to all finite orders. -/
def HasRescaledTaylorExpansionOn (f : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, sourceTaylorRescaled f t =
    ∑' m : ℕ, sourceTaylorSeriesTerm f t m

/-- The polynomial Taylor expression is the finite source-series partial sum. -/
theorem sourceTaylorPartialSum_eq_taylorWithinEval (f : ℝ → ℝ) (M : ℕ) (t : ℝ) :
    sourceTaylorPartialSum f M t =
      taylorWithinEval (sourceTaylorRescaled f) M (Icc 0 1) 0 t := by
  unfold sourceTaylorPartialSum sourceTaylorSeriesTerm sourceTaylorCoefficient
  simp only [taylor_within_apply, sub_zero]
  apply Finset.sum_congr rfl
  intro m _
  ring

/-- A Cauchy-scale derivative bound at zero bounds each source Taylor
coefficient after the factorial is divided out. -/
theorem abs_sourceTaylorCoefficient_le_of_cauchy_envelope
    {f : ℝ → ℝ} {A q : ℝ}
    (hderiv : ∀ m : ℕ,
      ‖iteratedDerivWithin m (sourceTaylorRescaled f) (Icc 0 1) 0‖ ≤
        A * m.factorial * q ^ m) (m : ℕ) :
    |sourceTaylorCoefficient f m| ≤ A * q ^ m := by
  have hd : |iteratedDerivWithin m (sourceTaylorRescaled f) (Icc 0 1) 0| ≤
      A * m.factorial * q ^ m := by
    simpa only [Real.norm_eq_abs] using hderiv m
  have hfac : (m.factorial : ℝ) ≠ 0 := by positivity
  rw [sourceTaylorCoefficient, abs_mul, abs_inv,
    abs_of_nonneg (Nat.cast_nonneg _)]
  calc
    (m.factorial : ℝ)⁻¹ *
        |iteratedDerivWithin m (sourceTaylorRescaled f) (Icc 0 1) 0| ≤
      (m.factorial : ℝ)⁻¹ * (A * m.factorial * q ^ m) :=
        mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = A * q ^ m := by field_simp [hfac]

/-- The pointwise Taylor terms are dominated by the scalar geometric series
with ratio `q * |t|`. -/
theorem abs_sourceTaylorSeriesTerm_le_of_cauchy_envelope
    {f : ℝ → ℝ} {A q : ℝ}
    (hderiv : ∀ m : ℕ,
      ‖iteratedDerivWithin m (sourceTaylorRescaled f) (Icc 0 1) 0‖ ≤
        A * m.factorial * q ^ m) (t : ℝ) (m : ℕ) :
    |sourceTaylorSeriesTerm f t m| ≤ A * (q * |t|) ^ m := by
  rw [sourceTaylorSeriesTerm, abs_mul, abs_pow]
  calc
    |sourceTaylorCoefficient f m| * |t| ^ m ≤
        (A * q ^ m) * |t| ^ m :=
      mul_le_mul_of_nonneg_right
        (abs_sourceTaylorCoefficient_le_of_cauchy_envelope hderiv m)
        (pow_nonneg (abs_nonneg _) _)
    _ = A * (q * |t|) ^ m := by rw [mul_pow]; ring

/-- If the rescaled function is known to equal its Taylor series, then the
all-order derivative envelope gives an explicit finite Taylor remainder at a
point strictly inside the majorant radius. -/
theorem abs_sub_sourceTaylorPartialSum_le_of_taylor_expansion
    {f : ℝ → ℝ} {s : Set ℝ} {A q : ℝ} (hq : 0 ≤ q)
    (hderiv : ∀ m : ℕ,
      ‖iteratedDerivWithin m (sourceTaylorRescaled f) (Icc 0 1) 0‖ ≤
        A * m.factorial * q ^ m)
    (hexpansion : HasRescaledTaylorExpansionOn f s)
    (M : ℕ) {t : ℝ} (ht : t ∈ s) (hqt : q * |t| < 1) :
    |sourceTaylorRescaled f t - sourceTaylorPartialSum f M t| ≤
      A * (q * |t|) ^ (M + 1) * (1 - q * |t|)⁻¹ := by
  let rho : ℝ := q * |t|
  have hrho : 0 ≤ rho := mul_nonneg hq (abs_nonneg _)
  have hterm : ∀ m : ℕ, |sourceTaylorSeriesTerm f t m| ≤ A * rho ^ m := by
    intro m
    simpa only [rho] using
      abs_sourceTaylorSeriesTerm_le_of_cauchy_envelope hderiv t m
  have hmajor : Summable (fun m : ℕ => A * rho ^ m) :=
    (summable_geometric_of_lt_one hrho (by simpa only [rho] using hqt)).mul_left A
  have hseries : Summable (sourceTaylorSeriesTerm f t) :=
    hmajor.of_norm_bounded (fun m => by
      simpa only [Real.norm_eq_abs] using hterm m)
  have htailmajor : HasSum (fun m : ℕ =>
      (A * rho ^ (M + 1)) * rho ^ m)
      ((A * rho ^ (M + 1)) * (1 - rho)⁻¹) :=
    (hasSum_geometric_of_lt_one hrho (by simpa only [rho] using hqt)).mul_left
      (A * rho ^ (M + 1))
  change |sourceTaylorRescaled f t - sourceTaylorPartialSum f M t| ≤
    (A * rho ^ (M + 1)) * (1 - rho)⁻¹
  unfold sourceTaylorPartialSum
  rw [hexpansion t ht, ← hseries.sum_add_tsum_nat_add (M + 1), add_sub_cancel_left]
  refine tsum_of_norm_bounded
    (f := fun m : ℕ => sourceTaylorSeriesTerm f t (m + (M + 1))) htailmajor ?_
  intro m
  rw [Real.norm_eq_abs]
  calc
    |sourceTaylorSeriesTerm f t (m + (M + 1))| ≤
        A * rho ^ (m + (M + 1)) := hterm _
    _ = (A * rho ^ (M + 1)) * rho ^ m := by rw [pow_add]; ring

/-- The same Taylor-series majorant written with Mathlib's Taylor evaluator. -/
theorem abs_sub_taylorWithinEval_le_of_taylor_expansion
    {f : ℝ → ℝ} {s : Set ℝ} {A q : ℝ} (hq : 0 ≤ q)
    (hderiv : ∀ m : ℕ,
      ‖iteratedDerivWithin m (sourceTaylorRescaled f) (Icc 0 1) 0‖ ≤
        A * m.factorial * q ^ m)
    (hexpansion : HasRescaledTaylorExpansionOn f s)
    (M : ℕ) {t : ℝ} (ht : t ∈ s) (hqt : q * |t| < 1) :
    |sourceTaylorRescaled f t -
        taylorWithinEval (sourceTaylorRescaled f) M (Icc 0 1) 0 t| ≤
      A * (q * |t|) ^ (M + 1) * (1 - q * |t|)⁻¹ := by
  rw [← sourceTaylorPartialSum_eq_taylorWithinEval]
  exact abs_sub_sourceTaylorPartialSum_le_of_taylor_expansion hq hderiv
    hexpansion M ht hqt

end

end MMNNTrain
