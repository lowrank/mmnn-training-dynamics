import MMNNTrain.Initialization.Compression.Legendre.InitializationShiftedLegendreTests
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Lp.PiLp

/-!
The bounded-interval `H^10` interface used by the analytic compression step.

Mathlib's current Sobolev development is for whole-space tempered
distributions. For the analytic functions occurring in the MMNN entry map,
the classical bounded-interval norm is exactly the `L²` norm of the first
eleven derivatives. This file formalizes that smooth core as a finite Hilbert
jet. It deliberately does *not* identify arbitrary `L²` jets with weak
Sobolev functions: that closedness/weak-derivative construction, and the
Legendre inverse and Bernstein-ellipse estimates, remain separate analytic
work.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- Normalized source `L²` on the manuscript's interval `[-1, 1]`. -/
abbrev NormalizedIntervalL2 := Lp ℝ 2 normalizedIntervalMeasure

/-- The finite Hilbert jet of derivative orders `0, …, 10`. For a smooth
function this is the classical bounded-interval `H^10` norm, with the
normalized source measure used throughout the project. -/
abbrev NormalizedIntervalH10Jet :=
  PiLp 2 (fun _ : Fin 11 => NormalizedIntervalL2)

/-- A globally `C^{10}` real function has an `L²` representative for every
derivative needed by the bounded-interval `H^10` norm. -/
theorem normalizedInterval_iteratedDeriv_memLpTwo (f : ℝ → ℝ)
    (hf : ContDiff ℝ 10 f) (m : Fin 11) :
    MemLp (iteratedDeriv m f) 2 normalizedIntervalMeasure := by
  have hm : m.1 ≤ 10 := Nat.le_of_lt_succ m.2
  have hcontinuous : Continuous (iteratedDeriv m.1 f) :=
    hf.continuous_iteratedDeriv m.1 (by exact_mod_cast hm)
  rw [memLp_two_iff_integrable_sq
    hcontinuous.aestronglyMeasurable]
  rw [normalizedIntervalMeasure]
  exact (hcontinuous.pow 2).integrableOn_Icc
    |>.smul_measure (by norm_num)

/-- The `m`th derivative of a smooth function, represented in normalized
source `L²`. -/
def normalizedIntervalIteratedDerivL2 (f : ℝ → ℝ) (hf : ContDiff ℝ 10 f)
    (m : Fin 11) : NormalizedIntervalL2 :=
  (normalizedInterval_iteratedDeriv_memLpTwo f hf m).toLp (iteratedDeriv m f)

/-- The normalized bounded-interval `H^10` jet of a smooth function. -/
def normalizedIntervalH10JetOfContDiff (f : ℝ → ℝ) (hf : ContDiff ℝ 10 f) :
    NormalizedIntervalH10Jet :=
  WithLp.toLp 2 (fun m => normalizedIntervalIteratedDerivL2 f hf m)

/-- The classical normalized bounded-interval `H^10` norm on the smooth
core. This is a real norm functional; extending it from the smooth core to
the full weak Sobolev completion is intentionally not claimed here. -/
def normalizedIntervalH10Norm (f : ℝ → ℝ) (hf : ContDiff ℝ 10 f) : ℝ :=
  ‖normalizedIntervalH10JetOfContDiff f hf‖

/-- The jet records the designated `L²` representative in each derivative
coordinate. -/
@[simp] theorem normalizedIntervalH10JetOfContDiff_apply (f : ℝ → ℝ)
    (hf : ContDiff ℝ 10 f) (m : Fin 11) :
    normalizedIntervalH10JetOfContDiff f hf m =
      normalizedIntervalIteratedDerivL2 f hf m :=
  rfl

/-- The squared smooth-core `H^10` norm is the sum of the squared normalized
`L²` derivative norms. -/
theorem normalizedIntervalH10Norm_sq (f : ℝ → ℝ) (hf : ContDiff ℝ 10 f) :
    normalizedIntervalH10Norm f hf ^ 2 =
      ∑ m : Fin 11, ‖normalizedIntervalIteratedDerivL2 f hf m‖ ^ 2 := by
  simpa only [normalizedIntervalH10Norm, normalizedIntervalH10JetOfContDiff_apply] using
    (PiLp.norm_sq_eq_of_L2 (fun _ : Fin 11 => NormalizedIntervalL2)
      (normalizedIntervalH10JetOfContDiff f hf))

/-- Every derivative coordinate is dominated by the smooth-core `H^10`
norm. -/
theorem norm_normalizedIntervalIteratedDerivL2_le_normalizedIntervalH10Norm
    (f : ℝ → ℝ) (hf : ContDiff ℝ 10 f) (m : Fin 11) :
    ‖normalizedIntervalIteratedDerivL2 f hf m‖ ≤ normalizedIntervalH10Norm f hf := by
  simpa only [normalizedIntervalH10Norm, normalizedIntervalH10JetOfContDiff_apply] using
    (PiLp.norm_apply_le (normalizedIntervalH10JetOfContDiff f hf) m)

/-- The nonnegative finite-column Hilbert--Schmidt quantity associated with
`H^10` jets. Once the scalar Legendre estimate is proved, applying it to
each column produces the manuscript's Hilbert--Schmidt compression estimate
through this definition. -/
def normalizedIntervalH10JetHSNorm {n : ℕ}
    (E : Fin n → NormalizedIntervalH10Jet) : ℝ :=
  √(∑ k, ‖E k‖ ^ 2)

/-- Squaring the finite-column `H^10` Hilbert--Schmidt quantity recovers the
sum of the squared column norms. -/
theorem normalizedIntervalH10JetHSNorm_sq {n : ℕ}
    (E : Fin n → NormalizedIntervalH10Jet) :
    normalizedIntervalH10JetHSNorm E ^ 2 = ∑ k, ‖E k‖ ^ 2 := by
  rw [normalizedIntervalH10JetHSNorm, Real.sq_sqrt]
  exact Finset.sum_nonneg fun k _ => sq_nonneg ‖E k‖

/-- A named, non-axiomatic statement of the scalar analytic ingredient still
needed for the manuscript's compression. The envelope factor is explicit, so
the predicate does not make an impossible uniform assertion over all smooth
functions. A future Legendre construction must prove this predicate for its
own approximation map and analytic-envelope functional. -/
def HasNormalizedIntervalH10LegendreTailEstimate
    (P : ℕ → (ℝ → ℝ) → ℝ → ℝ) (envelope : (ℝ → ℝ) → ℝ) (C ρ : ℝ) : Prop :=
  ∀ (f : ℝ → ℝ) (hf : ContDiff ℝ 10 f) (M : ℕ),
    1 < ρ →
    ∀ hP : ContDiff ℝ 10 (P M f),
      normalizedIntervalH10Norm (f - P M f) (hf.sub hP) ≤
        C * (M + 1 : ℝ) ^ 22 * ρ ^ (-(M : ℤ) : ℝ) * envelope f

end

end MMNNTrain
