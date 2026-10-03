import MMNNTrain.Model.Analysis.BoundedIntervalSobolev10
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
Additive algebra for the smooth-core bounded-interval `H^10` jet.

The project uses a concrete finite derivative jet rather than an abstract weak
Sobolev completion.  These exact identities are the economical algebra needed
to bound finite polynomial representatives by their coefficientwise jets.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The smooth-core `H^10` jet of the zero function is zero. -/
theorem normalizedIntervalH10JetOfContDiff_zero :
    normalizedIntervalH10JetOfContDiff (0 : ℝ → ℝ) contDiff_const = 0 := by
  apply PiLp.ext
  intro m
  rw [normalizedIntervalH10JetOfContDiff_apply]
  apply Lp.ext
  unfold normalizedIntervalIteratedDerivL2
  filter_upwards [
    (normalizedInterval_iteratedDeriv_memLpTwo (0 : ℝ → ℝ) contDiff_const m).coeFn_toLp,
    Lp.coeFn_zero ℝ 2 normalizedIntervalMeasure] with x hzero hzeroLp
  rw [hzero]
  rw [iteratedDeriv_const_zero]
  simp only [WithLp.ofLp_zero, Pi.zero_apply]
  exact hzeroLp.symm

/-- The smooth-core bounded-interval `H^10` norm of zero vanishes. -/
theorem normalizedIntervalH10Norm_zero :
    normalizedIntervalH10Norm (0 : ℝ → ℝ) contDiff_const = 0 := by
  unfold normalizedIntervalH10Norm
  rw [normalizedIntervalH10JetOfContDiff_zero, norm_zero]

/-- The smooth-core `H^10` jet preserves addition. -/
theorem normalizedIntervalH10JetOfContDiff_add (f g : ℝ → ℝ)
    (hf : ContDiff ℝ 10 f) (hg : ContDiff ℝ 10 g) :
    normalizedIntervalH10JetOfContDiff (f + g) (hf.add hg) =
      normalizedIntervalH10JetOfContDiff f hf + normalizedIntervalH10JetOfContDiff g hg := by
  apply PiLp.ext
  intro m
  change normalizedIntervalIteratedDerivL2 (f + g) (hf.add hg) m =
    normalizedIntervalIteratedDerivL2 f hf m + normalizedIntervalIteratedDerivL2 g hg m
  apply Lp.ext
  unfold normalizedIntervalIteratedDerivL2
  filter_upwards [
    (normalizedInterval_iteratedDeriv_memLpTwo (f + g) (hf.add hg) m).coeFn_toLp,
    (normalizedInterval_iteratedDeriv_memLpTwo f hf m).coeFn_toLp,
    (normalizedInterval_iteratedDeriv_memLpTwo g hg m).coeFn_toLp,
    Lp.coeFn_add
      ((normalizedInterval_iteratedDeriv_memLpTwo f hf m).toLp (iteratedDeriv m f))
      ((normalizedInterval_iteratedDeriv_memLpTwo g hg m).toLp (iteratedDeriv m g))] with
      x hsum hleft hright hadd
  rw [hsum]
  have hmf : ContDiffAt ℝ m.1 f x :=
    (hf.of_le (by exact_mod_cast Nat.le_of_lt_succ m.2)).contDiffAt
  have hmg : ContDiffAt ℝ m.1 g x :=
    (hg.of_le (by exact_mod_cast Nat.le_of_lt_succ m.2)).contDiffAt
  calc
    iteratedDeriv m.1 (f + g) x =
        iteratedDeriv m.1 f x + iteratedDeriv m.1 g x :=
      iteratedDeriv_add hmf hmg
    _ = ((↑((normalizedInterval_iteratedDeriv_memLpTwo f hf m).toLp
        (iteratedDeriv m f)) : ℝ → ℝ) x) +
        ((↑((normalizedInterval_iteratedDeriv_memLpTwo g hg m).toLp
          (iteratedDeriv m g)) : ℝ → ℝ) x) := by rw [hleft, hright]
    _ = ((↑((normalizedInterval_iteratedDeriv_memLpTwo f hf m).toLp
        (iteratedDeriv m f) +
          (normalizedInterval_iteratedDeriv_memLpTwo g hg m).toLp
            (iteratedDeriv m g)) : ℝ → ℝ) x) := hadd.symm

/-- The smooth-core bounded-interval `H^10` norm obeys the triangle
inequality with the explicit smoothness witnesses. -/
theorem normalizedIntervalH10Norm_add_le (f g : ℝ → ℝ)
    (hf : ContDiff ℝ 10 f) (hg : ContDiff ℝ 10 g) :
    normalizedIntervalH10Norm (f + g) (hf.add hg) ≤
      normalizedIntervalH10Norm f hf + normalizedIntervalH10Norm g hg := by
  unfold normalizedIntervalH10Norm
  rw [normalizedIntervalH10JetOfContDiff_add]
  exact norm_add_le _ _

end

end MMNNTrain
