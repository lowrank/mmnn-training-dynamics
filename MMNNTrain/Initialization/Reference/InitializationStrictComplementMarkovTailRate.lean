import MMNNTrain.Initialization.Fields.Uniform.InitializationMeshResolvedStrictComplementFiberTail

/-!
The scalar rate ledger for the strict-complement Markov tail.

This file does not choose the mesh, degree, cutoff, or Hilbert--Schmidt
scale.  It records the inexpensive final calculation: an HS scale bounded by
a power of `log n` gives an inverse-logarithmic conditional tail after a
larger logarithmic radius is selected.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- The logarithmic radius which absorbs an HS scale of order
`(log n)^A` and leaves an inverse-logarithmic failure exponent `D`. -/
noncomputable def strictComplementMarkovRadius (n : ℕ) (A D : ℝ) : ℝ :=
  (Real.log (n : ℝ)) ^ (A + D + 1)

/-- The radius used for the strict-complement Markov tail is positive once
the logarithmic base exceeds one. -/
theorem strictComplementMarkovRadius_pos {n : ℕ} {A D : ℝ}
    (hlog : 1 < Real.log (n : ℝ)) :
    0 < strictComplementMarkovRadius n A D := by
  unfold strictComplementMarkovRadius
  exact Real.rpow_pos_of_pos (zero_lt_one.trans hlog) _

/-- Squaring the chosen strict-complement radius doubles its exponent. -/
theorem strictComplementMarkovRadius_sq {n : ℕ} (A D : ℝ)
    (hlog : 0 < Real.log (n : ℝ)) :
    strictComplementMarkovRadius n A D ^ 2 =
      (Real.log (n : ℝ)) ^ (2 * (A + D + 1)) := by
  unfold strictComplementMarkovRadius
  rw [← Real.rpow_natCast, ← Real.rpow_mul hlog.le]
  congr 1
  ring

/-- The quadratic Markov charge at the selected radius is at most the
requested inverse logarithmic tolerance, provided the supplied HS scale has
the displayed logarithmic bound. -/
theorem strictComplementMarkov_charge_le_logarithmicTail
    {n : ℕ} (A D rho : ℝ) (hD : 0 ≤ D)
    (hlog : 1 < Real.log (n : ℝ)) (hrho : 0 ≤ rho)
    (hscale : rho ≤ (Real.log (n : ℝ)) ^ A) :
    (1 / 3 : ℝ) * rho ^ 2 / strictComplementMarkovRadius n A D ^ 2 ≤
      (Real.log (n : ℝ)) ^ (-D) := by
  let u : ℝ := Real.log (n : ℝ)
  let radius : ℝ := strictComplementMarkovRadius n A D
  have hu : 1 < u := hlog
  have hu_pos : 0 < u := zero_lt_one.trans hu
  have huA : 0 ≤ u ^ A := (Real.rpow_pos_of_pos hu_pos A).le
  have hscale_sq : rho ^ 2 ≤ u ^ (2 * A) := by
    calc
      rho ^ 2 ≤ (u ^ A) ^ 2 := (sq_le_sq₀ hrho huA).mpr (by simpa only [u] using hscale)
      _ = u ^ (2 * A) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le]
        congr 1
        ring
  have hradius : 0 < radius := by
    simpa only [radius, u] using strictComplementMarkovRadius_pos (A := A) (D := D) hlog
  have hradius_sq : radius ^ 2 = u ^ (2 * (A + D + 1)) := by
    simpa only [radius, u] using strictComplementMarkovRadius_sq A D hu_pos
  have hpower : u ^ (2 * A) ≤ u ^ (-D) * radius ^ 2 := by
    rw [hradius_sq, ← Real.rpow_add hu_pos]
    apply Real.rpow_le_rpow_of_exponent_le hu.le
    linarith
  apply (div_le_iff₀ (sq_pos_of_pos hradius)).mpr
  calc
    (1 / 3 : ℝ) * rho ^ 2 ≤ rho ^ 2 := by
      nlinarith [sq_nonneg rho]
    _ ≤ u ^ (2 * A) := hscale_sq
    _ ≤ u ^ (-D) * radius ^ 2 := hpower

/-- A fiberwise strict-complement Markov bound with logarithmically bounded
HS scale has the stated inverse-logarithmic failure rate.  This is purely a
scalar post-processing lemma, so mesh and degree calibration remain explicit
at the caller. -/
theorem strictComplement_fiber_markovTail_le_logarithmic_of_scale
    {n : ℕ} {E A0 : Type*} [MeasurableSpace E] [MeasurableSpace A0]
    (kappa : Kernel E A0) (e : E) (bad : Set A0) (A D rho : ℝ)
    (hD : 0 ≤ D) (hlog : 1 < Real.log (n : ℝ))
    (hrho : 0 ≤ rho) (hscale : rho ≤ (Real.log (n : ℝ)) ^ A)
    (hmarkov : kappa e bad ≤ ENNReal.ofReal
      ((1 / 3 : ℝ) * rho ^ 2 / strictComplementMarkovRadius n A D ^ 2)) :
    kappa e bad ≤ ENNReal.ofReal ((Real.log (n : ℝ)) ^ (-D)) := by
  exact hmarkov.trans (ENNReal.ofReal_le_ofReal
    (strictComplementMarkov_charge_le_logarithmicTail A D rho hD hlog hrho hscale))

end

end MMNNTrain
