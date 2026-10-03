import MMNNTrain.Initialization.Reference.InitializationPositiveStrictLocalizedFineLogTail
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickNormalizedTargetSharpEntry

/-!
# Positive-cutoff strict-projection chord error

The renewal-scale complement radius is much larger than the old zero-cutoff
radius. A common subpower cap on the other four factors nevertheless makes
its chord error smaller than one. This isolates the remaining quantitative
task of bounding the finite-rank high-source radius itself.
-/

namespace MMNNTrain

open Filter Topology

noncomputable section

/-- A logarithmic hidden rank is eventually smaller than the subpower scale
used to absorb the renewal-cutoff chord error. -/
theorem eventually_logarithmicHiddenRank_cast_le_fortiethPower (R : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      (logarithmicHiddenRank R n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 40) := by
  have hsmall :=
    ((isLittleO_log_rpow_rpow_atTop R (by norm_num : (0 : ℝ) < 1 / 40)).comp_tendsto
      tendsto_natCast_atTop_atTop).const_mul_left 2
  have hlarge : ∀ᶠ n : ℕ in atTop, 2 ≤ (n : ℝ) ^ ((1 : ℝ) / 40) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 40)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 2)
  filter_upwards [hsmall.eventuallyLE, hlarge, eventually_ge_atTop 2] with
    n hsmall hlarge hn
  have hnreal : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hpow : (Real.log (n : ℝ)) ^ R ≤
      (n : ℝ) ^ ((1 : ℝ) / 40) / 2 := by
    have hbound : |2 * (Real.log (n : ℝ)) ^ R| ≤
        (n : ℝ) ^ ((1 : ℝ) / 40) := by
      simpa only [Function.comp_apply, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg hnreal _)] using hsmall
    have hraw := (le_abs_self (2 * (Real.log (n : ℝ)) ^ R)).trans hbound
    linarith
  have hceil : (logarithmicHiddenRank R n : ℝ) <
      (Real.log (n : ℝ)) ^ R + 1 := by
    unfold logarithmicHiddenRank
    exact Nat.ceil_lt_add_one (Real.rpow_nonneg
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))) _)
  linarith

/-- A fixed logarithmic kick exponent obeys the same subpower cap. -/
theorem eventually_abs_log_rpow_le_fortiethPower (lambda : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      |(Real.log (n : ℝ)) ^ lambda| ≤ (n : ℝ) ^ ((1 : ℝ) / 40) := by
  have hsmall :=
    (isLittleO_log_rpow_rpow_atTop lambda
      (by norm_num : (0 : ℝ) < 1 / 40)).comp_tendsto
        tendsto_natCast_atTop_atTop
  filter_upwards [hsmall.eventuallyLE] with n hn
  simpa only [Function.comp_apply, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] using hn

/-- A fourth-power inverse complement radius absorbs the rank, kick, entry,
and high-source factors once each is bounded by the same large scale. -/
theorem positiveCutoff_projectionChordError_le_one_of_subpowerCaps
    (r : ℕ) (expansion B S highRadius complementRadius x : ℝ)
    (hx : 5 ≤ x) (hrank : (r : ℝ) ≤ x) (hexpansion : |expansion| ≤ x)
    (hB : 0 ≤ B) (hBcap : B ≤ x) (hS : 0 ≤ S) (hScap : S ≤ x)
    (hhigh : 0 ≤ highRadius) (hhighcap : highRadius ≤ x)
    (hcomp : 0 ≤ complementRadius) (hcompcap : complementRadius ≤ 1 / x ^ 4) :
    (r : ℝ) * |expansion| *
        (complementRadius * (B + S + 2 * highRadius + complementRadius)) ≤ 1 := by
  have hxpos : 0 < x := by linarith
  have hxpow : 1 ≤ x ^ 4 := by
    have hone : (1 : ℝ) ≤ x := by linarith
    simpa using (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hone 4)
  have hcompOne : complementRadius ≤ 1 := by
    calc
      complementRadius ≤ 1 / x ^ 4 := hcompcap
      _ ≤ 1 := by
        apply (div_le_iff₀ (by positivity : 0 < x ^ 4)).mpr
        linarith
  have hbracket : B + S + 2 * highRadius + complementRadius ≤ 5 * x := by
    linarith
  have hbracketNonneg : 0 ≤ B + S + 2 * highRadius + complementRadius := by
    positivity
  calc
    (r : ℝ) * |expansion| *
        (complementRadius * (B + S + 2 * highRadius + complementRadius)) ≤
      x * x * ((1 / x ^ 4) * (5 * x)) := by
        gcongr
    _ = 5 / x := by field_simp
    _ ≤ 1 := by
      apply (div_le_iff₀ hxpos).mpr
      linarith

/-- The same estimate at the renewal complement radius `n⁻¹ᐟ¹⁰`.
The open hypothesis is a `n¹ᐟ⁴⁰` cap on the finite-rank high-source radius,
alongside the elementary rank, kick, and entry caps. -/
theorem positiveCutoff_projectionChordError_le_one_of_widthCaps
    (n r : ℕ) (expansion B S highRadius : ℝ)
    (hn : 0 < n) (hx : 5 ≤ (n : ℝ) ^ ((1 : ℝ) / 40))
    (hrank : (r : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 40))
    (hexpansion : |expansion| ≤ (n : ℝ) ^ ((1 : ℝ) / 40))
    (hB : 0 ≤ B) (hBcap : B ≤ (n : ℝ) ^ ((1 : ℝ) / 40))
    (hS : 0 ≤ S) (hScap : S ≤ (n : ℝ) ^ ((1 : ℝ) / 40))
    (hhigh : 0 ≤ highRadius)
    (hhighcap : highRadius ≤ (n : ℝ) ^ ((1 : ℝ) / 40)) :
    (r : ℝ) * |expansion| *
      (((n : ℝ) ^ (-(1 : ℝ) / 10)) *
        (B + S + 2 * highRadius + (n : ℝ) ^ (-(1 : ℝ) / 10))) ≤ 1 := by
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast hn
  have hcomp : (n : ℝ) ^ (-(1 : ℝ) / 10) =
      1 / ((n : ℝ) ^ ((1 : ℝ) / 40)) ^ 4 := by
    rw [show -(1 : ℝ) / 10 = -((1 : ℝ) / 10) by ring,
      Real.rpow_neg hnreal.le, inv_eq_one_div, ← Real.rpow_natCast,
      ← Real.rpow_mul hnreal.le]
    congr 1
    norm_num
  rw [hcomp]
  exact positiveCutoff_projectionChordError_le_one_of_subpowerCaps
    r expansion B S highRadius
      (1 / ((n : ℝ) ^ ((1 : ℝ) / 40)) ^ 4)
      ((n : ℝ) ^ ((1 : ℝ) / 40)) hx hrank hexpansion hB hBcap hS hScap
      hhigh hhighcap (by positivity) le_rfl

/-- On the manuscript logarithmic rank and kick schedule, only the Gaussian
entry cap and the finite-rank high-source radius still need a subpower bound
to make the positive-cutoff chord error at most one. -/
theorem eventually_positiveCutoff_projectionChordError_le_one_of_sourceCaps
    (target : RealTrigPolynomial) (R lambda : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let x := (n : ℝ) ^ ((1 : ℝ) / 40)
      ∀ B highRadius : ℝ,
        0 ≤ B → B ≤ x → 0 ≤ highRadius → highRadius ≤ x →
          (r : ℝ) * |(Real.log (n : ℝ)) ^ lambda| *
            (((n : ℝ) ^ (-(1 : ℝ) / 10)) *
              (B + target.coefficientSum + 2 * highRadius +
                (n : ℝ) ^ (-(1 : ℝ) / 10))) ≤ 1 := by
  have hrank := eventually_logarithmicHiddenRank_cast_le_fortiethPower R
  have hexpansion := eventually_abs_log_rpow_le_fortiethPower lambda
  have hwidth : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 40)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 40)).comp
      tendsto_natCast_atTop_atTop
  have hx := hwidth.eventually (eventually_ge_atTop 5)
  have htarget := hwidth.eventually
    (eventually_ge_atTop target.coefficientSum)
  filter_upwards [hrank, hexpansion, hx, htarget, eventually_ge_atTop 1] with
    n hrank hexpansion hx htarget hn
  dsimp only
  intro B highRadius hB hBcap hhigh hhighcap
  exact positiveCutoff_projectionChordError_le_one_of_widthCaps n
    (logarithmicHiddenRank R n) ((Real.log (n : ℝ)) ^ lambda)
    B target.coefficientSum highRadius (by omega) hx hrank hexpansion
    hB hBcap target.coefficientSum_nonneg htarget hhigh hhighcap

/-- At the shared Gaussian entry quantile, the only remaining scalar input
for the positive-cutoff chord error is the finite-rank high-source radius cap. -/
theorem eventually_positiveCutoff_projectionChordError_le_one_of_highRadiusCap
    (target : RealTrigPolynomial) (R lambda D : ℝ) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let x := (n : ℝ) ^ ((1 : ℝ) / 40)
      let B := fullEntryGaussianTrainableThreshold n r
        (logarithmicTailTolerance n D)
      ∀ highRadius : ℝ, 0 ≤ highRadius → highRadius ≤ x →
        (r : ℝ) * |(Real.log (n : ℝ)) ^ lambda| *
          (((n : ℝ) ^ (-(1 : ℝ) / 10)) *
            (B + target.coefficientSum + 2 * highRadius +
              (n : ℝ) ^ (-(1 : ℝ) / 10))) ≤ 1 := by
  have hscalar := eventually_positiveCutoff_projectionChordError_le_one_of_sourceCaps
    target R lambda
  have hB := eventually_fullEntryGaussianTrainableThreshold_logarithmicRank_le_one_eighth
    (R := R) hD
  have hwidth : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 40)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 40)).comp
      tendsto_natCast_atTop_atTop
  have hx := hwidth.eventually (eventually_ge_atTop 5)
  filter_upwards [hscalar, hB, hx] with n hscalar hB hx
  dsimp only at hscalar hB ⊢
  intro highRadius hhigh hhighcap
  have hBnonneg : 0 ≤ fullEntryGaussianTrainableThreshold n
      (logarithmicHiddenRank R n) (logarithmicTailTolerance n D) :=
    Real.sqrt_nonneg _
  exact hscalar _ _ hBnonneg (by linarith) hhigh hhighcap

#print axioms positiveCutoff_projectionChordError_le_one_of_subpowerCaps
#print axioms positiveCutoff_projectionChordError_le_one_of_widthCaps
#print axioms eventually_logarithmicHiddenRank_cast_le_fortiethPower
#print axioms eventually_abs_log_rpow_le_fortiethPower
#print axioms eventually_positiveCutoff_projectionChordError_le_one_of_sourceCaps
#print axioms eventually_positiveCutoff_projectionChordError_le_one_of_highRadiusCap

end

end MMNNTrain
