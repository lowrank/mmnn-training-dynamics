import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianMomentBounds
import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianInteriorWindow

/-!
# Rescaled source-boundary Gaussian tails

For an interior base point, the rescaled source interval contains `[-U,U]`.
The two remaining oriented interval tails are therefore controlled together
by the full two-sided Gaussian tail.  This module records only that reusable
deterministic estimate, not a covariance-defect conclusion.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped Interval

noncomputable section

/-- The two oriented rescaled boundary tails of a bounded profile are bounded
together by the full two-sided Gaussian tail integral. -/
theorem abs_postKick_rescaledGaussianProfile_tails_le
    (a U P x scale : ℝ) (p : ℝ → ℝ)
    (_ha : 0 ≤ a) (hU : 0 ≤ U) (hP : 0 ≤ P) (hscale : 0 < scale)
    (hx : x ∈ Icc (-1 : ℝ) 1)
    (hleft : U / scale ≤ x + 1) (hright : U / scale ≤ 1 - x)
    (hgauss : Integrable (fun u : ℝ ↦ Real.exp (-a * u ^ 2)))
    (hp : ∀ u, |p u| ≤ P) :
    |(∫ u in scale * (-1 - x)..(-U), Real.exp (-a * u ^ 2) * p u) +
        ∫ u in U..scale * (1 - x), Real.exp (-a * u ^ 2) * p u| ≤
      P * (∫ u in gaussianTwoSidedTailSet U, Real.exp (-a * u ^ 2)) := by
  let L := scale * (-1 - x)
  let R := scale * (1 - x)
  let g : ℝ → ℝ := fun u ↦ Real.exp (-a * u ^ 2)
  let A : Set ℝ := Ioc L (-U)
  let Bset : Set ℝ := Ioc U R
  have hwindow := Icc_neg_subset_postKick_rescaledSourceInterval
    x scale U hscale hU hx hleft hright
  have hL : L ≤ -U := (hwindow ⟨le_rfl, neg_le_self hU⟩).1
  have hR : U ≤ R := (hwindow ⟨neg_le_self hU, le_rfl⟩).2
  have hg_cont : Continuous g := by
    dsimp only [g]
    fun_prop
  have hg_nonneg (u : ℝ) : 0 ≤ g u := Real.exp_pos _ |>.le
  have hg_int : Integrable g := by simpa only [g] using hgauss
  have hleftAbs :
      |∫ u in L..(-U), g u * p u| ≤ P * (∫ u in A, g u) := by
    rw [intervalIntegral.integral_of_le hL, ← Real.norm_eq_abs]
    calc
      ‖∫ u in A, g u * p u‖ ≤ ∫ u in A, P * g u := by
        apply norm_integral_le_of_norm_le (hg_int.const_mul P).integrableOn
        filter_upwards with u
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_nonneg u)]
        simpa only [mul_comm] using
          mul_le_mul_of_nonneg_left (hp u) (hg_nonneg u)
      _ = P * (∫ u in A, g u) := by rw [integral_const_mul]
  have hrightAbs :
      |∫ u in U..R, g u * p u| ≤ P * (∫ u in Bset, g u) := by
    rw [intervalIntegral.integral_of_le hR, ← Real.norm_eq_abs]
    calc
      ‖∫ u in Bset, g u * p u‖ ≤ ∫ u in Bset, P * g u := by
        apply norm_integral_le_of_norm_le (hg_int.const_mul P).integrableOn
        filter_upwards with u
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_nonneg u)]
        simpa only [mul_comm] using
          mul_le_mul_of_nonneg_left (hp u) (hg_nonneg u)
      _ = P * (∫ u in Bset, g u) := by rw [integral_const_mul]
  have hdisjoint : Disjoint A Bset := by
    rw [Set.disjoint_left]
    intro u huA huB
    linarith [huA.2, huB.1]
  have hsubset : A ∪ Bset ⊆ gaussianTwoSidedTailSet U := by
    intro u hu
    rcases hu with huA | huB
    · exact (show U ≤ |u| by
        rw [abs_of_nonpos (huA.2.trans (neg_nonpos.mpr hU))]
        linarith [huA.2])
    · exact (show U ≤ |u| by
        exact huB.1.le.trans (le_abs_self u))
  have htail : (∫ u in A, g u) + (∫ u in Bset, g u) ≤
      ∫ u in gaussianTwoSidedTailSet U, g u := by
    rw [← setIntegral_union hdisjoint measurableSet_Ioc
      hg_int.integrableOn hg_int.integrableOn]
    exact integral_mono_measure
      (Measure.restrict_mono hsubset le_rfl)
      (ae_of_all _ hg_nonneg) hg_int.integrableOn
  change |(∫ u in L..(-U), g u * p u) + ∫ u in U..R, g u * p u| ≤ _
  calc
    |(∫ u in L..(-U), g u * p u) + ∫ u in U..R, g u * p u| ≤
        |∫ u in L..(-U), g u * p u| + |∫ u in U..R, g u * p u| :=
      abs_add_le _ _
    _ ≤ P * (∫ u in A, g u) + P * (∫ u in Bset, g u) :=
      add_le_add hleftAbs hrightAbs
    _ = P * ((∫ u in A, g u) + ∫ u in Bset, g u) := by ring
    _ ≤ P * (∫ u in gaussianTwoSidedTailSet U, g u) := by
      exact mul_le_mul_of_nonneg_left htail hP

/-- With a positive Gaussian coefficient, the preceding rescaled tail is
exponentially small with the explicit broader-Gaussian mass. -/
theorem abs_postKick_rescaledGaussianProfile_tails_le_explicit
    (a U P x scale : ℝ) (p : ℝ → ℝ)
    (ha : 0 < a) (hU : 0 ≤ U) (hP : 0 ≤ P) (hscale : 0 < scale)
    (hx : x ∈ Icc (-1 : ℝ) 1)
    (hleft : U / scale ≤ x + 1) (hright : U / scale ≤ 1 - x)
    (hp : ∀ u, |p u| ≤ P) :
    |(∫ u in scale * (-1 - x)..(-U), Real.exp (-a * u ^ 2) * p u) +
        ∫ u in U..scale * (1 - x), Real.exp (-a * u ^ 2) * p u| ≤
      P * (Real.exp (-(a / 2) * U ^ 2) *
        Real.sqrt (Real.pi / (a / 2))) := by
  calc
    _ ≤ P * (∫ u in gaussianTwoSidedTailSet U, Real.exp (-a * u ^ 2)) :=
      abs_postKick_rescaledGaussianProfile_tails_le
        a U P x scale p ha.le hU hP hscale hx hleft hright
          (integrable_exp_neg_mul_sq ha) hp
    _ ≤ P * (Real.exp (-(a / 2) * U ^ 2) *
        Real.sqrt (Real.pi / (a / 2))) := by
      exact mul_le_mul_of_nonneg_left
        (integral_gaussianTwoSidedTailSet_le ha hU) hP

end

end MMNNTrain
