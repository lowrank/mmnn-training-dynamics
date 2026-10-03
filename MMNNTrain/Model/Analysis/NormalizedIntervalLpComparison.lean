import MMNNTrain.Model.Analysis.BoundedIntervalSobolev10
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# `L²` to `Lᵖ` comparison on the normalized source interval

Continuous functions are bounded on the support of `normalizedIntervalMeasure`.
On this probability space, the usual monotonicity of `Lᵖ` seminorms therefore
gives a direct bound of the normalized `L²` norm by the `p`th source moment.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- A continuous real function belongs to every `Lᵖ` space for the normalized
source measure. The bound is needed only on the measure's support `[-1, 1]`. -/
theorem memLp_normalizedIntervalMeasure_of_continuous
    (f : ℝ → ℝ) (hf : Continuous f) (p : ENNReal) :
    MemLp f p normalizedIntervalMeasure := by
  let : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  have hsource : ∀ᵐ x ∂normalizedIntervalMeasure, x ∈ Icc (-1 : ℝ) 1 := by
    rw [normalizedIntervalMeasure]
    exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) (1 / 2 : ENNReal)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [hsource] with x hx
  exact hC x hx

/-- The canonical normalized-interval `L²` representative of a continuous
real function. -/
def continuousNormalizedIntervalL2 (f : ℝ → ℝ) (hf : Continuous f) :
    NormalizedIntervalL2 :=
  (memLp_normalizedIntervalMeasure_of_continuous f hf 2).toLp f

/-- For `p ≥ 2`, the `p`th power of any normalized source `L²` representative
of a continuous function is at most its `p`th absolute moment. The explicit
`MemLp` input lets callers use the representative already built by a smooth
jet, rather than converting to this file's canonical representative. -/
theorem normalizedIntervalL2_rpow_le_lintegral_abs_rpow
    (f : ℝ → ℝ) (hf : Continuous f)
    (hL2 : MemLp f 2 normalizedIntervalMeasure) {p : ℝ} (hp : 2 ≤ p) :
    ENNReal.ofReal (‖hL2.toLp f‖ ^ p) ≤
      ∫⁻ x, ENNReal.ofReal (|f x| ^ p) ∂normalizedIntervalMeasure := by
  let : IsProbabilityMeasure normalizedIntervalMeasure :=
    ⟨normalizedIntervalMeasure_univ⟩
  have hp0 : 0 < p := lt_of_lt_of_le (by norm_num) hp
  have hp_nonneg : 0 ≤ p := hp0.le
  have hpENN : (2 : ENNReal) ≤ ENNReal.ofReal p := by
    calc
      (2 : ENNReal) = ENNReal.ofReal 2 := by norm_num
      _ ≤ ENNReal.ofReal p := ENNReal.ofReal_le_ofReal hp
  have hcompare : eLpNorm f 2 normalizedIntervalMeasure ≤
      eLpNorm f (ENNReal.ofReal p) normalizedIntervalMeasure :=
    eLpNorm_le_eLpNorm_of_exponent_le hpENN hf.aestronglyMeasurable
  have hnorm : ‖hL2.toLp f‖ =
      ENNReal.toReal (eLpNorm f 2 normalizedIntervalMeasure) := by
    exact Lp.norm_toLp f hL2
  have hleft : ENNReal.ofReal (‖hL2.toLp f‖) ≤
      eLpNorm f (ENNReal.ofReal p) normalizedIntervalMeasure := by
    rw [hnorm, ENNReal.ofReal_toReal hL2.2.ne]
    exact hcompare
  have hpENN_ne_zero : ENNReal.ofReal p ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hp0)
  have hpENN_ne_top : ENNReal.ofReal p ≠ (⊤ : ENNReal) := ENNReal.ofReal_ne_top
  calc
    ENNReal.ofReal (‖hL2.toLp f‖ ^ p) =
        ENNReal.ofReal (‖hL2.toLp f‖) ^ p :=
      (ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_nonneg).symm
    _ ≤ eLpNorm f (ENNReal.ofReal p) normalizedIntervalMeasure ^ p :=
      ENNReal.rpow_le_rpow hleft hp_nonneg
    _ = ∫⁻ x, ‖f x‖ₑ ^ p ∂normalizedIntervalMeasure := by
      rw [eLpNorm_eq_eLpNorm' hpENN_ne_zero hpENN_ne_top,
        ENNReal.toReal_ofReal hp0.le]
      exact (lintegral_rpow_enorm_eq_rpow_eLpNorm' hp0).symm
    _ = ∫⁻ x, ENNReal.ofReal (|f x| ^ p) ∂normalizedIntervalMeasure := by
      apply lintegral_congr
      intro x
      rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (f x)) hp_nonneg]
      simp [Real.enorm_eq_ofReal_abs]

/-- Coordinate form for the smooth `H^10` jet: each stored derivative
coordinate's normalized `L²` norm has its `p`th power bounded by the source
`p`-moment of that derivative. -/
theorem normalizedIntervalIteratedDerivL2_rpow_le_lintegral_abs_rpow
    (f : ℝ → ℝ) (hf : ContDiff ℝ 10 f) (m : Fin 11) {p : ℝ} (hp : 2 ≤ p) :
    ENNReal.ofReal (‖normalizedIntervalIteratedDerivL2 f hf m‖ ^ p) ≤
      ∫⁻ x, ENNReal.ofReal (|iteratedDeriv m f x| ^ p) ∂normalizedIntervalMeasure := by
  have hm : m.1 ≤ 10 := Nat.le_of_lt_succ m.2
  have hcontinuous : Continuous (iteratedDeriv m.1 f) :=
    hf.continuous_iteratedDeriv m.1 (by exact_mod_cast hm)
  have hmem : MemLp (iteratedDeriv m.1 f) 2 normalizedIntervalMeasure :=
    normalizedInterval_iteratedDeriv_memLpTwo f hf m
  change ENNReal.ofReal (‖hmem.toLp (iteratedDeriv m.1 f)‖ ^ p) ≤ _
  exact normalizedIntervalL2_rpow_le_lintegral_abs_rpow
    (iteratedDeriv m.1 f) hcontinuous hmem hp

/-- The canonical representative version of
`normalizedIntervalL2_rpow_le_lintegral_abs_rpow`. -/
theorem continuousNormalizedIntervalL2_rpow_le_lintegral_abs_rpow
    (f : ℝ → ℝ) (hf : Continuous f) {p : ℝ} (hp : 2 ≤ p) :
    ENNReal.ofReal (‖continuousNormalizedIntervalL2 f hf‖ ^ p) ≤
      ∫⁻ x, ENNReal.ofReal (|f x| ^ p) ∂normalizedIntervalMeasure := by
  exact normalizedIntervalL2_rpow_le_lintegral_abs_rpow f hf
    (memLp_normalizedIntervalMeasure_of_continuous f hf 2) hp

end

end MMNNTrain
