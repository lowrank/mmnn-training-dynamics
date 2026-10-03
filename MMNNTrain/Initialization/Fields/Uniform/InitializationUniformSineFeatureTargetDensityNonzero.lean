import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureCompactMomentTransport

/-!
Nonvanishing of the radial-weighted target density.

The positive radial factor cannot erase a nonzero centered two-target
combination.  Positive centered target energy then recovers both coefficients
from the exact normalized `L²` synthesis norm.
-/

namespace MMNNTrain

open Filter MeasureTheory Set

noncomputable section

private theorem ae_mem_targetDensityTrainingInterval :
    ∀ᵐ x ∂normalizedIntervalMeasure, x ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [normalizedIntervalMeasure]
  exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) (1 / 2 : ENNReal)

private theorem uniformSineFeatureTargetDensity_coefficient_sum_eq
    (target : RealTrigPolynomial) (a : Fin 2 → ℝ) (x : ℝ) :
    (∑ i, a i * target.centeredTargetL2BasisRepresentative i x) =
      a 0 + a 1 * (target.eval x - target.cosine 0) := by
  rw [Fin.sum_univ_two]
  simp [RealTrigPolynomial.centeredTargetL2BasisRepresentative]

/-- With positive centered target energy, the compact radial target density
is nonzero for every nonzero two-target coefficient vector. -/
theorem uniformSineFeatureCompactTargetDensity_ne_zero_of_centeredTargetL2Energy_pos
    (target : RealTrigPolynomial) (a : Fin 2 → ℝ) (ha : a ≠ 0)
    (henergy : 0 < target.centeredTargetL2Energy) :
    uniformSineFeatureCompactTargetDensity target a ≠ 0 := by
  intro hdensity
  have hsum_on_interval (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
      ∑ i, a i * target.centeredTargetL2BasisRepresentative i x = 0 := by
    have hcompact : uniformSineFeatureCompactTargetDensity target a ⟨x, hx⟩ = 0 := by
      rw [hdensity]
      rfl
    rw [uniformSineFeatureCompactTargetDensity_apply] at hcompact
    exact (mul_eq_zero.mp hcompact).resolve_left
      (ne_of_gt (uniformSineFeatureGaussianWeight_pos x))
  have hsynthesis_ae :
      (target.centeredTargetL2Synthesis (a 0) (a 1) : ℝ → ℝ) =ᵐ[
        normalizedIntervalMeasure] 0 := by
    filter_upwards [target.centeredTargetL2Synthesis_coeFn_ae (a 0) (a 1),
      ae_mem_targetDensityTrainingInterval] with x hsynthesis hx
    calc
      (target.centeredTargetL2Synthesis (a 0) (a 1) : ℝ → ℝ) x =
          a 0 + a 1 * (target.eval x - target.cosine 0) := hsynthesis
      _ = ∑ i, a i * target.centeredTargetL2BasisRepresentative i x :=
        (uniformSineFeatureTargetDensity_coefficient_sum_eq target a x).symm
      _ = 0 := hsum_on_interval x hx
  have hsynthesis_zero : target.centeredTargetL2Synthesis (a 0) (a 1) = 0 := by
    apply Lp.ext
    filter_upwards [hsynthesis_ae] with x hx
    simpa using hx
  have hnorm : a 0 ^ 2 + a 1 ^ 2 * target.centeredTargetL2Energy = 0 := by
    calc
      a 0 ^ 2 + a 1 ^ 2 * target.centeredTargetL2Energy =
          ‖target.centeredTargetL2Synthesis (a 0) (a 1)‖ ^ 2 :=
        (target.norm_sq_centeredTargetL2Synthesis_eq (a 0) (a 1)).symm
      _ = 0 := by rw [hsynthesis_zero, norm_zero]; norm_num
  have hweighted_nonneg : 0 ≤ a 1 ^ 2 * target.centeredTargetL2Energy :=
    mul_nonneg (sq_nonneg _) henergy.le
  have ha0_sq : a 0 ^ 2 = 0 := by nlinarith [sq_nonneg (a 0)]
  have ha1_weighted : a 1 ^ 2 * target.centeredTargetL2Energy = 0 := by
    nlinarith [sq_nonneg (a 0)]
  have ha0 : a 0 = 0 := sq_eq_zero_iff.mp ha0_sq
  have ha1_sq : a 1 ^ 2 = 0 :=
    (mul_eq_zero.mp ha1_weighted).resolve_right (ne_of_gt henergy)
  have ha1 : a 1 = 0 := sq_eq_zero_iff.mp ha1_sq
  apply ha
  funext i
  fin_cases i <;> simp [ha0, ha1]

end

end MMNNTrain
