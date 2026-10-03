import MMNNTrain.Model.Target.TargetCenteredPointwiseEnvelope

/-!
A bounded measurable pointwise representative for the two centered target
basis directions.  This supplies one prerequisite for a generic finite-test
Gaussian-chord interface; it makes no covariance, positivity, or tail claim.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- A fixed pointwise representative of each constant/centered target basis
direction. -/
def centeredTargetL2BasisRepresentative (target : RealTrigPolynomial) :
    Fin 2 → ℝ → ℝ :=
  fun i x => if i = 0 then 1 else target.eval x - target.cosine 0

/-- The chosen representative is Borel measurable in the source variable. -/
theorem measurable_centeredTargetL2BasisRepresentative
    (target : RealTrigPolynomial) (i : Fin 2) :
    Measurable (target.centeredTargetL2BasisRepresentative i) := by
  fin_cases i
  · change Measurable (fun _ : ℝ => (1 : ℝ))
    exact measurable_const
  · change Measurable (fun x => target.eval x - target.cosine 0)
    exact (target.continuous_eval.sub continuous_const).measurable

/-- Each `Lp` target-basis coordinate agrees almost everywhere with the
chosen measurable representative. -/
theorem centeredTargetL2Basis_coeFn_ae_eq_representative
    (target : RealTrigPolynomial) (i : Fin 2) :
    (target.centeredTargetL2Basis i : ℝ → ℝ) =ᵐ[normalizedIntervalMeasure]
      target.centeredTargetL2BasisRepresentative i := by
  fin_cases i
  · change (oneL2 : ℝ → ℝ) =ᵐ[normalizedIntervalMeasure] fun _ => (1 : ℝ)
    exact one_memLpTwo.coeFn_toLp
  · change (target.centeredTargetL2 : ℝ → ℝ) =ᵐ[normalizedIntervalMeasure]
      fun x => target.eval x - target.cosine 0
    simpa [centeredTargetL2Synthesis] using target.centeredTargetL2Synthesis_coeFn_ae 0 1

/-- A common finite pointwise envelope for the two chosen representatives. -/
def centeredTargetL2BasisRepresentativeEnvelope (target : RealTrigPolynomial) : ℝ :=
  1 + target.coefficientSum + |target.cosine 0|

/-- The common representative envelope is nonnegative. -/
theorem centeredTargetL2BasisRepresentativeEnvelope_nonneg (target : RealTrigPolynomial) :
    0 ≤ target.centeredTargetL2BasisRepresentativeEnvelope := by
  unfold centeredTargetL2BasisRepresentativeEnvelope
  linarith [target.coefficientSum_nonneg, abs_nonneg (target.cosine 0)]

/-- The common representative envelope is at least one. -/
theorem one_le_centeredTargetL2BasisRepresentativeEnvelope (target : RealTrigPolynomial) :
    1 ≤ target.centeredTargetL2BasisRepresentativeEnvelope := by
  unfold centeredTargetL2BasisRepresentativeEnvelope
  linarith [target.coefficientSum_nonneg, abs_nonneg (target.cosine 0)]

/-- The common representative envelope is strictly positive. -/
theorem centeredTargetL2BasisRepresentativeEnvelope_pos (target : RealTrigPolynomial) :
    0 < target.centeredTargetL2BasisRepresentativeEnvelope := by
  exact lt_of_lt_of_le zero_lt_one target.one_le_centeredTargetL2BasisRepresentativeEnvelope

/-- Both chosen target-basis representatives satisfy the common envelope
pointwise, not merely almost everywhere. -/
theorem abs_centeredTargetL2BasisRepresentative_le_envelope
    (target : RealTrigPolynomial) (i : Fin 2) (x : ℝ) :
    |target.centeredTargetL2BasisRepresentative i x| ≤
      target.centeredTargetL2BasisRepresentativeEnvelope := by
  fin_cases i
  · change |(1 : ℝ)| ≤ target.centeredTargetL2BasisRepresentativeEnvelope
    unfold centeredTargetL2BasisRepresentativeEnvelope
    norm_num
    linarith [target.coefficientSum_nonneg, abs_nonneg (target.cosine 0)]
  · change |target.eval x - target.cosine 0| ≤
      target.centeredTargetL2BasisRepresentativeEnvelope
    have htarget : |target.eval x| ≤ target.coefficientSum := by
      simpa only [Real.norm_eq_abs, coefficientSum] using
        target.norm_eval_le_coefficient_sum x
    have hcentered : |target.eval x - target.cosine 0| ≤
        target.coefficientSum + |target.cosine 0| := by
      calc
        |target.eval x - target.cosine 0| ≤ |target.eval x| + |target.cosine 0| :=
          by simpa using (abs_sub_le (target.eval x) 0 (target.cosine 0))
        _ ≤ target.coefficientSum + |target.cosine 0| := by
          simpa [add_comm] using add_le_add_left htarget |target.cosine 0|
    unfold centeredTargetL2BasisRepresentativeEnvelope
    exact hcentered.trans (by linarith)

end RealTrigPolynomial

end

end MMNNTrain
