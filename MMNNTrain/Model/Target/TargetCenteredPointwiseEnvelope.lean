import MMNNTrain.Model.Target.TargetCenteredCoordinateCoercivity
import MMNNTrain.Initialization.ProbabilityBounds.InitializationLossBounds

/-!
An explicit pointwise representative and envelope for the centered target
coordinates.  This is the deterministic finite-dimensional input used in the
target-parametrix construction; it does not assert a covariance, shell, or
ridge estimate.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- The centered coordinate synthesis has the advertised pointwise
representative almost everywhere. -/
theorem centeredTargetL2Synthesis_coeFn_ae
    (target : RealTrigPolynomial) (a b : ℝ) :
    (target.centeredTargetL2Synthesis a b : ℝ → ℝ) =ᵐ[normalizedIntervalMeasure]
      fun x => a + b * (target.eval x - target.cosine 0) := by
  have hone : (oneL2 : ℝ → ℝ) =ᵐ[normalizedIntervalMeasure] fun _ => (1 : ℝ) := by
    exact one_memLpTwo.coeFn_toLp
  filter_upwards [Lp.coeFn_add (a • oneL2) (b • target.centeredTargetL2),
    Lp.coeFn_smul a oneL2, Lp.coeFn_smul b target.centeredTargetL2,
    Lp.coeFn_sub target.evalL2 (target.cosine 0 • oneL2),
    Lp.coeFn_smul (target.cosine 0) oneL2, hone, target.evalL2_coeFn_ae]
      with x hadd ha hb hsub hc honeval heval
  have hadd' :
      (a • oneL2 + b • (target.evalL2 - target.cosine 0 • oneL2) :
        Lp ℝ 2 normalizedIntervalMeasure) x =
        (a • oneL2 : Lp ℝ 2 normalizedIntervalMeasure) x +
          (b • (target.evalL2 - target.cosine 0 • oneL2) :
            Lp ℝ 2 normalizedIntervalMeasure) x := by
    simpa only [centeredTargetL2, Pi.add_apply] using hadd
  have hb' :
      (b • (target.evalL2 - target.cosine 0 • oneL2) :
        Lp ℝ 2 normalizedIntervalMeasure) x =
        b * (target.evalL2 - target.cosine 0 • oneL2 :
          Lp ℝ 2 normalizedIntervalMeasure) x := by
    simpa only [centeredTargetL2, Pi.smul_apply, smul_eq_mul] using hb
  change (a • oneL2 + b • (target.evalL2 - target.cosine 0 • oneL2) :
    Lp ℝ 2 normalizedIntervalMeasure) x = _
  rw [hadd']
  rw [ha, hb']
  change a * (oneL2 : ℝ → ℝ) x + b *
      (target.evalL2 - target.cosine 0 • oneL2 :
        Lp ℝ 2 normalizedIntervalMeasure) x = _
  rw [hsub]
  change a * (oneL2 : ℝ → ℝ) x + b *
      ((target.evalL2 : ℝ → ℝ) x -
        (target.cosine 0 • oneL2 : Lp ℝ 2 normalizedIntervalMeasure) x) = _
  have hcone : (target.cosine 0 • (oneL2 : ℝ → ℝ)) x = target.cosine 0 := by
    change target.cosine 0 * (oneL2 : ℝ → ℝ) x = target.cosine 0
    rw [honeval]
    ring
  rw [hc, heval, hcone, honeval]
  ring

/-- A coefficient envelope for the actual pointwise representative of a
centered target synthesis.  It is deliberately stated almost everywhere,
because an `Lp` element has only an a.e.-defined representative. -/
theorem ae_abs_centeredTargetL2Synthesis_le_coefficientEnvelope
    (target : RealTrigPolynomial) (a b : ℝ) :
    ∀ᵐ x ∂normalizedIntervalMeasure,
      |(target.centeredTargetL2Synthesis a b : ℝ → ℝ) x| ≤
        |a| + |b| * (target.coefficientSum + |target.cosine 0|) := by
  filter_upwards [target.centeredTargetL2Synthesis_coeFn_ae a b] with x hx
  rw [hx]
  have htarget : |target.eval x| ≤ target.coefficientSum := by
    simpa only [Real.norm_eq_abs, coefficientSum] using
      target.norm_eval_le_coefficient_sum x
  have hcentered : |target.eval x - target.cosine 0| ≤
      target.coefficientSum + |target.cosine 0| := by
    calc
      |target.eval x - target.cosine 0| ≤ |target.eval x| + |target.cosine 0| :=
        by simpa using (abs_sub_le (target.eval x) 0 (target.cosine 0))
      _ ≤ target.coefficientSum + |target.cosine 0| :=
        by simpa [add_comm] using add_le_add_left htarget |target.cosine 0|
  calc
    |a + b * (target.eval x - target.cosine 0)| ≤
        |a| + |b * (target.eval x - target.cosine 0)| := abs_add_le _ _
    _ = |a| + |b| * |target.eval x - target.cosine 0| := by rw [abs_mul]
    _ ≤ |a| + |b| * (target.coefficientSum + |target.cosine 0|) := by
      simpa [add_comm] using
        add_le_add_left (mul_le_mul_of_nonneg_left hcentered (abs_nonneg b)) |a|

/-- When the centered target coordinate has positive energy, its fixed
coefficient envelope is controlled explicitly by the `L²` norm of the
synthesis.  This is the `C⁰` half of the manuscript's finite-dimensional
norm-equivalence remark; no derivative, covariance, or parametrix estimate
is included. -/
theorem ae_sq_abs_centeredTargetL2Synthesis_le_l2NormSq
    (target : RealTrigPolynomial) (a b : ℝ)
    (henergy : 0 < target.centeredTargetL2Energy) :
    ∀ᵐ x ∂normalizedIntervalMeasure,
      |(target.centeredTargetL2Synthesis a b : ℝ → ℝ) x| ^ 2 ≤
        (2 + 2 * (target.coefficientSum + |target.cosine 0|) ^ 2 *
          target.centeredTargetL2Energy⁻¹) *
          ‖target.centeredTargetL2Synthesis a b‖ ^ 2 := by
  let C : ℝ := target.coefficientSum + |target.cosine 0|
  let E : ℝ := target.centeredTargetL2Energy
  let N : ℝ := ‖target.centeredTargetL2Synthesis a b‖
  have hC : 0 ≤ C := by
    dsimp [C]
    exact add_nonneg target.coefficientSum_nonneg (abs_nonneg _)
  have ha : a ^ 2 ≤ N ^ 2 := by
    simpa only [N] using target.centeredTargetL2_constantCoordinate_le_norm_sq a b
  have hb : b ^ 2 ≤ E⁻¹ * N ^ 2 := by
    simpa only [E, N] using
      target.centeredTargetL2_coordinate_sq_le_energy_inv_mul_norm_sq a b henergy
  have hbc : 2 * C ^ 2 * b ^ 2 ≤ 2 * C ^ 2 * (E⁻¹ * N ^ 2) := by
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  filter_upwards [target.centeredTargetL2Synthesis_coeFn_ae a b] with x hx
  rw [hx]
  have htarget : |target.eval x| ≤ target.coefficientSum := by
    simpa only [Real.norm_eq_abs, coefficientSum] using
      target.norm_eval_le_coefficient_sum x
  have hcentered : |target.eval x - target.cosine 0| ≤ C := by
    calc
      |target.eval x - target.cosine 0| ≤ |target.eval x| + |target.cosine 0| :=
        by simpa using (abs_sub_le (target.eval x) 0 (target.cosine 0))
      _ ≤ C := by
        dsimp [C]
        simpa [add_comm] using add_le_add_left htarget |target.cosine 0|
  have hsum :
      |a + b * (target.eval x - target.cosine 0)| ≤ |a| + |b| * C := by
    calc
      |a + b * (target.eval x - target.cosine 0)| ≤
          |a| + |b * (target.eval x - target.cosine 0)| := abs_add_le _ _
      _ = |a| + |b| * |target.eval x - target.cosine 0| := by rw [abs_mul]
      _ ≤ |a| + |b| * C := by
        simpa [add_comm] using
          add_le_add_left (mul_le_mul_of_nonneg_left hcentered (abs_nonneg b)) |a|
  have hsquare :
      |a + b * (target.eval x - target.cosine 0)| ^ 2 ≤ (|a| + |b| * C) ^ 2 :=
    (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hsum
  have htwosq : (|a| + |b| * C) ^ 2 ≤ 2 * a ^ 2 + 2 * C ^ 2 * b ^ 2 := by
    have htwo := two_mul_le_add_sq |a| (|b| * C)
    rw [sq_abs] at htwo
    have hbabs : (|b| * C) ^ 2 = C ^ 2 * b ^ 2 := by
      calc
        (|b| * C) ^ 2 = |b| ^ 2 * C ^ 2 := by ring
        _ = b ^ 2 * C ^ 2 := by rw [sq_abs]
        _ = C ^ 2 * b ^ 2 := by ring
    calc
      (|a| + |b| * C) ^ 2 = |a| ^ 2 + 2 * |a| * (|b| * C) +
          (|b| * C) ^ 2 := by ring
      _ = a ^ 2 + 2 * |a| * (|b| * C) + (|b| * C) ^ 2 := by rw [sq_abs]
      _ ≤ a ^ 2 + (a ^ 2 + (|b| * C) ^ 2) + (|b| * C) ^ 2 := by
        linarith
      _ = 2 * a ^ 2 + 2 * C ^ 2 * b ^ 2 := by
        rw [hbabs]
        ring
  have ha2 : 2 * a ^ 2 ≤ 2 * N ^ 2 :=
    mul_le_mul_of_nonneg_left ha (by norm_num)
  calc
    |a + b * (target.eval x - target.cosine 0)| ^ 2 ≤
        (|a| + |b| * C) ^ 2 := hsquare
    _ ≤ 2 * a ^ 2 + 2 * C ^ 2 * b ^ 2 := htwosq
    _ ≤ 2 * N ^ 2 + 2 * C ^ 2 * (E⁻¹ * N ^ 2) :=
      add_le_add ha2 (by simpa only [mul_assoc] using hbc)
    _ = (2 + 2 * C ^ 2 * E⁻¹) * N ^ 2 := by ring

end RealTrigPolynomial

end

end MMNNTrain
