import MMNNTrain.Initialization.Compression.Spectral.InitializationReadableEffectiveDimensionDerivativeEnergy
import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedExactScoreUniformPostKickUpper

/-!
# Hidden derivative-energy input from the post-kick compactified chord bound

The diagonal branch of the uniform compactified chord event is the literal
derivative of each hidden coordinate.  Integrating that diagonal norm bound
over the normalized source interval gives the shell derivative-energy input.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped BigOperators

noncomputable section

/-- The uniform post-kick compactified chord bound controls the normalized
L² energy of the literal hidden-coordinate derivatives. -/
theorem initializationPostFirstKick_hiddenDerivativeEnergy_le_of_compactifiedChordUpper
    {n r : ℕ} (hr : r ≠ 0) (target : RealTrigPolynomial) (expansion upper : ℝ)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper) :
    (r : ℝ)⁻¹ * ∑ i : Fin r,
      ∫ x, readableEffectiveDimensionHiddenDerivative (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2
            target.eval)
          (etaKick n r expansion)) i x ^ 2 ∂normalizedIntervalMeasure ≤
      upper ^ 2 / (r : ℝ) := by
  let fixed : FixedParameters n r := (decodeInitialization z).1
  let post : TrainableParameters n r :=
    simultaneousStep (decodeInitialization z).2
      (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
      (etaKick n r expansion)
  letI : IsFiniteMeasure normalizedIntervalMeasure :=
    ⟨by rw [normalizedIntervalMeasure_univ]; norm_num⟩
  have hupper : 0 ≤ upper := by
    have hk := hz ⟨(0, 0), by norm_num, by norm_num⟩
    exact (norm_nonneg _).trans hk
  have hdiagonal (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) :
      ∑ i : Fin r,
        (readableEffectiveDimensionHiddenDerivative fixed post i x) ^ 2 ≤ upper ^ 2 := by
    let k : CompactifiedChordEndpoint := ⟨(x, x), hx, hx⟩
    have hk : ‖hiddenCurveCompactifiedDividedDifferenceEuclideanVector fixed post x x‖ ≤
        upper := by
      simpa only [fixed, post] using hz k
    have hnorm := hk
    rw [norm_hiddenCurveCompactifiedDividedDifferenceEuclideanVector] at hnorm
    have hsumNonneg : 0 ≤ ∑ i : Fin r,
        (hiddenCoordinateCompactifiedDividedDifference fixed post i x x) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsqrtNonneg : 0 ≤ Real.sqrt
        (∑ i : Fin r,
          (hiddenCoordinateCompactifiedDividedDifference fixed post i x x) ^ 2) :=
      Real.sqrt_nonneg _
    have hsumBound :
        ∑ i : Fin r,
          (hiddenCoordinateCompactifiedDividedDifference fixed post i x x) ^ 2 ≤ upper ^ 2 := by
      have hsq : (Real.sqrt
          (∑ i : Fin r,
            (hiddenCoordinateCompactifiedDividedDifference fixed post i x x) ^ 2)) ^ 2 ≤
          upper ^ 2 := (sq_le_sq₀ hsqrtNonneg hupper).mpr hnorm
      simpa only [Real.sq_sqrt hsumNonneg] using hsq
    have hdiag (i : Fin r) :
        hiddenCoordinateCompactifiedDividedDifference fixed post i x x =
          readableEffectiveDimensionHiddenDerivative fixed post i x := by
      simp [hiddenCoordinateCompactifiedDividedDifference,
        deriv_hiddenCoordinate_readableEffectiveDimensionHiddenDerivative]
    calc
      ∑ i : Fin r, (readableEffectiveDimensionHiddenDerivative fixed post i x) ^ 2 =
          ∑ i : Fin r,
            (hiddenCoordinateCompactifiedDividedDifference fixed post i x x) ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← hdiag i]
      _ ≤ upper ^ 2 := hsumBound
  have hsource : ∀ᵐ x ∂normalizedIntervalMeasure, x ∈ Icc (-1 : ℝ) 1 := by
    rw [normalizedIntervalMeasure]
    exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) (1 / 2 : ENNReal)
  have hpointwise : ∀ᵐ x ∂normalizedIntervalMeasure,
      (∑ i : Fin r,
        (readableEffectiveDimensionHiddenDerivative fixed post i x) ^ 2) ≤ upper ^ 2 := by
    filter_upwards [hsource] with x hx
    exact hdiagonal x hx
  have hcoordinateInt (i : Fin r) :
      Integrable (fun x ↦ readableEffectiveDimensionHiddenDerivative fixed post i x ^ 2)
        normalizedIntervalMeasure := by
    rw [normalizedIntervalMeasure]
    have hcontinuous :
        Continuous (fun x ↦ readableEffectiveDimensionHiddenDerivative fixed post i x ^ 2) :=
      (continuous_readableEffectiveDimensionHiddenDerivative fixed post i).pow 2
    exact hcontinuous.integrableOn_Icc.smul_measure (by norm_num)
  have hsumInt : Integrable
      (fun x ↦ ∑ i : Fin r,
        readableEffectiveDimensionHiddenDerivative fixed post i x ^ 2)
      normalizedIntervalMeasure :=
    integrable_finsetSum Finset.univ (fun i _ ↦ hcoordinateInt i)
  have hint := integral_mono_ae hsumInt (integrable_const _) hpointwise
  rw [integral_finsetSum Finset.univ (fun i _ ↦ hcoordinateInt i)] at hint
  have hmass : normalizedIntervalMeasure.real Set.univ = 1 := by
    rw [Measure.real, normalizedIntervalMeasure_univ]
    norm_num
  rw [integral_const, hmass, one_smul] at hint
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
  calc
    (r : ℝ)⁻¹ * ∑ i : Fin r,
        ∫ x, readableEffectiveDimensionHiddenDerivative fixed post i x ^ 2
          ∂normalizedIntervalMeasure ≤ (r : ℝ)⁻¹ * upper ^ 2 :=
      mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hrpos.le)
    _ = upper ^ 2 / (r : ℝ) := by rw [div_eq_mul_inv]; ring

end

end MMNNTrain
