import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedPostKickHiddenCurve
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSynthesisBounds
import MMNNTrain.Model.Calculus.ResidualRegularity

/-!
# Row-covariance contraction for the shell derivative energy

This is the differential input to the readable-effective-dimension lemma.
The outer-row covariance controls the averaged derivative energy of the actual
outer sine features by the normalized derivative energy of the hidden curve.
The remaining shell-specific premise is isolated as an explicit bound on that
hidden-curve energy.
-/

namespace MMNNTrain

open MeasureTheory
open scoped BigOperators

noncomputable section

/-- The physical-source derivative of one actual hidden coordinate. -/
def readableEffectiveDimensionHiddenDerivative {n r : ℕ}
    (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    (i : Fin r) (x : ℝ) : ℝ :=
  ∑ j, parameters.hiddenWeight i j *
    (fixed.innerFrequency j *
      Real.cos (fixed.innerFrequency j * x + fixed.innerPhase j))

/-- The physical-source derivative of one actual outer sine feature. -/
def readableEffectiveDimensionOuterFeatureDerivative {n r : ℕ}
    (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    (k : Fin n) (x : ℝ) : ℝ :=
  Real.cos (outerPhase fixed parameters k x) *
    ∑ i, fixed.outerWeight k i *
      readableEffectiveDimensionHiddenDerivative fixed parameters i x

/-- The hidden-coordinate derivative in `deriv` form. -/
theorem deriv_hiddenCoordinate_readableEffectiveDimensionHiddenDerivative
    {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) (i : Fin r) (x : ℝ) :
    deriv (hiddenCoordinate fixed parameters i) x =
      readableEffectiveDimensionHiddenDerivative fixed parameters i x := by
  exact (hasDerivAt_hiddenCoordinate fixed parameters i x).deriv

/-- The actual outer feature has the displayed physical-source derivative. -/
theorem hasDerivAt_outerFeature_readableEffectiveDimensionDerivative
    {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) (k : Fin n) (x : ℝ) :
    HasDerivAt (outerFeature fixed parameters k)
      (readableEffectiveDimensionOuterFeatureDerivative fixed parameters k x) x := by
  have hphase : HasDerivAt (outerPhase fixed parameters k)
      (∑ i, fixed.outerWeight k i *
        readableEffectiveDimensionHiddenDerivative fixed parameters i x) x := by
    have hsum : HasDerivAt
        (fun t ↦ ∑ i, fixed.outerWeight k i * hiddenCoordinate fixed parameters i t)
        (∑ i, fixed.outerWeight k i *
          readableEffectiveDimensionHiddenDerivative fixed parameters i x) x := by
      apply HasDerivAt.fun_sum
      intro i hi
      simpa only [readableEffectiveDimensionHiddenDerivative,
        hiddenCurve, hiddenCoordinate] using
        (hasDerivAt_hiddenCoordinate fixed parameters i x).const_mul
          (fixed.outerWeight k i)
    change HasDerivAt
      (fun t ↦ fixed.outerBias k +
        ∑ i, fixed.outerWeight k i * hiddenCoordinate fixed parameters i t) _ x
    exact hsum.const_add (fixed.outerBias k)
  change HasDerivAt (fun t ↦ Real.sin (outerPhase fixed parameters k t)) _ x
  have hsin :=
    (Real.hasDerivAt_sin (outerPhase fixed parameters k x)).comp x hphase
  simpa only [Function.comp_def,
    readableEffectiveDimensionOuterFeatureDerivative, outerFeature, mul_comm] using hsin

theorem continuous_readableEffectiveDimensionHiddenDerivative
    {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) (i : Fin r) :
    Continuous (readableEffectiveDimensionHiddenDerivative fixed parameters i) := by
  unfold readableEffectiveDimensionHiddenDerivative
  fun_prop

/-- The displayed derivative is continuous, hence its square is integrable on
the normalized compact source interval. -/
theorem continuous_readableEffectiveDimensionOuterFeatureDerivative
    {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) (k : Fin n) :
    Continuous (readableEffectiveDimensionOuterFeatureDerivative fixed parameters k) := by
  unfold readableEffectiveDimensionOuterFeatureDerivative
  exact (Real.continuous_cos.comp (continuous_outerPhase fixed parameters k)).mul
    (continuous_finsetSum Finset.univ fun i _ ↦
      continuous_const.mul
        (continuous_readableEffectiveDimensionHiddenDerivative fixed parameters i))

/-- Pointwise, the outer-row covariance contracts the aggregate derivative
energy of the actual sine features. -/
theorem sum_readableEffectiveDimensionOuterFeatureDerivative_sq_le
    {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r)
    (hcov : paperOuterRowCovarianceBound fixed.outerWeight) (x : ℝ) :
    (∑ k, readableEffectiveDimensionOuterFeatureDerivative fixed parameters k x ^ 2) ≤
      (2 * (n : ℝ) / (3 * (r : ℝ))) *
        ∑ i, readableEffectiveDimensionHiddenDerivative fixed parameters i x ^ 2 := by
  have hrow := hcov (fun i ↦ readableEffectiveDimensionHiddenDerivative fixed parameters i x)
  calc
    (∑ k, readableEffectiveDimensionOuterFeatureDerivative fixed parameters k x ^ 2) ≤
        ∑ k, (∑ i, fixed.outerWeight k i *
          readableEffectiveDimensionHiddenDerivative fixed parameters i x) ^ 2 := by
      apply Finset.sum_le_sum
      intro k hk
      rw [readableEffectiveDimensionOuterFeatureDerivative]
      have hcos := Real.cos_sq_le_one (outerPhase fixed parameters k x)
      calc
        (Real.cos (outerPhase fixed parameters k x) *
          ∑ i, fixed.outerWeight k i *
            readableEffectiveDimensionHiddenDerivative fixed parameters i x) ^ 2 =
            (∑ i, fixed.outerWeight k i *
              readableEffectiveDimensionHiddenDerivative fixed parameters i x) ^ 2 *
                Real.cos (outerPhase fixed parameters k x) ^ 2 := by ring
        _ ≤ (∑ i, fixed.outerWeight k i *
            readableEffectiveDimensionHiddenDerivative fixed parameters i x) ^ 2 :=
          mul_le_of_le_one_right (sq_nonneg _) hcos
    _ ≤ (2 * (n : ℝ) / (3 * (r : ℝ))) *
        ∑ i, readableEffectiveDimensionHiddenDerivative fixed parameters i x ^ 2 := by
      simpa only [mul_comm] using hrow

/-- Integrated form of the row-covariance derivative contraction.  Thus a
normalized hidden-curve derivative-energy bound immediately supplies the
`energy` hypothesis of the paper-facing effective-dimension theorem. -/
theorem readableEffectiveDimension_outerDerivativeEnergy_le_of_hiddenEnergy
    {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0)
    (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    (hcov : paperOuterRowCovarianceBound fixed.outerWeight)
    {hiddenEnergy energy : ℝ}
    (hhiddenEnergy : (r : ℝ)⁻¹ *
      ∑ i : Fin r,
        ∫ x, readableEffectiveDimensionHiddenDerivative fixed parameters i x ^ 2
          ∂normalizedIntervalMeasure ≤ hiddenEnergy)
    (henergy : (2 / 3 : ℝ) * hiddenEnergy ≤ energy) :
    (n : ℝ)⁻¹ *
      ∑ k : Fin n,
        ∫ x, readableEffectiveDimensionOuterFeatureDerivative fixed parameters k x ^ 2
          ∂normalizedIntervalMeasure ≤ energy := by
  let D : Fin n → ℝ → ℝ :=
    fun k x ↦ readableEffectiveDimensionOuterFeatureDerivative fixed parameters k x
  let H : Fin r → ℝ → ℝ :=
    fun i x ↦ readableEffectiveDimensionHiddenDerivative fixed parameters i x
  have hDint (k : Fin n) :
      Integrable (fun x ↦ D k x ^ 2) normalizedIntervalMeasure := by
    rw [normalizedIntervalMeasure]
    exact ((continuous_readableEffectiveDimensionOuterFeatureDerivative
      fixed parameters k).pow 2).integrableOn_Icc.smul_measure (by norm_num)
  have hHint (i : Fin r) :
      Integrable (fun x ↦ H i x ^ 2) normalizedIntervalMeasure := by
    rw [normalizedIntervalMeasure]
    exact ((continuous_readableEffectiveDimensionHiddenDerivative
      fixed parameters i).pow 2).integrableOn_Icc.smul_measure (by norm_num)
  have hsumDint : Integrable (fun x ↦ ∑ k : Fin n, D k x ^ 2)
      normalizedIntervalMeasure :=
    integrable_finsetSum Finset.univ (fun k _ ↦ hDint k)
  have hsumHint : Integrable (fun x ↦ ∑ i : Fin r, H i x ^ 2)
      normalizedIntervalMeasure :=
    integrable_finsetSum Finset.univ (fun i _ ↦ hHint i)
  have hpointwise (x : ℝ) :
      (∑ k : Fin n, D k x ^ 2) ≤
        (2 * (n : ℝ) / (3 * (r : ℝ))) * ∑ i : Fin r, H i x ^ 2 := by
    simpa only [D, H] using
      sum_readableEffectiveDimensionOuterFeatureDerivative_sq_le
        fixed parameters hcov x
  have hrightInt : Integrable
      (fun x ↦ (2 * (n : ℝ) / (3 * (r : ℝ))) * ∑ i : Fin r, H i x ^ 2)
      normalizedIntervalMeasure := hsumHint.const_mul _
  have hint := integral_mono hsumDint hrightInt hpointwise
  rw [integral_finsetSum Finset.univ (fun k _ ↦ hDint k)] at hint
  rw [integral_const_mul, integral_finsetSum Finset.univ (fun i _ ↦ hHint i)] at hint
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hrreal : 0 < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
  calc
    (n : ℝ)⁻¹ *
        ∑ k : Fin n,
          ∫ x, readableEffectiveDimensionOuterFeatureDerivative fixed parameters k x ^ 2
            ∂normalizedIntervalMeasure ≤
        (n : ℝ)⁻¹ *
          ((2 * (n : ℝ) / (3 * (r : ℝ))) *
            ∑ i : Fin r,
              ∫ x, readableEffectiveDimensionHiddenDerivative fixed parameters i x ^ 2
                ∂normalizedIntervalMeasure) := by
      apply mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hnreal.le)
      simpa only [D, H] using hint
    _ = (2 / 3 : ℝ) *
        ((r : ℝ)⁻¹ *
          ∑ i : Fin r,
            ∫ x, readableEffectiveDimensionHiddenDerivative fixed parameters i x ^ 2
              ∂normalizedIntervalMeasure) := by
      field_simp [ne_of_gt hnreal, ne_of_gt hrreal]
    _ ≤ (2 / 3 : ℝ) * hiddenEnergy :=
      mul_le_mul_of_nonneg_left hhiddenEnergy (by norm_num)
    _ ≤ energy := henergy

end

end MMNNTrain
