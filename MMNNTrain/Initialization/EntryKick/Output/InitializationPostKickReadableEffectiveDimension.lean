import MMNNTrain.Initialization.Compression.Spectral.InitializationReadableEffectiveDimension
import MMNNTrain.Initialization.EntryKick.Fields.InitializationPostKickHiddenDerivativeEnergyBridge

/-!
## Mathematical correspondence

Role: Shell effective-dimension estimates.
Mathematical content: Derivative-energy and covariance-shell bounds imply an equal-cell
approximation bound and a ridge effective-dimension estimate.
Lean entry: `initializationPostFirstKick_readableEffectiveDimension_half_le_five_scale`.
Manuscript references (secondary): `lem: readable effective dimension`.
A supporting module is not by itself a proof of the full referenced paper statement.
-/

/-!
# Post-kick readable effective dimension

This is the paper-facing composition of the equal-cell projection argument
with the actual post-first-kick hidden curve.  The final theorem isolates the
sharp uniform compactified-chord upper event as its shell input and records
the manuscript's rank-plus-residual constant `5` directly.
-/

namespace MMNNTrain

open MeasureTheory
open scoped BigOperators

noncomputable section

/-- Rounding the balanced equal-cell count supplies both mesh inequalities
in the readable effective-dimension estimate. -/
theorem exists_readableEffectiveDimensionEqualCellMesh
    {Lambda ell qThird : ℝ} (hLambda : 0 < Lambda) (hell : 1 ≤ ell)
    (hqThird : 0 < qThird) (hbalance : qThird ≤ Lambda * ell) :
    ∃ J : ℕ, 0 < J ∧
      (2 : ℝ) / J ≤ qThird / (Lambda * ell) ∧
      (J : ℝ) ≤ 3 * Lambda * ell / qThird := by
  let a := Lambda * ell / qThird
  have hLe : 0 < Lambda * ell := mul_pos hLambda (by linarith)
  have ha : 1 ≤ a := (le_div_iff₀ hqThird).mpr (by simpa using hbalance)
  let J := Nat.ceil (2 * a)
  have hJ : 0 < J := Nat.ceil_pos.mpr (by dsimp [a]; positivity)
  have hJreal : 0 < (J : ℝ) := by exact_mod_cast hJ
  have hlower : 2 * a ≤ (J : ℝ) := Nat.le_ceil _
  have hupper : (J : ℝ) < 2 * a + 1 :=
    Nat.ceil_lt_add_one (by linarith)
  refine ⟨J, hJ, ?_, ?_⟩
  · apply (div_le_div_iff₀ hJreal hLe).mpr
    have h := mul_le_mul_of_nonneg_right hlower hqThird.le
    dsimp [a] at h
    rw [mul_assoc, div_mul_cancel₀ _ hqThird.ne'] at h
    nlinarith
  · have h : (J : ℝ) ≤ 3 * a := by linarith
    simpa only [a, mul_div_assoc, mul_assoc] using h

/-- The literal trainable parameters after the first simultaneous population
gradient kick from initialization sample `z`. -/
def initializationPostFirstKickReadableEffectiveDimensionParameters
    {n r : ℕ} (target : RealTrigPolynomial) (expansion : ℝ)
    (z : InitializationCoordinate n r → ℝ) : TrainableParameters n r :=
  simultaneousStep (decodeInitialization z).2
    (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
    (etaKick n r expansion)

/-- The normalized output-feature synthesis of the literal post-first-kick
network has the cell-projection effective-dimension estimate, conditional
only on the row-covariance event and a uniform compactified-chord upper cap. -/
theorem initializationPostFirstKick_readableEffectiveDimension_half_le_of_compactifiedChordUpper
    {n r J : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (hJ : 0 < J)
    (target : RealTrigPolynomial) (expansion mu upper : ℝ)
    (z : InitializationCoordinate n r → ℝ)
    (hcov : paperOuterRowCovarianceBound (decodeInitialization z).1.outerWeight)
    (hz : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper)
    (hmu : 0 < mu) :
    finiteSourceRidgeEffectiveDimension
        (normalizedOutputFeatureEuclideanSynthesis (decodeInitialization z).1
          (initializationPostFirstKickReadableEffectiveDimensionParameters
            target expansion z))
        (mu / 2) (by positivity) ≤
      (J : ℝ) +
        2 * (((2 : ℝ) / J) ^ 2 / 6 *
          ((2 / 3 : ℝ) * (upper ^ 2 / (r : ℝ)))) / mu := by
  let fixed : FixedParameters n r := (decodeInitialization z).1
  let post : TrainableParameters n r :=
    initializationPostFirstKickReadableEffectiveDimensionParameters target expansion z
  let derivative : Fin n → ℝ → ℝ := fun k x ↦
    readableEffectiveDimensionOuterFeatureDerivative fixed post k x
  have hhiddenEnergy :=
    initializationPostFirstKick_hiddenDerivativeEnergy_le_of_compactifiedChordUpper
      hr target expansion upper z hz
  have henergy :
      (n : ℝ)⁻¹ * ∑ k : Fin n,
        ∫ x, derivative k x ^ 2 ∂normalizedIntervalMeasure ≤
        (2 / 3 : ℝ) * (upper ^ 2 / (r : ℝ)) := by
    simpa only [fixed, post, derivative] using
      readableEffectiveDimension_outerDerivativeEnergy_le_of_hiddenEnergy
        hn hr fixed post hcov hhiddenEnergy le_rfl
  have hderiv (k : Fin n) (x : ℝ) :
      HasDerivAt (outerFeature fixed post k) (derivative k x) x := by
    exact hasDerivAt_outerFeature_readableEffectiveDimensionDerivative fixed post k x
  have hcontinuous (k : Fin n) : Continuous (derivative k) := by
    exact continuous_readableEffectiveDimensionOuterFeatureDerivative fixed post k
  have hdimension :=
    normalizedOutputFeatureEuclideanSynthesis_effectiveDimension_half_le
      (mu := mu) (energy := (2 / 3 : ℝ) * (upper ^ 2 / (r : ℝ)))
      hn hJ fixed post derivative hderiv hcontinuous hmu henergy
  simpa only [fixed, post] using hdimension

/-- The hidden derivative-energy level in the readable shell, `9 Λ² ℓ²`,
gives the feature derivative-energy constant `6 Λ² ℓ²` through the row
covariance factor `2/(3r)`. -/
theorem initializationPostFirstKick_readableEffectiveDimension_half_le_of_threeSqrtChordUpper
    {n r J : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (hJ : 0 < J)
    (target : RealTrigPolynomial) (expansion mu Lambda ell : ℝ)
    (z : InitializationCoordinate n r → ℝ)
    (hcov : paperOuterRowCovarianceBound (decodeInitialization z).1.outerWeight)
    (hz : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion (3 * Real.sqrt (r : ℝ) * Lambda * ell))
    (hmu : 0 < mu) :
    finiteSourceRidgeEffectiveDimension
        (normalizedOutputFeatureEuclideanSynthesis (decodeInitialization z).1
          (initializationPostFirstKickReadableEffectiveDimensionParameters
            target expansion z))
        (mu / 2) (by positivity) ≤
      (J : ℝ) +
        2 * (((2 : ℝ) / J) ^ 2 / 6 * (6 * Lambda ^ 2 * ell ^ 2)) / mu := by
  have hrreal : 0 < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
  have hupperEnergy :
      (2 / 3 : ℝ) * ((3 * Real.sqrt (r : ℝ) * Lambda * ell) ^ 2 / (r : ℝ)) =
        6 * Lambda ^ 2 * ell ^ 2 := by
    have hsquare :
        (3 * Real.sqrt (r : ℝ) * Lambda * ell) ^ 2 =
          9 * (r : ℝ) * Lambda ^ 2 * ell ^ 2 := by
      calc
        (3 * Real.sqrt (r : ℝ) * Lambda * ell) ^ 2 =
            3 ^ 2 * (Real.sqrt (r : ℝ)) ^ 2 * Lambda ^ 2 * ell ^ 2 := by ring
        _ = 9 * (r : ℝ) * Lambda ^ 2 * ell ^ 2 := by
          rw [Real.sq_sqrt hrreal.le]
          norm_num
    rw [hsquare]
    field_simp [ne_of_gt hrreal]
    ring
  have hbase :=
    initializationPostFirstKick_readableEffectiveDimension_half_le_of_compactifiedChordUpper
      hn hr hJ target expansion mu
      (3 * Real.sqrt (r : ℝ) * Lambda * ell) z hcov hz hmu
  simpa only [hupperEnergy] using hbase

/-- The readable effective-dimension lemma with the manuscript's constant
`5`, conditional on the sharp compactified-chord shell cap and the two direct
mesh estimates.  `qThird` is the positive cube root scale (`qThird^3 = q`),
so the right-hand side is exactly `5 Λ q^(-1/3) ell`. -/
theorem initializationPostFirstKick_readableEffectiveDimension_half_le_five_scale
    {n r J : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (hJ : 0 < J)
    (target : RealTrigPolynomial) (expansion q qThird Lambda ell : ℝ)
    (z : InitializationCoordinate n r → ℝ)
    (hcov : paperOuterRowCovarianceBound (decodeInitialization z).1.outerWeight)
    (hz : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion (3 * Real.sqrt (r : ℝ) * Lambda * ell))
    (hq : 0 < q) (hqThird : 0 < qThird) (hqThird_cube : qThird ^ 3 = q)
    (hLambda : 0 < Lambda) (hell : 1 ≤ ell)
    (hmeshWidth : (2 : ℝ) / J ≤ qThird / (Lambda * ell))
    (hmeshRank : (J : ℝ) ≤ 3 * Lambda * ell / qThird) :
    finiteSourceRidgeEffectiveDimension
        (normalizedOutputFeatureEuclideanSynthesis (decodeInitialization z).1
          (initializationPostFirstKickReadableEffectiveDimensionParameters
            target expansion z))
        ((q / Lambda) / 2) (by positivity) ≤
      5 * Lambda * ell / qThird := by
  have hreadable :=
    initializationPostFirstKick_readableEffectiveDimension_half_le_of_threeSqrtChordUpper
      hn hr hJ target expansion (q / Lambda) Lambda ell z hcov hz
      (div_pos hq hLambda)
  have hwidthSq : ((2 : ℝ) / J) ^ 2 ≤ (qThird / (Lambda * ell)) ^ 2 :=
    (sq_le_sq₀ (by positivity) (by positivity)).mpr hmeshWidth
  have hresidual :
      (((2 : ℝ) / J) ^ 2 / 6) * (6 * Lambda ^ 2 * ell ^ 2) ≤ qThird ^ 2 := by
    calc
      (((2 : ℝ) / J) ^ 2 / 6) * (6 * Lambda ^ 2 * ell ^ 2) =
          ((2 : ℝ) / J) ^ 2 * (Lambda ^ 2 * ell ^ 2) := by ring
      _ ≤ (qThird / (Lambda * ell)) ^ 2 * (Lambda ^ 2 * ell ^ 2) :=
        mul_le_mul_of_nonneg_right hwidthSq
          (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      _ = qThird ^ 2 := by
        field_simp [ne_of_gt hLambda, ne_of_gt (lt_of_lt_of_le zero_lt_one hell)]
  have hresidualRidge :
      2 * ((((2 : ℝ) / J) ^ 2 / 6) * (6 * Lambda ^ 2 * ell ^ 2)) / (q / Lambda) ≤
        2 * qThird ^ 2 / (q / Lambda) := by
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hresidual (by norm_num)) (le_of_lt (div_pos hq hLambda))
  have hrootCancel : 2 * qThird ^ 2 / (q / Lambda) = 2 * Lambda / qThird := by
    rw [← hqThird_cube]
    field_simp [ne_of_gt hqThird, ne_of_gt hLambda]
  have hscaleRank : 2 * Lambda / qThird ≤ 2 * Lambda * ell / qThird := by
    calc
      2 * Lambda / qThird = (2 * Lambda / qThird) * 1 := by ring
      _ ≤ (2 * Lambda / qThird) * ell :=
        mul_le_mul_of_nonneg_left hell (by positivity)
      _ = 2 * Lambda * ell / qThird := by ring
  calc
    finiteSourceRidgeEffectiveDimension
        (normalizedOutputFeatureEuclideanSynthesis (decodeInitialization z).1
          (initializationPostFirstKickReadableEffectiveDimensionParameters
            target expansion z))
        ((q / Lambda) / 2) (by positivity) ≤
      (J : ℝ) +
        2 * ((((2 : ℝ) / J) ^ 2 / 6) * (6 * Lambda ^ 2 * ell ^ 2)) / (q / Lambda) :=
      hreadable
    _ ≤ (J : ℝ) + 2 * qThird ^ 2 / (q / Lambda) := add_le_add_right hresidualRidge _
    _ = (J : ℝ) + 2 * Lambda / qThird := by rw [hrootCancel]
    _ ≤ 5 * Lambda * ell / qThird := by
      calc
        (J : ℝ) + 2 * Lambda / qThird ≤
            3 * Lambda * ell / qThird + 2 * Lambda * ell / qThird :=
          add_le_add hmeshRank hscaleRank
        _ = 5 * Lambda * ell / qThird := by ring

end

end MMNNTrain
