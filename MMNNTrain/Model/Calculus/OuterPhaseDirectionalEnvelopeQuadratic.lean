import MMNNTrain.Model.Calculus.SecondVariationEnvelope
import Mathlib.Algebra.Order.Chebyshev

/-!
Quadratic finite-dimensional control of the directional outer-phase envelope.

The two Cauchy--Schwarz steps retain the actual squared energy of an outer
row.  A supplied row-energy cap can therefore be used in a uniform curvature
bound without replacing the direction by coordinatewise estimates.
-/

namespace MMNNTrain

noncomputable section

private theorem hiddenDirectionalEnvelope_sq_le_succ_mul_hiddenRowEnergy
    {n r : ℕ} (direction : TrainableParameters n r) (i : Fin r) :
    hiddenDirectionalEnvelope direction i ^ 2 ≤
      ((n : ℝ) + 1) *
        (direction.hiddenBias i ^ 2 + ∑ j, direction.hiddenWeight i j ^ 2) := by
  let coordinate : Option (Fin n) → ℝ := fun q =>
    match q with
    | none => |direction.hiddenBias i|
    | some j => |direction.hiddenWeight i j|
  have hCauchy := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := coordinate)
  change hiddenDirectionalEnvelope direction i ^ 2 ≤ _
  simpa only [hiddenDirectionalEnvelope, coordinate, Fintype.sum_option, sq_abs,
    Finset.card_univ, Fintype.card_option, Fintype.card_fin, Nat.cast_add, Nat.cast_one] using
    hCauchy

/-- The squared hidden-direction envelopes are controlled by the full
trainable squared norm, with the sharp finite coordinate count `n + 1`. -/
theorem sum_hiddenDirectionalEnvelope_sq_le_succ_mul_trainableNormSq
    {n r : ℕ} (direction : TrainableParameters n r) :
    (∑ i, hiddenDirectionalEnvelope direction i ^ 2) ≤
      ((n : ℝ) + 1) * trainableNormSq direction := by
  have hrow (i : Fin r) :
      hiddenDirectionalEnvelope direction i ^ 2 ≤
        ((n : ℝ) + 1) *
          (direction.hiddenBias i ^ 2 + ∑ j, direction.hiddenWeight i j ^ 2) :=
    hiddenDirectionalEnvelope_sq_le_succ_mul_hiddenRowEnergy direction i
  calc
    (∑ i, hiddenDirectionalEnvelope direction i ^ 2) ≤
        ∑ i, ((n : ℝ) + 1) *
          (direction.hiddenBias i ^ 2 + ∑ j, direction.hiddenWeight i j ^ 2) := by
      exact Finset.sum_le_sum fun i _ => hrow i
    _ = ((n : ℝ) + 1) *
          (∑ i, direction.hiddenBias i ^ 2 + ∑ i, ∑ j, direction.hiddenWeight i j ^ 2) := by
      calc
        ∑ i, ((n : ℝ) + 1) *
            (direction.hiddenBias i ^ 2 + ∑ j, direction.hiddenWeight i j ^ 2) =
            ∑ i, (((n : ℝ) + 1) * direction.hiddenBias i ^ 2 +
              ((n : ℝ) + 1) * ∑ j, direction.hiddenWeight i j ^ 2) := by
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = (∑ i, ((n : ℝ) + 1) * direction.hiddenBias i ^ 2) +
            ∑ i, ((n : ℝ) + 1) * ∑ j, direction.hiddenWeight i j ^ 2 :=
          Finset.sum_add_distrib
        _ = ((n : ℝ) + 1) *
            (∑ i, direction.hiddenBias i ^ 2 + ∑ i, ∑ j, direction.hiddenWeight i j ^ 2) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          ring
    _ ≤ ((n : ℝ) + 1) * trainableNormSq direction := by
      rw [trainableNormSq_eq_sum_squares]
      gcongr
      have houtputAmplitudeSq : 0 ≤ ∑ k, direction.outputAmplitude k ^ 2 :=
        Finset.sum_nonneg fun k _ => sq_nonneg (direction.outputAmplitude k)
      nlinarith [sq_nonneg direction.outputBias]

/-- The squared outer-phase directional envelope is at most the outer-row
energy times `n + 1` times the full squared trainable direction norm. -/
theorem outerPhaseDirectionalEnvelope_sq_le_outerWeightRowEnergy_mul_trainableNormSq
    {n r : ℕ} (fixed : FixedParameters n r) (direction : TrainableParameters n r)
    (k : Fin n) :
    outerPhaseDirectionalEnvelope fixed direction k ^ 2 ≤
      ((n : ℝ) + 1) * (∑ i, fixed.outerWeight k i ^ 2) * trainableNormSq direction := by
  have hCauchy := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r))
    (fun i => |fixed.outerWeight k i|) (fun i => hiddenDirectionalEnvelope direction i)
  have hCauchy' : outerPhaseDirectionalEnvelope fixed direction k ^ 2 ≤
      (∑ i, fixed.outerWeight k i ^ 2) *
        (∑ i, hiddenDirectionalEnvelope direction i ^ 2) := by
    simpa only [outerPhaseDirectionalEnvelope, sq_abs] using hCauchy
  calc
    outerPhaseDirectionalEnvelope fixed direction k ^ 2 ≤
        (∑ i, fixed.outerWeight k i ^ 2) *
          (∑ i, hiddenDirectionalEnvelope direction i ^ 2) := hCauchy'
    _ ≤ (∑ i, fixed.outerWeight k i ^ 2) *
          (((n : ℝ) + 1) * trainableNormSq direction) := by
      gcongr
      exact sum_hiddenDirectionalEnvelope_sq_le_succ_mul_trainableNormSq direction
    _ = ((n : ℝ) + 1) * (∑ i, fixed.outerWeight k i ^ 2) * trainableNormSq direction := by
      ring

/-- A supplied squared-energy cap for an outer row gives a uniform quadratic
envelope in the trainable direction. -/
theorem outerPhaseDirectionalEnvelope_sq_le_of_outerWeightRowEnergy_le
    {n r : ℕ} (fixed : FixedParameters n r) (direction : TrainableParameters n r)
    (k : Fin n) (rowEnergy : ℝ)
    (hrowEnergy : (∑ i, fixed.outerWeight k i ^ 2) ≤ rowEnergy) :
    outerPhaseDirectionalEnvelope fixed direction k ^ 2 ≤
      ((n : ℝ) + 1) * rowEnergy * trainableNormSq direction := by
  calc
    outerPhaseDirectionalEnvelope fixed direction k ^ 2 ≤
        ((n : ℝ) + 1) * (∑ i, fixed.outerWeight k i ^ 2) * trainableNormSq direction :=
      outerPhaseDirectionalEnvelope_sq_le_outerWeightRowEnergy_mul_trainableNormSq
        fixed direction k
    _ ≤ ((n : ℝ) + 1) * rowEnergy * trainableNormSq direction := by
      gcongr
      exact trainableNormSq_nonneg direction

/-- A squared-energy cap for an outer row supplies the homogeneous phase
envelope needed by the uniform curvature estimates. -/
theorem outerPhaseDirectionalEnvelope_le_sqrt_outerWeightRowEnergy_mul_sqrt_trainableNormSq
    {n r : ℕ} (fixed : FixedParameters n r) (direction : TrainableParameters n r)
    (k : Fin n) (rowEnergy : ℝ)
    (hrowEnergy : (∑ i, fixed.outerWeight k i ^ 2) ≤ rowEnergy) :
    outerPhaseDirectionalEnvelope fixed direction k ≤
      Real.sqrt (((n : ℝ) + 1) * rowEnergy) * Real.sqrt (trainableNormSq direction) := by
  have hrowEnergyNonneg : 0 ≤ rowEnergy := by
    calc
      0 ≤ ∑ i, fixed.outerWeight k i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      _ ≤ rowEnergy := hrowEnergy
  have hfactorNonneg : 0 ≤ ((n : ℝ) + 1) * rowEnergy :=
    mul_nonneg (by positivity) hrowEnergyNonneg
  apply (sq_le_sq₀ (outerPhaseDirectionalEnvelope_nonneg fixed direction k)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).1
  rw [mul_pow, Real.sq_sqrt hfactorNonneg,
    Real.sq_sqrt (trainableNormSq_nonneg direction)]
  simpa only [mul_assoc] using
    outerPhaseDirectionalEnvelope_sq_le_of_outerWeightRowEnergy_le
      fixed direction k rowEnergy hrowEnergy

end

end MMNNTrain
