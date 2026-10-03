import MMNNTrain.Initialization.ProbabilityBounds.InitializationAnchoredGaussianFieldFixedPoint
import MMNNTrain.Model.Calculus.PopulationLossDirectionalRegularity
import MMNNTrain.Model.Calculus.OuterPhaseDirectionalEnvelopeQuadratic

/-!
# Gaussian-field control of the trainable-ball Hessian

The initialized amplitude part of the second variation is the quadratic
matrix field `H`.  The remaining amplitude motion along a candidate segment is
charged by its Euclidean displacement and a fourth-moment bound on the outer
phase velocities.  This separates the manuscript's Gaussian-field estimates
from the deterministic descent argument.
-/

namespace MMNNTrain

noncomputable section

private theorem hiddenDirectionalVariation_sq_sum_le
    {n r : ℕ} (fixed : FixedParameters n r)
    (direction : TrainableParameters n r) (x : ℝ) :
    (∑ i, hiddenDirectionalVariation fixed direction i x ^ 2) ≤
      ((n : ℝ) + 1) * trainableNormSq direction := by
  calc
    (∑ i, hiddenDirectionalVariation fixed direction i x ^ 2) ≤
        ∑ i, hiddenDirectionalEnvelope direction i ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      have hi := abs_hiddenDirectionalVariation_le_hiddenDirectionalEnvelope fixed
        direction i x
      simpa only [sq_abs] using
        (sq_le_sq₀ (abs_nonneg _) (hiddenDirectionalEnvelope_nonneg direction i)).2 hi
    _ ≤ ((n : ℝ) + 1) * trainableNormSq direction :=
      sum_hiddenDirectionalEnvelope_sq_le_succ_mul_trainableNormSq direction

/-- A uniform outer-row energy cap controls the second moment of every
directional phase without an additional random-field hypothesis. -/
theorem outerPhaseDirectionalVariation_sq_sum_le_of_rowEnergy
    {n r : ℕ} (fixed : FixedParameters n r)
    (direction : TrainableParameters n r) (x rowEnergy : ℝ)
    (hrowEnergyNonneg : 0 ≤ rowEnergy)
    (hrowEnergy : ∀ k, ∑ i, fixed.outerWeight k i ^ 2 ≤ rowEnergy) :
    (∑ k, outerPhaseDirectionalVariation fixed direction k x ^ 2) ≤
      (n : ℝ) * ((n : ℝ) + 1) * rowEnergy * trainableNormSq direction := by
  let cap := ((n : ℝ) + 1) * rowEnergy * trainableNormSq direction
  have hcap : 0 ≤ cap :=
    mul_nonneg (mul_nonneg (by positivity) hrowEnergyNonneg)
      (trainableNormSq_nonneg direction)
  have hterm (k : Fin n) :
      outerPhaseDirectionalVariation fixed direction k x ^ 2 ≤ cap := by
    have henv := outerPhaseDirectionalEnvelope_sq_le_of_outerWeightRowEnergy_le
      fixed direction k rowEnergy (hrowEnergy k)
    have hvariation := abs_outerPhaseDirectionalVariation_le_outerPhaseDirectionalEnvelope
      fixed direction k x
    calc
      outerPhaseDirectionalVariation fixed direction k x ^ 2 ≤
          outerPhaseDirectionalEnvelope fixed direction k ^ 2 := by
        simpa only [sq_abs] using
          (sq_le_sq₀ (abs_nonneg _) (outerPhaseDirectionalEnvelope_nonneg fixed direction k)).2
            hvariation
      _ ≤ cap := by simpa only [cap] using henv
  calc
    (∑ k, outerPhaseDirectionalVariation fixed direction k x ^ 2) ≤
        ∑ _k : Fin n, cap := Finset.sum_le_sum fun k _ ↦ hterm k
    _ = (n : ℝ) * cap := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = (n : ℝ) * ((n : ℝ) + 1) * rowEnergy * trainableNormSq direction := by
      dsimp only [cap]
      ring

/-- The fourth moment follows from the same row-energy cap by squaring the
pointwise phase envelope; its dimension factor is explicit. -/
theorem outerPhaseDirectionalVariation_fourth_sum_le_of_rowEnergy
    {n r : ℕ} (fixed : FixedParameters n r)
    (direction : TrainableParameters n r) (x rowEnergy : ℝ)
    (hrowEnergyNonneg : 0 ≤ rowEnergy)
    (hrowEnergy : ∀ k, ∑ i, fixed.outerWeight k i ^ 2 ≤ rowEnergy) :
    (∑ k, outerPhaseDirectionalVariation fixed direction k x ^ 4) ≤
      (n : ℝ) * ((n : ℝ) + 1) ^ 2 * rowEnergy ^ 2 *
        trainableNormSq direction ^ 2 := by
  let cap := ((n : ℝ) + 1) * rowEnergy * trainableNormSq direction
  have hcap : 0 ≤ cap :=
    mul_nonneg (mul_nonneg (by positivity) hrowEnergyNonneg)
      (trainableNormSq_nonneg direction)
  have hterm (k : Fin n) :
      outerPhaseDirectionalVariation fixed direction k x ^ 4 ≤ cap ^ 2 := by
    have henv := outerPhaseDirectionalEnvelope_sq_le_of_outerWeightRowEnergy_le
      fixed direction k rowEnergy (hrowEnergy k)
    have hvariation := abs_outerPhaseDirectionalVariation_le_outerPhaseDirectionalEnvelope
      fixed direction k x
    have hsquare : outerPhaseDirectionalVariation fixed direction k x ^ 2 ≤ cap := by
      calc
        outerPhaseDirectionalVariation fixed direction k x ^ 2 ≤
            outerPhaseDirectionalEnvelope fixed direction k ^ 2 := by
          simpa only [sq_abs] using
            (sq_le_sq₀ (abs_nonneg _)
              (outerPhaseDirectionalEnvelope_nonneg fixed direction k)).2 hvariation
        _ ≤ cap := by simpa only [cap] using henv
    calc
      outerPhaseDirectionalVariation fixed direction k x ^ 4 =
          (outerPhaseDirectionalVariation fixed direction k x ^ 2) ^ 2 := by ring
      _ ≤ cap ^ 2 :=
        (sq_le_sq₀ (sq_nonneg _) hcap).2 hsquare
  calc
    (∑ k, outerPhaseDirectionalVariation fixed direction k x ^ 4) ≤
        ∑ _k : Fin n, cap ^ 2 := Finset.sum_le_sum fun k _ ↦ hterm k
    _ = (n : ℝ) * cap ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = (n : ℝ) * ((n : ℝ) + 1) ^ 2 * rowEnergy ^ 2 *
        trainableNormSq direction ^ 2 := by
      dsimp only [cap]
      ring

/-- A uniform bound on the initialized Gaussian matrix field, together with
phase second/fourth moments and a bound on amplitude displacement, gives a
quadratic directional Hessian bound along an affine candidate segment.

The hypotheses `hphaseSq` and `hphaseFourth` are precisely where the
conditional Gaussian-field/net estimates enter.  The proof does not replace
them by a coordinatewise maximum over outer rows. -/
theorem abs_networkSecondVariationAlong_le_of_initializedMatrixField
    {n r : ℕ} (fixed : FixedParameters n r)
    (parameters direction : TrainableParameters n r) (t x : ℝ)
    (beta gamma matrixCap radius : ℝ)
    (hbeta : 0 ≤ beta) (hgamma : 0 ≤ gamma)
    (hmatrixCap : 0 ≤ matrixCap)
    (hphaseSq :
      (∑ k, outerPhaseDirectionalVariation fixed direction k x ^ 2) ≤
        beta * trainableNormSq direction)
    (hphaseFourth :
      (∑ k, outerPhaseDirectionalVariation fixed direction k x ^ 4) ≤
        gamma * trainableNormSq direction ^ 2)
    (hamplitudeDisplacement :
      |t| * Real.sqrt (∑ k, direction.outputAmplitude k ^ 2) ≤ radius)
    (hmatrix :
      |initializedMatrixFieldQuadratic fixed.outerWeight fixed.outerBias
        (hiddenCurve fixed (parameterPerturb parameters direction t) x)
        (fun i ↦ hiddenDirectionalVariation fixed direction i x)
        parameters.outputAmplitude| ≤
      matrixCap *
        ∑ i, hiddenDirectionalVariation fixed direction i x ^ 2) :
    |networkSecondVariationAlong fixed parameters direction t x| ≤
      (2 * Real.sqrt beta + (n + 1 : ℝ) * matrixCap +
        radius * Real.sqrt gamma) * trainableNormSq direction := by
  let q := trainableNormSq direction
  let vel := fun k ↦ outerPhaseDirectionalVariation fixed direction k x
  let ampSq := ∑ k, direction.outputAmplitude k ^ 2
  let phaseSq := ∑ k, vel k ^ 2
  let phaseFourth := ∑ k, vel k ^ 4
  let hiddenSq := ∑ i, hiddenDirectionalVariation fixed direction i x ^ 2
  let matrixField := initializedMatrixFieldQuadratic fixed.outerWeight fixed.outerBias
    (hiddenCurve fixed (parameterPerturb parameters direction t) x)
    (fun i ↦ hiddenDirectionalVariation fixed direction i x)
    parameters.outputAmplitude
  have hq : 0 ≤ q := by dsimp [q]; exact trainableNormSq_nonneg direction
  have hampSq : 0 ≤ ampSq := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hphaseSq0 : 0 ≤ phaseSq := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hphaseFourth0 : 0 ≤ phaseFourth :=
    Finset.sum_nonneg fun k _ => by positivity
  have hhiddenSq : 0 ≤ hiddenSq := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hampLe : ampSq ≤ q := by
    have hBias : 0 ≤ direction.outputBias ^ 2 := sq_nonneg _
    have hHiddenBias : 0 ≤ ∑ i, direction.hiddenBias i ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have hHiddenWeight : 0 ≤ ∑ i, ∑ j, direction.hiddenWeight i j ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    dsimp only [ampSq, q]
    rw [trainableNormSq_eq_sum_squares]
    linarith
  have hphaseSq' : phaseSq ≤ beta * q := by
    simpa only [phaseSq, vel, q] using hphaseSq
  have hphaseFourth' : phaseFourth ≤ gamma * q ^ 2 := by
    simpa only [phaseFourth, vel, q] using hphaseFourth
  have hhiddenUpper : hiddenSq ≤ ((n : ℝ) + 1) * q := by
    simpa only [hiddenSq, q] using
      hiddenDirectionalVariation_sq_sum_le fixed direction x
  have hmatrixAbs : |matrixField| ≤ matrixCap * hiddenSq := by
    simpa only [matrixField] using hmatrix
  have hsin (k : Fin n) : |Real.sin
      (outerPhase fixed (parameterPerturb parameters direction t) k x)| ≤ 1 :=
    Real.abs_sin_le_one _
  have hcos (k : Fin n) : |Real.cos
      (outerPhase fixed (parameterPerturb parameters direction t) k x)| ≤ 1 :=
    Real.abs_cos_le_one _
  have hvel (k : Fin n) : vel k =
      ∑ i, hiddenDirectionalVariation fixed direction i x * fixed.outerWeight k i := by
    dsimp [vel, outerPhaseDirectionalVariation]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hamp (k : Fin n) :
      (parameterPerturb parameters direction t).outputAmplitude k =
        parameters.outputAmplitude k + t * direction.outputAmplitude k := by
    simp [parameterPerturb, simultaneousStep]
  have hmatrixField_eq : matrixField =
      ∑ k, vel k ^ 2 *
        Real.sin (outerPhase fixed (parameterPerturb parameters direction t) k x) *
        parameters.outputAmplitude k := by
    dsimp only [matrixField, initializedMatrixFieldQuadratic]
    apply Finset.sum_congr rfl
    intro k _
    rw [← hvel k]
    simp only [outerPhase]
  have hrepresentation :
      networkSecondVariationAlong fixed parameters direction t x =
        2 * (∑ k, direction.outputAmplitude k *
          (Real.cos (outerPhase fixed (parameterPerturb parameters direction t) k x) *
            vel k)) - matrixField - t * (∑ k, direction.outputAmplitude k *
          (Real.sin (outerPhase fixed (parameterPerturb parameters direction t) k x) *
                vel k ^ 2)) := by
    simp only [networkSecondVariationAlong, hamp]
    rw [hmatrixField_eq]
    rw [Finset.mul_sum, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hcrossAbs :
      |∑ k, direction.outputAmplitude k *
        (Real.cos (outerPhase fixed (parameterPerturb parameters direction t) k x) *
          vel k)| ≤ Real.sqrt ampSq * Real.sqrt phaseSq := by
    calc
      |∑ k, direction.outputAmplitude k *
          (Real.cos (outerPhase fixed (parameterPerturb parameters direction t) k x) *
            vel k)| ≤
          ∑ k, |direction.outputAmplitude k| * |vel k| := by
        calc
          _ ≤ ∑ k, |direction.outputAmplitude k *
              (Real.cos (outerPhase fixed (parameterPerturb parameters direction t) k x) *
                vel k)| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ k, (|direction.outputAmplitude k| *
              |Real.cos (outerPhase fixed (parameterPerturb parameters direction t) k x)|) *
                |vel k| := by
            apply Finset.sum_congr rfl
            intro k _
            rw [abs_mul, abs_mul]
            ring
          _ ≤ ∑ k, |direction.outputAmplitude k| * |vel k| := by
            apply Finset.sum_le_sum
            intro k _
            have hcos' : 0 ≤ |Real.cos
                (outerPhase fixed (parameterPerturb parameters direction t) k x)| := abs_nonneg _
            calc
              (|direction.outputAmplitude k| *
                  |Real.cos (outerPhase fixed (parameterPerturb parameters direction t) k x)|) *
                    |vel k| ≤ |direction.outputAmplitude k| * 1 * |vel k| := by
                gcongr
                exact hcos k
              _ = |direction.outputAmplitude k| * |vel k| := by ring
      _ ≤ Real.sqrt (∑ k, |direction.outputAmplitude k| ^ 2) *
          Real.sqrt (∑ k, |vel k| ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
      _ = Real.sqrt ampSq * Real.sqrt phaseSq := by simp [ampSq, phaseSq, sq_abs]
  have hcorrectionAbs :
      |∑ k, direction.outputAmplitude k *
        (Real.sin (outerPhase fixed (parameterPerturb parameters direction t) k x) *
          vel k ^ 2)| ≤ Real.sqrt ampSq * Real.sqrt phaseFourth := by
    calc
      |∑ k, direction.outputAmplitude k *
          (Real.sin (outerPhase fixed (parameterPerturb parameters direction t) k x) *
            vel k ^ 2)| ≤
          ∑ k, |direction.outputAmplitude k| * vel k ^ 2 := by
        calc
          _ ≤ ∑ k, |direction.outputAmplitude k *
              (Real.sin (outerPhase fixed (parameterPerturb parameters direction t) k x) *
                vel k ^ 2)| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ k, (|direction.outputAmplitude k| *
              |Real.sin (outerPhase fixed (parameterPerturb parameters direction t) k x)|) *
                vel k ^ 2 := by
            apply Finset.sum_congr rfl
            intro k _
            rw [abs_mul, abs_mul]
            rw [abs_of_nonneg (sq_nonneg (vel k))]
            ring
          _ ≤ ∑ k, |direction.outputAmplitude k| * vel k ^ 2 := by
            apply Finset.sum_le_sum
            intro k _
            calc
              (|direction.outputAmplitude k| *
                  |Real.sin (outerPhase fixed (parameterPerturb parameters direction t) k x)|) *
                    vel k ^ 2 ≤ |direction.outputAmplitude k| * 1 * vel k ^ 2 := by
                gcongr
                exact hsin k
              _ = |direction.outputAmplitude k| * vel k ^ 2 := by ring
      _ = ∑ k, |direction.outputAmplitude k| * |vel k ^ 2| := by
        apply Finset.sum_congr rfl
        intro k _
        rw [abs_of_nonneg (sq_nonneg (vel k))]
      _ ≤ Real.sqrt (∑ k, |direction.outputAmplitude k| ^ 2) *
          Real.sqrt (∑ k, |vel k ^ 2| ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
      _ = Real.sqrt ampSq * Real.sqrt phaseFourth := by
        have hampSum : (∑ k, |direction.outputAmplitude k| ^ 2) = ampSq := by
          simp [ampSq, sq_abs]
        have hphaseSum : (∑ k, |vel k ^ 2| ^ 2) = phaseFourth := by
          unfold phaseFourth
          apply Finset.sum_congr rfl
          intro k _
          simp only [sq_abs]
          ring
        rw [hampSum, hphaseSum]
  have hcross :
      2 * |∑ k, direction.outputAmplitude k *
        (Real.cos (outerPhase fixed (parameterPerturb parameters direction t) k x) *
          vel k)| ≤ 2 * Real.sqrt beta * q := by
    have hrootAmp : Real.sqrt ampSq ≤ Real.sqrt q := Real.sqrt_le_sqrt hampLe
    have hrootPhase : Real.sqrt phaseSq ≤ Real.sqrt (beta * q) :=
      Real.sqrt_le_sqrt hphaseSq'
    have hrootProd : Real.sqrt q * Real.sqrt (beta * q) = Real.sqrt beta * q := by
      rw [Real.sqrt_mul hbeta]
      calc
        Real.sqrt q * (Real.sqrt beta * Real.sqrt q) =
            Real.sqrt beta * (Real.sqrt q * Real.sqrt q) := by ring
        _ = Real.sqrt beta * q := by rw [Real.mul_self_sqrt hq]
    calc
      _ ≤ 2 * (Real.sqrt ampSq * Real.sqrt phaseSq) := by
        gcongr
      _ ≤ 2 * (Real.sqrt q * Real.sqrt (beta * q)) := by
        gcongr
      _ = 2 * Real.sqrt beta * q := by rw [hrootProd]; ring
  have hrootFourth : Real.sqrt phaseFourth ≤ Real.sqrt gamma * q := by
    have hroot := Real.sqrt_le_sqrt hphaseFourth'
    have hprod : Real.sqrt (gamma * q ^ 2) = Real.sqrt gamma * q := by
      rw [Real.sqrt_mul hgamma, Real.sqrt_sq hq]
    calc
      Real.sqrt phaseFourth ≤ Real.sqrt (gamma * q ^ 2) := hroot
      _ = Real.sqrt gamma * q := hprod
  have hcorrection :
      |t| * |∑ k, direction.outputAmplitude k *
        (Real.sin (outerPhase fixed (parameterPerturb parameters direction t) k x) *
          vel k ^ 2)| ≤ radius * Real.sqrt gamma * q := by
    calc
      _ ≤ |t| * (Real.sqrt ampSq * Real.sqrt phaseFourth) := by
        exact mul_le_mul_of_nonneg_left hcorrectionAbs (abs_nonneg _)
      _ = (|t| * Real.sqrt ampSq) * Real.sqrt phaseFourth := by ring
      _ ≤ (|t| * Real.sqrt ampSq) * (Real.sqrt gamma * q) :=
        mul_le_mul_of_nonneg_left hrootFourth (by positivity)
      _ ≤ radius * (Real.sqrt gamma * q) :=
        mul_le_mul_of_nonneg_right hamplitudeDisplacement (by positivity)
      _ = radius * Real.sqrt gamma * q := by ring
  have hmatrixBound : |matrixField| ≤ matrixCap * ((n : ℝ) + 1) * q := by
    calc
      |matrixField| ≤ matrixCap * hiddenSq := hmatrixAbs
      _ ≤ matrixCap * (((n : ℝ) + 1) * q) :=
        mul_le_mul_of_nonneg_left hhiddenUpper hmatrixCap
      _ = matrixCap * ((n : ℝ) + 1) * q := by ring
  rw [hrepresentation]
  calc
    |2 * (∑ k, direction.outputAmplitude k *
        (Real.cos (outerPhase fixed (parameterPerturb parameters direction t) k x) *
          vel k)) - matrixField - t * (∑ k, direction.outputAmplitude k *
            (Real.sin (outerPhase fixed (parameterPerturb parameters direction t) k x) *
              vel k ^ 2))| ≤
      2 * |∑ k, direction.outputAmplitude k *
        (Real.cos (outerPhase fixed (parameterPerturb parameters direction t) k x) * vel k)| +
        |matrixField| + |t| * |∑ k, direction.outputAmplitude k *
          (Real.sin (outerPhase fixed (parameterPerturb parameters direction t) k x) *
            vel k ^ 2)| := by
        calc
          _ ≤ |2 * (∑ k, direction.outputAmplitude k *
                (Real.cos (outerPhase fixed (parameterPerturb parameters direction t) k x) *
                  vel k)) - matrixField| +
                |t * (∑ k, direction.outputAmplitude k *
                  (Real.sin (outerPhase fixed (parameterPerturb parameters direction t) k x) *
                    vel k ^ 2))| := abs_sub _ _
          _ ≤ (|2 * (∑ k, direction.outputAmplitude k *
                (Real.cos (outerPhase fixed (parameterPerturb parameters direction t) k x) *
                  vel k))| + |matrixField|) +
                |t * (∑ k, direction.outputAmplitude k *
                  (Real.sin (outerPhase fixed (parameterPerturb parameters direction t) k x) *
                    vel k ^ 2))| :=
              add_le_add (abs_sub _ _) le_rfl
          _ = _ := by rw [abs_mul, abs_mul]; norm_num
    _ ≤ 2 * Real.sqrt beta * q +
        (matrixCap * ((n : ℝ) + 1) * q) +
        (radius * Real.sqrt gamma * q) := by
      exact add_le_add (add_le_add hcross hmatrixBound) hcorrection
    _ = (2 * Real.sqrt beta + (n + 1 : ℝ) * matrixCap +
        radius * Real.sqrt gamma) * q := by ring
    _ = _ := by rfl

end

end MMNNTrain
