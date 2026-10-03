import MMNNTrain.Initialization.EntryKick.Output.InitializationFirstKickTangentBounds
import MMNNTrain.Model.Network.InitializedRun
import MMNNTrain.Dynamics.StoppedPath.StoppedBallTangentCertificate

/-!
The full-entry first-kick output bound controls the stopped-ball tangent
envelope about the actual post-entry center by a displayed scalar.
-/

namespace MMNNTrain

noncomputable section

/-- Uniform output-amplitude and outer-weight caps bound the stopped-ball
tangent diagonal envelope by its finite width scalar. -/
theorem stoppedBallTangentKernelDiagonalEnvelope_le_of_uniform_bounds
    {n r : ℕ} (fixed : FixedParameters n r) (center : TrainableParameters n r)
    (amplitudeCap outerWeightCap rho : ℝ)
    (hamplitude : ∀ k, |center.outputAmplitude k| ≤ amplitudeCap)
    (hweight : ∀ k i, |fixed.outerWeight k i| ≤ outerWeightCap)
    (hamplitudeCap : 0 ≤ amplitudeCap) (houterWeightCap : 0 ≤ outerWeightCap)
    (hrho : 0 ≤ rho) :
    stoppedBallTangentKernelDiagonalEnvelope fixed center rho ≤
      1 + (n : ℝ) + ((n : ℝ) + 1) * (r : ℝ) *
        ((n : ℝ) * (amplitudeCap + rho) * outerWeightCap) ^ 2 := by
  have hcap : 0 ≤ amplitudeCap + rho := add_nonneg hamplitudeCap hrho
  have hproduct : 0 ≤ (n : ℝ) * (amplitudeCap + rho) * outerWeightCap := by
    positivity
  have hrow (i : Fin r) :
      ∑ k, (|center.outputAmplitude k| + rho) * |fixed.outerWeight k i| ≤
        (n : ℝ) * (amplitudeCap + rho) * outerWeightCap := by
    calc
      ∑ k, (|center.outputAmplitude k| + rho) * |fixed.outerWeight k i| ≤
          ∑ _k : Fin n, (amplitudeCap + rho) * outerWeightCap := by
        apply Finset.sum_le_sum
        intro k _
        calc
          (|center.outputAmplitude k| + rho) * |fixed.outerWeight k i| ≤
              (amplitudeCap + rho) * |fixed.outerWeight k i| :=
            mul_le_mul_of_nonneg_right (add_le_add (hamplitude k) le_rfl) (abs_nonneg _)
          _ ≤ (amplitudeCap + rho) * outerWeightCap :=
            mul_le_mul_of_nonneg_left (hweight k i) hcap
      _ = (n : ℝ) * (amplitudeCap + rho) * outerWeightCap := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  have hrowNonneg (i : Fin r) : 0 ≤
      ∑ k, (|center.outputAmplitude k| + rho) * |fixed.outerWeight k i| := by
    apply Finset.sum_nonneg
    intro k _
    exact mul_nonneg (add_nonneg (abs_nonneg _) hrho) (abs_nonneg _)
  have hsquares :
      ∑ i, (∑ k, (|center.outputAmplitude k| + rho) * |fixed.outerWeight k i|) ^ 2 ≤
        ∑ _i : Fin r, ((n : ℝ) * (amplitudeCap + rho) * outerWeightCap) ^ 2 := by
    apply Finset.sum_le_sum
    intro i _
    exact (sq_le_sq₀ (hrowNonneg i) hproduct).2 (hrow i)
  unfold stoppedBallTangentKernelDiagonalEnvelope
  calc
    1 + (n : ℝ) + ((n : ℝ) + 1) *
        ∑ i, (∑ k, (|center.outputAmplitude k| + rho) * |fixed.outerWeight k i|) ^ 2 ≤
      1 + (n : ℝ) + ((n : ℝ) + 1) *
        ∑ _i : Fin r, ((n : ℝ) * (amplitudeCap + rho) * outerWeightCap) ^ 2 := by
      gcongr
    _ = 1 + (n : ℝ) + ((n : ℝ) + 1) * (r : ℝ) *
        ((n : ℝ) * (amplitudeCap + rho) * outerWeightCap) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

/-- The explicit full-entry scalar for the tangent diagonal at the actual
post-entry center and on its radius-`rho` stopped ball. -/
def fullEntryPostEntryTangentDiagonalCap
    (target : RealTrigPolynomial) (n r : ℕ) (B A W etaKick rho : ℝ) : ℝ :=
  1 + (n : ℝ) + ((n : ℝ) + 1) * (r : ℝ) *
    ((n : ℝ) *
      (A + etaKick * (B + (n : ℝ) * A + target.coefficientSum) + rho) * W) ^ 2

/-- The actual post-entry center inherits a finite stopped-ball tangent
envelope directly from full entry and the exact first population-gradient kick. -/
theorem fullEntryEvent_stoppedBallTangentKernelDiagonalEnvelope_postEntry_zero_le
    (target : RealTrigPolynomial) {n r : ℕ} (B A W H etaKick etaInfinity rho : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hInfinity : 0 < etaInfinity) (hKick : etaInfinity < etaKick)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (hrho : 0 ≤ rho) :
    stoppedBallTangentKernelDiagonalEnvelope (decodeInitialization z).1
      ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory 0) rho ≤
      fullEntryPostEntryTangentDiagonalCap target n r B A W etaKick rho := by
  let residualCap := B + (n : ℝ) * A + target.coefficientSum
  have hresidualCap : 0 ≤ residualCap := by
    dsimp only [residualCap]
    exact add_nonneg (add_nonneg hB (mul_nonneg (Nat.cast_nonneg _) hA))
      target.coefficientSum_nonneg
  have hKickPos : 0 < etaKick := hInfinity.trans hKick
  have hamplitudeCap : 0 ≤ A + etaKick * residualCap := by
    exact add_nonneg hA (mul_nonneg hKickPos.le hresidualCap)
  change stoppedBallTangentKernelDiagonalEnvelope (decodeInitialization z).1
    ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory 0) rho ≤
      1 + (n : ℝ) + ((n : ℝ) + 1) * (r : ℝ) *
        ((n : ℝ) * (A + etaKick * residualCap + rho) * W) ^ 2
  apply stoppedBallTangentKernelDiagonalEnvelope_le_of_uniform_bounds
    (decodeInitialization z).1
    ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory 0)
    (A + etaKick * residualCap) W rho
  · intro k
    change |((exactPopulationGradientRun (decodeInitialization z).1 target etaKick etaInfinity
      (decodeInitialization z).2).trajectory 1).outputAmplitude k| ≤ A + etaKick * residualCap
    rw [exactPopulationGradientRun_first_update]
    simpa only [abs_of_pos hKickPos, residualCap] using
      fullEntryEvent_abs_populationGradientStep_outputAmplitude_le
        B A W H etaKick hB hA z hz target k
  · exact fullEntryEvent_decoded_outerWeight_bounds B A W H z hz
  · exact hamplitudeCap
  · exact hW
  · exact hrho

/-- The explicit post-entry tangent cap turns the candidate-step margin into
one scalar inequality. -/
theorem fullEntryEvent_candidateMargin_of_postEntryTangentCap
    (target : RealTrigPolynomial) {n r : ℕ} (B A W H etaKick etaInfinity E rho : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hInfinity : 0 < etaInfinity) (hKick : etaInfinity < etaKick)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (hE : 0 ≤ E) (hrho : 0 ≤ rho)
    (hmargin : 4 * etaInfinity ^ 2 *
      (2 * fullEntryPostEntryTangentDiagonalCap target n r B A W etaKick rho * E) ≤
        (rho / 10) ^ 2) :
    4 * etaInfinity ^ 2 *
      (2 * stoppedBallTangentKernelDiagonalEnvelope (decodeInitialization z).1
        ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory 0)
        rho * E) ≤ (rho / 10) ^ 2 := by
  have henvelope := fullEntryEvent_stoppedBallTangentKernelDiagonalEnvelope_postEntry_zero_le
    target B A W H etaKick etaInfinity rho hB hA hW hInfinity hKick z hz hrho
  have hfactor : 0 ≤ 4 * etaInfinity ^ 2 * 2 * E := by positivity
  calc
    4 * etaInfinity ^ 2 *
        (2 * stoppedBallTangentKernelDiagonalEnvelope (decodeInitialization z).1
          ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory 0)
          rho * E) =
        (4 * etaInfinity ^ 2 * 2 * E) *
          stoppedBallTangentKernelDiagonalEnvelope (decodeInitialization z).1
            ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory 0)
            rho := by ring
    _ ≤ (4 * etaInfinity ^ 2 * 2 * E) *
        fullEntryPostEntryTangentDiagonalCap target n r B A W etaKick rho :=
      mul_le_mul_of_nonneg_left henvelope hfactor
    _ = 4 * etaInfinity ^ 2 *
        (2 * fullEntryPostEntryTangentDiagonalCap target n r B A W etaKick rho * E) := by ring
    _ ≤ (rho / 10) ^ 2 := hmargin

end

end MMNNTrain
