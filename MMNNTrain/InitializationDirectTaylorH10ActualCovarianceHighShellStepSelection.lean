import MMNNTrain.InitializationFullEntryStaticCurvatureSchedule
import MMNNTrain.InitializationFullEntryPostEntryTangentEnvelope
import MMNNTrain.PopulationLossUniformCurvatureQuadratic
import MMNNTrain.ScheduleParameters

/-!
The elementary post-entry step-size selector for the direct-Taylor `H^10`
high-shell route.  The first update, source shell, and covariance margin are
independent of this choice.  Once their positive stopped-ball radius is
fixed, one sufficiently small positive post-entry step discharges all four
purely scalar controls used by the canonical hitting theorem.
-/

namespace MMNNTrain

noncomputable section

namespace RealTrigPolynomial

private theorem exists_positive_step_controls
    (kick nmu rho diagonal curvature : ℝ)
    (hkick : 0 < kick) (hnmu : 0 < nmu) (hrho : 0 < rho)
    (hdiagonal : 0 ≤ diagonal) (hcurvature : 0 ≤ curvature) :
    ∃ etaInfinity : ℝ, 0 < etaInfinity ∧ etaInfinity < kick ∧
      etaInfinity * nmu / 2 ≤ 1 ∧ etaInfinity * nmu ≤ 1 / 4 ∧
      4 * etaInfinity ^ 2 * diagonal ≤ (rho / 10) ^ 2 ∧
      2 * etaInfinity * curvature ≤ 1 := by
  let etaInfinity := min (kick / 2)
    (min (1 / (4 * nmu))
      (min (rho / (20 * (1 + Real.sqrt diagonal))) (1 / (2 * (1 + curvature)))))
  have hsqrt : 0 ≤ Real.sqrt diagonal := Real.sqrt_nonneg _
  have hsqrtDenom : 0 < 1 + Real.sqrt diagonal := by positivity
  have hcurvatureDenom : 0 < 1 + curvature := by linarith
  have hkicker : 0 < kick / 2 := by linarith
  have hrate : 0 < 1 / (4 * nmu) := by positivity
  have hmargin : 0 < rho / (20 * (1 + Real.sqrt diagonal)) := by positivity
  have hstable : 0 < 1 / (2 * (1 + curvature)) := by positivity
  have hetaInfinity : 0 < etaInfinity := by
    dsimp only [etaInfinity]
    exact lt_min hkicker (lt_min hrate (lt_min hmargin hstable))
  have hkickBound : etaInfinity ≤ kick / 2 := by
    exact min_le_left _ _
  have hrateBound : etaInfinity ≤ 1 / (4 * nmu) := by
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hmarginBound : etaInfinity ≤ rho / (20 * (1 + Real.sqrt diagonal)) := by
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hstableBound : etaInfinity ≤ 1 / (2 * (1 + curvature)) := by
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hstep : etaInfinity * nmu ≤ 1 / 4 := by
    calc
      etaInfinity * nmu ≤ (1 / (4 * nmu)) * nmu :=
        mul_le_mul_of_nonneg_right hrateBound hnmu.le
      _ = 1 / 4 := by field_simp
  have hproduct : etaInfinity * Real.sqrt diagonal ≤ rho / 20 := by
    calc
      etaInfinity * Real.sqrt diagonal ≤ etaInfinity * (1 + Real.sqrt diagonal) := by
        nlinarith
      _ ≤ (rho / (20 * (1 + Real.sqrt diagonal))) *
          (1 + Real.sqrt diagonal) :=
        mul_le_mul_of_nonneg_right hmarginBound hsqrtDenom.le
      _ = rho / 20 := by field_simp
  have hproductNonneg : 0 ≤ etaInfinity * Real.sqrt diagonal := by positivity
  have hproductSq : (etaInfinity * Real.sqrt diagonal) ^ 2 ≤ (rho / 20) ^ 2 :=
    (sq_le_sq₀ hproductNonneg (by positivity)).2 hproduct
  refine ⟨etaInfinity, hetaInfinity, ?_, ?_, hstep, ?_, ?_⟩
  · linarith
  · nlinarith
  · calc
      4 * etaInfinity ^ 2 * diagonal =
          4 * etaInfinity ^ 2 * (Real.sqrt diagonal) ^ 2 := by
        rw [Real.sq_sqrt hdiagonal]
      _ = 4 * (etaInfinity * Real.sqrt diagonal) ^ 2 := by
        ring
      _ ≤ 4 * (rho / 20) ^ 2 := mul_le_mul_of_nonneg_left hproductSq (by norm_num)
      _ = (rho / 10) ^ 2 := by ring
  · calc
      2 * etaInfinity * curvature ≤
          2 * (1 / (2 * (1 + curvature))) * curvature := by
        gcongr
      _ = curvature / (1 + curvature) := by field_simp
      _ ≤ 1 := (div_le_iff₀ hcurvatureDenom).2 (by linarith)

/-- Once the radius is positive, the direct-Taylor high-shell dynamics admit
a positive post-entry step satisfying every scalar condition that genuinely
depends on that step.  The initial-shell, transport, and PL-scale conditions
remain separate because reducing the step size cannot establish them. -/
theorem exists_etaInfinity_directTaylorH10ActualCovarianceHighShell_stepControls
    (target : RealTrigPolynomial) {n r : ℕ}
    (B A W expansion E rho nmu : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hkick : 0 < etaKick n r expansion) (hnmu : 0 < nmu)
    (henergy : 0 ≤ E) (hrho : 0 < rho) :
    ∃ etaInfinity : ℝ, 0 < etaInfinity ∧ etaInfinity < etaKick n r expansion ∧
      etaInfinity * nmu / 2 ≤ 1 ∧ etaInfinity * nmu ≤ 1 / 4 ∧
      4 * etaInfinity ^ 2 *
          (2 * fullEntryPostEntryTangentDiagonalCap target n r B A W (etaKick n r expansion)
            rho * E) ≤
        (rho / 10) ^ 2 ∧
      2 * etaInfinity *
          populationLossLineUniformCurvatureQuadraticConstant n
            (B + (etaKick n r expansion *
              Real.sqrt (fullEntryGradientNormSqCap target n r B A W) +
                rho) +
              (n : ℝ) * (A +
                (etaKick n r expansion * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) +
                  rho)) +
              target.coefficientSum)
            (A +
              (etaKick n r expansion * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) +
                rho))
            ((r : ℝ) * W ^ 2) ≤ 1 := by
  let diagonal := 2 * fullEntryPostEntryTangentDiagonalCap target n r B A W
    (etaKick n r expansion) rho * E
  let curvature := populationLossLineUniformCurvatureQuadraticConstant n
    (B + (etaKick n r expansion * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho) +
      (n : ℝ) * (A +
        (etaKick n r expansion * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho)) +
      target.coefficientSum)
    (A +
      (etaKick n r expansion * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho))
    ((r : ℝ) * W ^ 2)
  have hdiagonal : 0 ≤ diagonal := by
    dsimp only [diagonal]
    unfold fullEntryPostEntryTangentDiagonalCap
    positivity
  have hcurvature : 0 ≤ curvature := by
    dsimp only [curvature]
    have hkickNonneg : 0 ≤ etaKick n r expansion := hkick.le
    have hradius : 0 ≤ etaKick n r expansion *
        Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho := by
      positivity
    have houtput : 0 ≤ A +
        (etaKick n r expansion * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) +
          rho) := by positivity
    have hresidual : 0 ≤ B +
        (etaKick n r expansion * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho) +
        (n : ℝ) * (A +
          (etaKick n r expansion * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) +
            rho)) + target.coefficientSum := by
      exact add_nonneg
        (add_nonneg (add_nonneg hB hradius) (mul_nonneg (Nat.cast_nonneg _) houtput))
        target.coefficientSum_nonneg
    unfold populationLossLineUniformCurvatureQuadraticConstant
    apply add_nonneg
    · apply add_nonneg <;> positivity
    · apply mul_nonneg (mul_nonneg hresidual (Nat.cast_nonneg _))
      exact add_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
        (mul_nonneg houtput (sq_nonneg _))
  obtain ⟨etaInfinity, hetaInfinity, hlt, hrate, hstep, hmargin, hstable⟩ :=
    exists_positive_step_controls (etaKick n r expansion) nmu rho diagonal curvature hkick hnmu
      hrho hdiagonal hcurvature
  exact ⟨etaInfinity, hetaInfinity, hlt, hrate, hstep, hmargin, hstable⟩

end RealTrigPolynomial

end

end MMNNTrain
