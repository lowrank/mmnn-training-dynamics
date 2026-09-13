import MMNNTrain.InitializationFullEntryExplicitTailLogDegree
import MMNNTrain.InitializationPostEntryTargetResidualCaptureOrPL

/-!
The initialized entry capture-or-PL route with its direct-Taylor source-error
premise discharged by the existing full-entry explicit logarithmic degree.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- On full entry, the explicit full-entry Cauchy logarithmic degree supplies
the direct-Taylor error hypothesis in the determinant/high-Gram initialized
entry alternative.  The determinant and target-projection premises remain
separate analytic conditions. -/
theorem fullEntryEvent_initializedMMNNPostEntry_capture_or_pl_of_targetProjectionResidual_logDegree
    (target : RealTrigPolynomial) {n r : ℕ} (B A W H : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (etaKick etaInfinity : ℝ) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (hn : n ≠ 0) {δ τ d : ℝ} (hδ : 0 < δ)
    (hτ : 0 < τ) (hd : 0 ≤ d)
    (hdet : d ≤ (target.directTaylorHighTargetGram
      (nonAmplitudeEnvironmentTuple n r z)
      (fullEntryDirectTaylorExplicitTailLogDegree n r W H δ) τ).det)
    (epsilon : ℝ) (hepsilon : 0 ≤ epsilon)
    (projectionError : ℝ) (hprojectionError_nonneg : 0 ≤ projectionError)
    (hprojectionError : projectionError < 1)
    (hcoefficient : 0 ≤
      d / ((1 + (δ + τ)) ^ 2 * (1 + target.centeredTargetL2Energy) *
        max 1 target.centeredTargetL2Energy) - (2 * (δ + τ) + (δ + τ) ^ 2))
    (hresidual :
      ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2 target.continuous_eval -
          target.targetL2StarProjection
            (residualL2 (decodeInitialization z).1 (decodeInitialization z).2
              target.continuous_eval)‖ ≤
        projectionError * ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval‖)
    (q rho nmu : ℝ)
    (hq : q =
      (d / ((1 + (δ + τ)) ^ 2 * (1 + target.centeredTargetL2Energy) *
          max 1 target.centeredTargetL2Energy) -
          (2 * (δ + τ) + (δ + τ) ^ 2)) * (1 - projectionError) ^ 2 -
        2 * projectionError -
        2 * ((r : ℝ) * W *
          (2 * (n : ℝ) * |etaKick| * ((n : ℝ) * A * W) *
            (B + (n : ℝ) * A + target.coefficientSum))))
    (hrho : 0 < rho) (hmargin : 0 ≤ q - 2 * rho)
    (hscale : nmu * (1 + rho) ^ 2 = 2 * (n : ℝ) * (q - 2 * rho))
    (hsmall :
      (1 + rho) *
          ((n : ℝ) * A * ((r : ℝ) * W *
            (2 * (n : ℝ) * |etaKick| * ((n : ℝ) * A * W) *
              (B + (n : ℝ) * A + target.coefficientSum))) +
            ((n : ℝ) + 1) * |etaKick| *
              (B + (n : ℝ) * A + target.coefficientSum)) ≤
        rho * Real.sqrt (2 * epsilon)) :
    initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤ epsilon ∨
      nmu * initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤
        initializedMMNNPostEntryGradientSq target etaKick etaInfinity z 0 := by
  exact target.fullEntryEvent_initializedMMNNPostEntry_capture_or_pl_of_targetProjectionResidual_det
    B A W H hB hA hW etaKick etaInfinity z hz hn
    (fullEntryDirectTaylorExplicitTailLogDegree n r W H δ)
    (fullEntryEvent_opNorm_sourceInitialAmplitudeDirectTaylorEuclideanError_le_of_logDegree
      B A W H δ hn hH hW z hz hδ
    ) hτ hd hdet epsilon hepsilon
    projectionError hprojectionError_nonneg hprojectionError hcoefficient hresidual
    q rho nmu hq hrho hmargin hscale hsmall

/-- The same logarithmic-degree entry alternative with the auxiliary determinant
lower-bound parameter specialized to the literal high-target Gram determinant.
This removes no margin condition: positivity of the Gram supplies the formal
nonnegativity premise, while the displayed coefficient and `q` hypotheses still
carry the quantitative analytic calibration. -/
theorem fullEntryEvent_initializedMMNNPostEntry_capture_or_pl_of_targetProjectionResidual_selfDet_logDegree
    (target : RealTrigPolynomial) {n r : ℕ} (B A W H : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (etaKick etaInfinity : ℝ) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (hn : n ≠ 0) {δ τ : ℝ} (hδ : 0 < δ)
    (hτ : 0 < τ)
    (epsilon : ℝ) (hepsilon : 0 ≤ epsilon)
    (projectionError : ℝ) (hprojectionError_nonneg : 0 ≤ projectionError)
    (hprojectionError : projectionError < 1)
    (hcoefficient : 0 ≤
      (target.directTaylorHighTargetGram (nonAmplitudeEnvironmentTuple n r z)
        (fullEntryDirectTaylorExplicitTailLogDegree n r W H δ) τ).det /
          ((1 + (δ + τ)) ^ 2 * (1 + target.centeredTargetL2Energy) *
            max 1 target.centeredTargetL2Energy) -
        (2 * (δ + τ) + (δ + τ) ^ 2))
    (hresidual :
      ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2 target.continuous_eval -
          target.targetL2StarProjection
            (residualL2 (decodeInitialization z).1 (decodeInitialization z).2
              target.continuous_eval)‖ ≤
        projectionError * ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval‖)
    (q rho nmu : ℝ)
    (hq : q =
      ((target.directTaylorHighTargetGram (nonAmplitudeEnvironmentTuple n r z)
        (fullEntryDirectTaylorExplicitTailLogDegree n r W H δ) τ).det /
          ((1 + (δ + τ)) ^ 2 * (1 + target.centeredTargetL2Energy) *
            max 1 target.centeredTargetL2Energy) -
          (2 * (δ + τ) + (δ + τ) ^ 2)) * (1 - projectionError) ^ 2 -
        2 * projectionError -
        2 * ((r : ℝ) * W *
          (2 * (n : ℝ) * |etaKick| * ((n : ℝ) * A * W) *
            (B + (n : ℝ) * A + target.coefficientSum))))
    (hrho : 0 < rho) (hmargin : 0 ≤ q - 2 * rho)
    (hscale : nmu * (1 + rho) ^ 2 = 2 * (n : ℝ) * (q - 2 * rho))
    (hsmall :
      (1 + rho) *
          ((n : ℝ) * A * ((r : ℝ) * W *
            (2 * (n : ℝ) * |etaKick| * ((n : ℝ) * A * W) *
              (B + (n : ℝ) * A + target.coefficientSum))) +
            ((n : ℝ) + 1) * |etaKick| *
              (B + (n : ℝ) * A + target.coefficientSum)) ≤
        rho * Real.sqrt (2 * epsilon)) :
    initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤ epsilon ∨
      nmu * initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤
        initializedMMNNPostEntryGradientSq target etaKick etaInfinity z 0 := by
  exact target.fullEntryEvent_initializedMMNNPostEntry_capture_or_pl_of_targetProjectionResidual_logDegree
    B A W H hB hA hW hH etaKick etaInfinity z hz hn
    (d := (target.directTaylorHighTargetGram (nonAmplitudeEnvironmentTuple n r z)
      (fullEntryDirectTaylorExplicitTailLogDegree n r W H δ) τ).det)
    hδ hτ
    (target.directTaylorHighTargetGram_posSemidef (nonAmplitudeEnvironmentTuple n r z)
      (fullEntryDirectTaylorExplicitTailLogDegree n r W H δ) τ).det_nonneg le_rfl
    epsilon hepsilon projectionError hprojectionError_nonneg hprojectionError hcoefficient hresidual
    q rho nmu hq hrho hmargin hscale hsmall

end RealTrigPolynomial

end

end MMNNTrain
