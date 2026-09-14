import MMNNTrain.InitializationFirstKickLocalCovarianceEnergy
import MMNNTrain.InitializationFirstKickRelativePL
import MMNNTrain.TargetDirectTaylorCompressionResidual

/-!
The literal first-kick gradient-energy transfer for the uncut direct-Taylor
target Gram.  It reuses the general covariance transport and therefore adds
no new trajectory hypothesis beyond the raw determinant/trace certificate.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- On full entry, a raw direct-Taylor determinant/trace certificate and a
relative target-projection bound give the gradient-energy lower form after
the literal first simultaneous population-gradient update. -/
theorem fullEntryEvent_trainableNormSq_populationGradientStep_lower_ofRawTaylorDet
    (target : RealTrigPolynomial) {n r : ℕ} (B A W H : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (eta : ℝ) (hn : n ≠ 0) (M : ℕ) {delta d T : ℝ}
    (hdelta : ‖sourceInitialAmplitudeDirectTaylorEuclideanError
      (nonAmplitudeEnvironmentTuple n r z) M‖ ≤ delta)
    (hd : 0 ≤ d)
    (hdet : d ≤
      (target.directTaylorCompressionTargetGram (nonAmplitudeEnvironmentTuple n r z) M).det)
    (htrace : target.directTaylorCompressionTargetGram
        (nonAmplitudeEnvironmentTuple n r z) M 0 0 +
      target.directTaylorCompressionTargetGram
        (nonAmplitudeEnvironmentTuple n r z) M 1 1 ≤ T)
    (hT : 0 < T) (epsilon : ℝ) (hepsilon_nonneg : 0 ≤ epsilon)
    (hepsilon : epsilon < 1)
    (hcoefficient : 0 ≤
      d / (T * max 1 target.centeredTargetL2Energy) - (2 * delta + delta ^ 2))
    (hresidual :
      ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2 target.continuous_eval -
          target.targetL2StarProjection
            (residualL2 (decodeInitialization z).1 (decodeInitialization z).2
              target.continuous_eval)‖ ≤
        epsilon * ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval‖) :
    (n : ℝ) *
      (((d / (T * max 1 target.centeredTargetL2Energy) -
          (2 * delta + delta ^ 2)) * (1 - epsilon) ^ 2 - 2 * epsilon -
          2 * ((r : ℝ) * W *
            (2 * (n : ℝ) * |eta| * ((n : ℝ) * A * W) *
              (B + (n : ℝ) * A + target.coefficientSum)))) *
          ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
            target.continuous_eval‖ ^ 2 -
        2 * ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval‖ *
          ((n : ℝ) * A * ((r : ℝ) * W *
            (2 * (n : ℝ) * |eta| * ((n : ℝ) * A * W) *
              (B + (n : ℝ) * A + target.coefficientSum))) +
            ((n : ℝ) + 1) * |eta| *
              (B + (n : ℝ) * A + target.coefficientSum))) ≤
      trainableNormSq
        (populationGradient (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
            eta)
          target.eval) := by
  let c : ℝ := d / (T * max 1 target.centeredTargetL2Energy) -
    (2 * delta + delta ^ 2)
  let kappa : ℝ := c * (1 - epsilon) ^ 2 - 2 * epsilon
  have hcov :=
    target.normalizedOutputCovariance_lower_of_targetProjection_relativeResidual_ofRawTaylorDet
    hn z M hdelta hd hdet htrace hT
    (residualL2 (decodeInitialization z).1 (decodeInitialization z).2 target.continuous_eval)
    epsilon hepsilon_nonneg hepsilon hcoefficient hresidual
  have hraw : kappa * ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
      target.continuous_eval‖ ^ 2 ≤
      inner ℝ
        (normalizedOutputFeatureCovariance (decodeInitialization z).1
          (decodeInitialization z).2
          (residualL2 (decodeInitialization z).1 (decodeInitialization z).2
            target.continuous_eval))
        (residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval) := by
    calc
      kappa * ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval‖ ^ 2 =
          c * (1 - epsilon) ^ 2 * ‖residualL2 (decodeInitialization z).1
            (decodeInitialization z).2 target.continuous_eval‖ ^ 2 -
            2 * epsilon * ‖residualL2 (decodeInitialization z).1
              (decodeInitialization z).2 target.continuous_eval‖ ^ 2 := by
        dsimp only [kappa]
        ring
      _ ≤ _ := by simpa only [c] using hcov
  simpa only [kappa] using
    fullEntryEvent_trainableNormSq_populationGradientStep_lower_of_rawResidualCovariance
      B A W H hB hA hW z hz target eta hn kappa hraw

/-- The determinant-only raw first-kick energy estimate transfers to a
post-kick loss-level PL inequality under the existing relative-movement
condition. -/
theorem fullEntryEvent_populationGradientStep_pl_ofRawTaylorDet_error
    (target : RealTrigPolynomial) {n r : ℕ} (B A W H : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (eta : ℝ) (hn : n ≠ 0) (M : ℕ) {delta d : ℝ}
    (hdelta : ‖sourceInitialAmplitudeDirectTaylorEuclideanError
      (nonAmplitudeEnvironmentTuple n r z) M‖ ≤ delta)
    (hd : 0 ≤ d)
    (hdet : d ≤
      (target.directTaylorCompressionTargetGram (nonAmplitudeEnvironmentTuple n r z) M).det)
    (epsilon : ℝ) (hepsilon_nonneg : 0 ≤ epsilon) (hepsilon : epsilon < 1)
    (hcoefficient : 0 ≤
      d / ((1 + delta) ^ 2 * (1 + target.centeredTargetL2Energy) *
        max 1 target.centeredTargetL2Energy) - (2 * delta + delta ^ 2))
    (hresidual :
      ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2 target.continuous_eval -
          target.targetL2StarProjection
            (residualL2 (decodeInitialization z).1 (decodeInitialization z).2
              target.continuous_eval)‖ ≤
        epsilon * ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval‖)
    (q rho : ℝ)
    (hq : q =
      (d / ((1 + delta) ^ 2 * (1 + target.centeredTargetL2Energy) *
        max 1 target.centeredTargetL2Energy) - (2 * delta + delta ^ 2)) *
          (1 - epsilon) ^ 2 - 2 * epsilon -
        2 * ((r : ℝ) * W *
          (2 * (n : ℝ) * |eta| * ((n : ℝ) * A * W) *
            (B + (n : ℝ) * A + target.coefficientSum))))
    (hrho : 0 ≤ rho) (hmargin : 0 ≤ q - 2 * rho)
    (hrelative :
      (n : ℝ) * A * ((r : ℝ) * W *
        (2 * (n : ℝ) * |eta| * ((n : ℝ) * A * W) *
          (B + (n : ℝ) * A + target.coefficientSum))) +
        ((n : ℝ) + 1) * |eta| *
          (B + (n : ℝ) * A + target.coefficientSum) ≤
        rho * ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval‖) :
    (n : ℝ) * (q - 2 * rho) *
        (2 * populationLoss (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
            eta)
          target.eval) ≤
      (1 + rho) ^ 2 *
        trainableNormSq
          (populationGradient (decodeInitialization z).1
            (simultaneousStep (decodeInitialization z).2
              (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
              eta)
            target.eval) := by
  apply fullEntryEvent_populationGradientStep_pl_of_relative_residual_energy
    B A W H hB hA hW z hz target eta hn q rho hrho hmargin
  rw [hq]
  have hdelta_nonneg : 0 ≤ delta := (norm_nonneg _).trans hdelta
  have htrace : target.directTaylorCompressionTargetGram
      (nonAmplitudeEnvironmentTuple n r z) M 0 0 +
      target.directTaylorCompressionTargetGram
        (nonAmplitudeEnvironmentTuple n r z) M 1 1 ≤
      (1 + delta) ^ 2 * (1 + target.centeredTargetL2Energy) :=
    target.directTaylorCompressionTargetGram_trace_le_of_error hn
      (nonAmplitudeEnvironmentTuple n r z) M hdelta
  have hT : 0 < (1 + delta) ^ 2 * (1 + target.centeredTargetL2Energy) := by
    have hsum_pos : 0 < 1 + delta := by linarith
    have henergy_nonneg : 0 ≤ target.centeredTargetL2Energy :=
      target.centeredTargetL2Energy_nonneg
    positivity
  exact target.fullEntryEvent_trainableNormSq_populationGradientStep_lower_ofRawTaylorDet
    B A W H hB hA hW z hz eta hn M hdelta hd hdet htrace hT epsilon hepsilon_nonneg hepsilon
      hcoefficient hresidual
  exact hrelative

end RealTrigPolynomial

end

end MMNNTrain
