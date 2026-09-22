import MMNNTrain.InitializationPostKickStrictReferenceHilbertGoodEvent
import MMNNTrain.InitializationPostKickStrictReferenceDeterminantGoodEvent
import MMNNTrain.InitializationPostKickStrictReferenceDeterminantEntry

/-!
The target-determinant event synchronized with the augmented strict-reference
source shell.  The determinant theorem already supplies the finite target
margin; this module only removes its redundant high-field premise using the
full-source and strict-complement exclusions.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- The strict-reference Hilbert shell carrying the initialized target-Gram
determinant lower bound. -/
def initializationPostKickStrictReferenceHilbertDeterminantGoodEvent
    (target : RealTrigPolynomial) (n r M : ℕ)
    (B A W H tau fullRadius complementRadius d : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  initializationPostKickStrictReferenceHilbertGoodEvent n r M B A W H tau
    fullRadius complementRadius ∩
      initializationOuterFeatureMatrixFiberTargetBasisTestReferenceDetLowerEvent
        target n r d

/-- On the synchronized Hilbert/determinant event, the target-subspace
covariance lower form is inherited from the existing determinant transport.
The high-field hypothesis is discharged by the two source-tail exclusions in
the augmented shell. -/
theorem initializationPostKickCovariance_lower_on_target_of_hilbertReferenceDetGoodEvent
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0)
    (B A W H tau expansion fullRadius complementRadius : ℝ) {d : ℝ} (hd : 0 ≤ d)
    (hW : 0 ≤ W)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostKickStrictReferenceHilbertDeterminantGoodEvent
      target n r M B A W H tau fullRadius complementRadius d)
    (f : Lp ℝ 2 normalizedIntervalMeasure) (hf : f ∈ target.targetL2Subspace) :
    (d / ((1 + target.centeredTargetL2Energy) * max 1 target.centeredTargetL2Energy) -
        2 * ((r : ℝ) * W * (Real.sqrt (r : ℝ) * |expansion| *
          (2 * (fullRadius + complementRadius) *
            (B + target.coefficientSum + (fullRadius + complementRadius))))) -
        2 * ((r : ℝ) * W * (Real.sqrt (r : ℝ) * |expansion| *
          (2 * complementRadius *
            (B + target.coefficientSum + 2 * (fullRadius + complementRadius) +
              complementRadius))))) * ‖f‖ ^ 2 ≤
      inner ℝ (initializationPostFirstKickOutputFeatureCovariance target
        (etaKick n r expansion) z f) f := by
  have hparts := mem_initializationPostKickStrictReferenceHilbertGoodEvent
    B A W H tau fullRadius complementRadius hz.1
  have hhighFull :
      ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2‖ ≤
        fullRadius + complementRadius :=
    (norm_sourceInitialAmplitude_actualStrictHigh_lt_add_of_not_tails
      tau fullRadius complementRadius z hparts.2.2.1 hparts.2.2.2).le
  apply target.initializationPostKickCovariance_lower_on_target_of_referenceDetGoodEvent
    (M := M) hn B A W H tau expansion fullRadius complementRadius hd hW
    (⟨hz.1.1, hz.2⟩ :
      z ∈ initializationPostKickStrictReferenceDeterminantGoodEvent target n r M
        B A W H tau fullRadius complementRadius d)
    hhighFull f hf

/-- The Hilbert-augmented determinant event loses only the two supplied
source-shell and determinant failure charges. -/
theorem measureReal_initializationPostKickStrictReferenceHilbertDeterminantGoodEvent_lower
    (target : RealTrigPolynomial)
    (B A W H tau fullRadius complementRadius d : ℝ)
    {sourceFailure determinantFailure : ℝ}
    (hsource : 1 - sourceFailure ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostKickStrictReferenceHilbertGoodEvent n r M B A W H tau
          fullRadius complementRadius))
    (hdet : (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      (initializationOuterFeatureMatrixFiberTargetBasisTestReferenceDetLowerEvent
        target n r d)ᶜ ≤ determinantFailure) :
    1 - (sourceFailure + determinantFailure) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostKickStrictReferenceHilbertDeterminantGoodEvent target n r M
          B A W H tau fullRadius complementRadius d) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let shell := initializationPostKickStrictReferenceHilbertGoodEvent n r M B A W H tau
    fullRadius complementRadius
  let det := initializationOuterFeatureMatrixFiberTargetBasisTestReferenceDetLowerEvent
    target n r d
  have hinter : (1 - sourceFailure) - determinantFailure ≤ μ.real (shell ∩ det) := by
    simpa only [compl_compl] using
      (measureReal_inter_compl_lower_of_measure_le μ shell detᶜ
        (by simpa only [μ, shell] using hsource)
        (by simpa only [μ, det] using hdet))
  calc
    1 - (sourceFailure + determinantFailure) =
        (1 - sourceFailure) - determinantFailure := by ring
    _ ≤ μ.real (shell ∩ det) := hinter
    _ = (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostKickStrictReferenceHilbertDeterminantGoodEvent target n r M
          B A W H tau fullRadius complementRadius d) := by rfl

/-- The Hilbert-augmented determinant event supplies the high-field premise of
the checked first-kick PL certificate automatically. -/
theorem initializedMMNNPostEntry_pl_zero_of_hilbertReferenceDetGoodEvent_relativeResidual
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0)
    (B A W H tau expansion fullRadius complementRadius : ℝ) {d : ℝ} (hd : 0 ≤ d)
    (hW : 0 ≤ W)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostKickStrictReferenceHilbertDeterminantGoodEvent target n r M
      B A W H tau fullRadius complementRadius d)
    (epsilon nmu etaInfinity : ℝ) (hepsilon_nonneg : 0 ≤ epsilon) (hepsilon : epsilon < 1)
    (hmargin_nonneg : 0 ≤ initializationPostKickReferenceDeterminantMargin
      target n r B W fullRadius complementRadius expansion d)
    (hnmu : nmu ≤ (n : ℝ) *
      (2 * ((initializationPostKickReferenceDeterminantMargin
        target n r B W fullRadius complementRadius expansion d) * (1 - epsilon) ^ 2 -
        2 * epsilon)))
    (hresidual : HasInitializationPostKickRelativeTargetResidual
      target n r expansion epsilon z) :
    nmu * initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z 0 ≤
      initializedMMNNPostEntryGradientSq target (etaKick n r expansion) etaInfinity z 0 := by
  have hparts := mem_initializationPostKickStrictReferenceHilbertGoodEvent
    B A W H tau fullRadius complementRadius hz.1
  have hhighFull :
      ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2‖ ≤
        fullRadius + complementRadius :=
    (norm_sourceInitialAmplitude_actualStrictHigh_lt_add_of_not_tails
      tau fullRadius complementRadius z hparts.2.2.1 hparts.2.2.2).le
  exact initializedMMNNPostEntry_pl_zero_of_referenceDetGoodEvent_relativeResidual
    target hn B A W H tau expansion fullRadius complementRadius hd hW
    (⟨hz.1.1, hz.2⟩ :
      z ∈ initializationPostKickStrictReferenceDeterminantGoodEvent target n r M
        B A W H tau fullRadius complementRadius d)
    hhighFull epsilon nmu etaInfinity hepsilon_nonneg hepsilon hmargin_nonneg hnmu hresidual

/-- Positive-margin specialization of the preceding Hilbert-augmented PL
certificate. -/
theorem initializedMMNNPostEntry_pl_zero_of_hilbertReferenceDetGoodEvent_relativeResidual_of_margin_pos
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0)
    (B A W H tau expansion fullRadius complementRadius : ℝ) {d : ℝ} (hd : 0 ≤ d)
    (hW : 0 ≤ W)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostKickStrictReferenceHilbertDeterminantGoodEvent target n r M
      B A W H tau fullRadius complementRadius d)
    (epsilon etaInfinity : ℝ) (hepsilon_nonneg : 0 ≤ epsilon) (hepsilon : epsilon < 1)
    (hmargin : 0 < initializationPostKickReferenceDeterminantMargin
      target n r B W fullRadius complementRadius expansion d)
    (hresidual : HasInitializationPostKickRelativeTargetResidual
      target n r expansion epsilon z) :
    ((n : ℝ) *
      (2 * ((initializationPostKickReferenceDeterminantMargin
        target n r B W fullRadius complementRadius expansion d) * (1 - epsilon) ^ 2 -
        2 * epsilon))) *
        initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z 0 ≤
      initializedMMNNPostEntryGradientSq target (etaKick n r expansion) etaInfinity z 0 := by
  apply initializedMMNNPostEntry_pl_zero_of_hilbertReferenceDetGoodEvent_relativeResidual
    target hn B A W H tau expansion fullRadius complementRadius hd hW hz epsilon
    ((n : ℝ) *
      (2 * ((initializationPostKickReferenceDeterminantMargin
        target n r B W fullRadius complementRadius expansion d) * (1 - epsilon) ^ 2 -
        2 * epsilon))) etaInfinity hepsilon_nonneg hepsilon hmargin.le (by rfl) hresidual

end RealTrigPolynomial

end

end MMNNTrain
