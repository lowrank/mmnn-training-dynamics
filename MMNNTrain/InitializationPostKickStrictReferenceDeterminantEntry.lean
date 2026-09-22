import MMNNTrain.InitializationPostKickStrictReferenceDeterminantTargetResidual
import MMNNTrain.InitializedMainTheorem

/-!
The synchronized strict-reference first-kick certificate, translated to the
literal time-zero entry condition of the initialized post-entry run.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- The covariance margin supplied by the synchronized strict-reference and
initialized-determinant event after the two first-kick transport losses. -/
def initializationPostKickReferenceDeterminantMargin
    (target : RealTrigPolynomial) (n r : ℕ)
    (B W fullRadius complementRadius expansion d : ℝ) : ℝ :=
  d / ((1 + target.centeredTargetL2Energy) * max 1 target.centeredTargetL2Energy) -
    2 * ((r : ℝ) * W * (Real.sqrt (r : ℝ) * |expansion| *
      (2 * (fullRadius + complementRadius) *
        (B + target.coefficientSum + (fullRadius + complementRadius))))) -
    2 * ((r : ℝ) * W * (Real.sqrt (r : ℝ) * |expansion| *
      (2 * complementRadius *
        (B + target.coefficientSum + 2 * (fullRadius + complementRadius) +
          complementRadius))))

/-- The literal residual at the iterate reached by the first kick. -/
def initializationPostKickResidual
    (target : RealTrigPolynomial) (n r : ℕ) (expansion : ℝ)
    (z : InitializationCoordinate n r → ℝ) :
    Lp ℝ 2 normalizedIntervalMeasure :=
  residualL2 (decodeInitialization z).1
    (simultaneousStep (decodeInitialization z).2
      (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
      (etaKick n r expansion))
    target.continuous_eval

/-- The target projection defect required to turn a target-subspace covariance
margin into a population-gradient PL inequality at first-kick entry. -/
def HasInitializationPostKickRelativeTargetResidual
    (target : RealTrigPolynomial) (n r : ℕ) (expansion epsilon : ℝ)
    (z : InitializationCoordinate n r → ℝ) : Prop :=
  ‖initializationPostKickResidual target n r expansion z -
      target.targetL2StarProjection
        (initializationPostKickResidual target n r expansion z)‖ ≤
    epsilon * ‖initializationPostKickResidual target n r expansion z‖

/-- The deterministic strict-reference first-kick PL inequality is exactly the
time-zero entry alternative of the initialized post-entry experiment. -/
theorem initializedMMNNPostEntry_pl_zero_of_referenceDetGoodEvent_relativeResidual
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0)
    (B A W H tau expansion fullRadius complementRadius : ℝ) {d : ℝ} (hd : 0 ≤ d)
    (hW : 0 ≤ W)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostKickStrictReferenceDeterminantGoodEvent target n r M
      B A W H tau fullRadius complementRadius d)
    (hhighFull : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2‖ ≤
        fullRadius + complementRadius)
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
  let coefficient := (n : ℝ) *
    (2 * ((initializationPostKickReferenceDeterminantMargin
      target n r B W fullRadius complementRadius expansion d) * (1 - epsilon) ^ 2 -
      2 * epsilon))
  let run := initializedPopulationGradientRun target (etaKick n r expansion) etaInfinity z
  have hfirst :=
    initializationPostKick_populationGradientStep_pl_of_referenceDetGoodEvent_relativeResidual
      target hn B A W H tau expansion fullRadius complementRadius hd hW hz hhighFull epsilon
      hepsilon_nonneg hepsilon
      (by
        simpa only [initializationPostKickReferenceDeterminantMargin] using hmargin_nonneg)
      (by
        simpa only [HasInitializationPostKickRelativeTargetResidual,
          initializationPostKickResidual] using hresidual)
  have hloss0 : run.postEntryLossTrace 0 =
      populationLoss (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
          (etaKick n r expansion)) target.eval := by
    simp [run, initializedPopulationGradientRun, exactPopulationGradientRun,
      concreteScheduledMMNNRun, ScheduledMMNNRun.postEntryLossTrace,
      ScheduledMMNNRun.postEntryTrajectory, ScheduledMMNNRun.lossTrace,
      populationLossTrace, populationGradientTrajectory, learningRate_zero, Nat.zero_add]
  have hgradient0 : trainableNormSq (run.parameterGradient (run.postEntryTrajectory 0)) =
      trainableNormSq
        (populationGradient (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
            (etaKick n r expansion)) target.eval) := by
    simp [run, initializedPopulationGradientRun, exactPopulationGradientRun,
      concreteScheduledMMNNRun, ScheduledMMNNRun.postEntryTrajectory,
      populationGradientTrajectory, learningRate_zero, Nat.zero_add]
  have hfirstRun : coefficient * run.postEntryLossTrace 0 ≤
      trainableNormSq (run.parameterGradient (run.postEntryTrajectory 0)) := by
    rw [hloss0, hgradient0]
    simpa [coefficient, initializationPostKickReferenceDeterminantMargin] using hfirst
  have hloss_nonneg : 0 ≤ run.postEntryLossTrace 0 := run.postEntryLossTrace_nonneg 0
  have hscale : nmu * run.postEntryLossTrace 0 ≤ coefficient * run.postEntryLossTrace 0 := by
    apply mul_le_mul_of_nonneg_right
    · simpa only [coefficient] using hnmu
    · exact hloss_nonneg
  simpa only [run, initializedMMNNPostEntryLoss, initializedMMNNPostEntryGradientSq] using
    hscale.trans hfirstRun

/-- A strictly positive common-event margin supplies its natural width-scaled
entry PL constant without a separate scalar choice. -/
theorem initializedMMNNPostEntry_pl_zero_of_referenceDetGoodEvent_relativeResidual_of_margin_pos
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0)
    (B A W H tau expansion fullRadius complementRadius : ℝ) {d : ℝ} (hd : 0 ≤ d)
    (hW : 0 ≤ W)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostKickStrictReferenceDeterminantGoodEvent target n r M
      B A W H tau fullRadius complementRadius d)
    (hhighFull : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2‖ ≤
        fullRadius + complementRadius)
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
  apply initializedMMNNPostEntry_pl_zero_of_referenceDetGoodEvent_relativeResidual
    target hn B A W H tau expansion fullRadius complementRadius hd hW hz hhighFull epsilon
    ((n : ℝ) *
      (2 * ((initializationPostKickReferenceDeterminantMargin
        target n r B W fullRadius complementRadius expansion d) * (1 - epsilon) ^ 2 -
        2 * epsilon))) etaInfinity
    hepsilon_nonneg hepsilon hmargin.le (by rfl) hresidual

/-- A sufficiently small positive first-kick expansion makes the displayed
determinant margin strictly positive.  This is a purely scalar choice: the
positive reference term is fixed at expansion zero and the two transport
losses are linear in `|expansion|`. -/
theorem exists_pos_expansion_initializationPostKickReferenceDeterminantMargin_pos
    (target : RealTrigPolynomial) {n r : ℕ} (hr : 0 < r)
    {B W fullRadius complementRadius d : ℝ}
    (hB : 0 ≤ B) (hW : 0 ≤ W) (hfullRadius : 0 ≤ fullRadius)
    (hcomplementRadius : 0 ≤ complementRadius) (hd : 0 < d)
    (henergy : 0 < target.centeredTargetL2Energy) :
    ∃ expansion : ℝ, 0 < expansion ∧
      0 < initializationPostKickReferenceDeterminantMargin target n r B W
        fullRadius complementRadius expansion d := by
  let E : ℝ := target.centeredTargetL2Energy
  let C : ℝ := (1 + E) * max 1 E
  let P : ℝ := 2 * ((r : ℝ) * W * (Real.sqrt (r : ℝ) *
    (2 * (fullRadius + complementRadius) *
      (B + target.coefficientSum + (fullRadius + complementRadius)))))
  let Q : ℝ := 2 * ((r : ℝ) * W * (Real.sqrt (r : ℝ) *
    (2 * complementRadius *
      (B + target.coefficientSum + 2 * (fullRadius + complementRadius) +
        complementRadius))))
  let K : ℝ := P + Q + 1
  have hE : 0 ≤ E := by
    dsimp only [E]
    exact henergy.le
  have hC : 0 < C := by
    dsimp only [C]
    exact mul_pos (by linarith) (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
  have hr' : 0 ≤ (r : ℝ) := by exact_mod_cast (Nat.zero_le r)
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast hr
  have hcoeff : 0 ≤ target.coefficientSum := target.coefficientSum_nonneg
  have hP : 0 ≤ P := by
    dsimp only [P]
    positivity
  have hQ : 0 ≤ Q := by
    dsimp only [Q]
    positivity
  have hK : 0 < K := by
    dsimp only [K]
    nlinarith
  let expansion : ℝ := d / (2 * C * K)
  have hexpansion : 0 < expansion := by
    dsimp only [expansion]
    exact div_pos hd (mul_pos (mul_pos (by norm_num) hC) hK)
  refine ⟨expansion, hexpansion, ?_⟩
  have hmargin : d / C - P * expansion - Q * expansion > 0 := by
    have hPQ : P + Q < 2 * K := by
      dsimp only [K]
      nlinarith
    dsimp only [expansion]
    field_simp [ne_of_gt hC, ne_of_gt hK]
    nlinarith
  rw [initializationPostKickReferenceDeterminantMargin]
  rw [abs_of_pos hexpansion]
  have heq : d / C - P * expansion - Q * expansion =
      d / ((1 + target.centeredTargetL2Energy) *
        max 1 target.centeredTargetL2Energy) -
        2 * ((r : ℝ) * W * (Real.sqrt (r : ℝ) * expansion *
          (2 * (fullRadius + complementRadius) *
            (B + target.coefficientSum + (fullRadius + complementRadius))))) -
        2 * ((r : ℝ) * W * (Real.sqrt (r : ℝ) * expansion *
          (2 * complementRadius *
            (B + target.coefficientSum + 2 * (fullRadius + complementRadius) +
              complementRadius)))) := by
    dsimp only [C, E, P, Q]
    ring
  rw [← heq]
  exact hmargin

end RealTrigPolynomial

end

end MMNNTrain
