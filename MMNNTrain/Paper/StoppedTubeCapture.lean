import MMNNTrain.InitializationStoppedRegionCertificateAssembly
import MMNNTrain.InitializationPaperStoppedRadiusBudget
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# TeX target: `lem: decay iii`

The stopped-region certificate builder previously required the manuscript's
finite-horizon radius budget as a separate premise. This owner derives that
budget from the displayed stopped radius, the selected step-size condition,
and the entry-energy cap, then builds the certificate used by the capture
argument.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The manuscript stopped radius discharges the finite-horizon path budget
on the full-entry event, so the candidate-tube certificate needs no separate
radius-budget hypothesis. -/
def initializedMMNNStoppedRegionCertificate_of_fullEntryPaperTubeInputs
    (target : RealTrigPolynomial) {n r : ℕ}
    (B A W H etaKick etaInfinity E nmu epsilon : ℝ) (failure : ENNReal)
    (hgood_probability : 1 - failure ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (fullEntryEvent n r B A W H))
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hInfinity : 0 < etaInfinity) (hKick : etaInfinity < etaKick)
    (hE : 0 < E) (hepsilon : 0 < epsilon) (hEpsilonE : epsilon < E)
    (hnmu : 0 < nmu) (hrate : etaInfinity * nmu / 2 ≤ 1)
    (hstep : etaInfinity * nmu ≤ 1 / 4)
    (hentry_upper : ∀ z ∈ fullEntryEvent n r B A W H,
      initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤ E)
    (hentry : ∀ z ∈ fullEntryEvent n r B A W H,
      initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤ epsilon ∨
        nmu * initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤
          initializedMMNNPostEntryGradientSq target etaKick etaInfinity z 0)
    (hmargin : ∀ z ∈ fullEntryEvent n r B A W H,
      4 * etaInfinity ^ 2 *
        (2 * stoppedBallTangentKernelDiagonalEnvelope (decodeInitialization z).1
          ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory 0)
          (paperStoppedRadius E epsilon nmu) * E) ≤
        (paperStoppedRadius E epsilon nmu / 10) ^ 2)
    (hstable : ∀ z ∈ fullEntryEvent n r B A W H,
      ∀ t < initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z,
        learningRate etaKick etaInfinity (t + 1) *
          populationLossLineUniformCurvatureQuadraticConstant n
            (B + (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) +
              paperStoppedRadius E epsilon nmu) +
              (n : ℝ) *
                (A + (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) +
                  paperStoppedRadius E epsilon nmu)) + target.coefficientSum)
            (A + (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) +
              paperStoppedRadius E epsilon nmu))
            ((r : ℝ) * W ^ 2) ≤ 1)
    (hpl : ∀ z ∈ fullEntryEvent n r B A W H,
      ProductTangentKernelEnergyLowerOnTrainableBall (decodeInitialization z).1
        ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory 0)
        target.eval (3 * paperStoppedRadius E epsilon nmu / 4) nmu) :
    InitializedMMNNStoppedRegionCertificate (n := n) (r := r)
      target etaKick etaInfinity nmu epsilon := by
  have hlogTwo : (1 / 2 : ℝ) < Real.log 2 := by
    have h := Real.log_two_gt_d9
    norm_num at h ⊢
    linarith
  have hratio : 2 < 2 * E / epsilon := by
    apply (lt_div_iff₀ hepsilon).2
    nlinarith
  have hlog : (1 / 2 : ℝ) ≤ Real.log (2 * E / epsilon) := by
    exact hlogTwo.le.trans (Real.log_lt_log (by norm_num) hratio).le
  have hbudget : ∀ z ∈ fullEntryEvent n r B A W H,
      4 * E * etaInfinity *
        initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z ≤
          (3 * paperStoppedRadius E epsilon nmu / 4) ^ 2 := by
    intro z hz
    exact initializedMMNNPaperHorizon_budget_of_nonneg_entry_le_and_paperStoppedRadius
      target etaKick etaInfinity E nmu epsilon z
      ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryLossTrace_nonneg 0)
      (hentry_upper z hz) hE hepsilon hInfinity hnmu hstep hlog
  exact initializedMMNNStoppedRegionCertificate_of_fullEntryManuscriptBudget
    target B A W H etaKick etaInfinity E (paperStoppedRadius E epsilon nmu) nmu epsilon
    failure hgood_probability hB hA hW hInfinity hKick hnmu hrate hepsilon
    (paperStoppedRadius_nonneg E epsilon nmu) hentry_upper hbudget hentry hmargin hstable hpl

end

end MMNNTrain
