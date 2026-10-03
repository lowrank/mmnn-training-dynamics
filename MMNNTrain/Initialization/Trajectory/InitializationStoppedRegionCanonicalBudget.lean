import MMNNTrain.Initialization.Trajectory.InitializationStoppedRegionFullEntryProbability
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryManuscriptBudgetMargin
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryManuscriptBudgetSchedule
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryPostEntryEnergy

/-!
Canonical scalar assembly for the initialized stopped-region certificate.

The first-kick estimate, width calibration, and twice-limit curvature
condition discharge respectively the entry-energy, actual tangent-margin, and
time-indexed stability fields.  The horizon budget and the product-tangent PL
field remain explicit because they are the genuine moving-feature obligations.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- Full entry plus the canonical scalar manuscript-budget data gives the
stopped-region certificate with its Gaussian coordinate failure charge. -/
def initializedMMNNStoppedRegionCertificate_of_fullEntryCanonicalBudget
    (target : RealTrigPolynomial) {n r : ℕ}
    (B A W H etaKick etaInfinity rho nmu epsilon : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hInfinity : 0 < etaInfinity) (hKick : etaInfinity < etaKick)
    (hnmu : 0 < nmu) (hrate : etaInfinity * nmu / 2 ≤ 1) (hepsilon : 0 < epsilon)
    (hrho : 0 ≤ rho)
    (hfirstKick : etaKick * fullEntryCandidateCurvatureCap target n r B A W etaKick ≤ 1)
    (hbudget : ∀ z ∈ fullEntryEvent n r B A W H,
      4 * fullEntryPostEntryEnergyCap target n B A * etaInfinity *
          initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z ≤
        (3 * rho / 4) ^ 2)
    (hwidth : ∀ z ∈ fullEntryEvent n r B A W H,
      225 * etaInfinity * fullEntryPostEntryTangentDiagonalCap target n r B A W etaKick rho ≤
        2 * initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z)
    (hentry : ∀ z ∈ fullEntryEvent n r B A W H,
      initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤ epsilon ∨
        nmu * initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤
          initializedMMNNPostEntryGradientSq target etaKick etaInfinity z 0)
    (hstable : 2 * etaInfinity *
      populationLossLineUniformCurvatureQuadraticConstant n
        (B + (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho) +
          (n : ℝ) * (A +
            (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho)) +
          target.coefficientSum)
        (A + (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho))
        ((r : ℝ) * W ^ 2) ≤ 1)
    (hpl : ∀ z ∈ fullEntryEvent n r B A W H,
      ProductTangentKernelEnergyLowerOnTrainableBall (decodeInitialization z).1
        ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory 0)
        target.eval (3 * rho / 4) nmu) :
    InitializedMMNNStoppedRegionCertificate (n := n) (r := r)
      target etaKick etaInfinity nmu epsilon := by
  apply initializedMMNNStoppedRegionCertificate_of_fullEntryManuscriptBudget_explicitTail
    target B A W H etaKick etaInfinity (fullEntryPostEntryEnergyCap target n B A) rho nmu epsilon
    hB hA hW hH hInfinity hKick hnmu hrate hepsilon hrho
  · intro z hz
    exact fullEntryEvent_initializedMMNNPostEntryLoss_zero_le_energyCap
      target B A W H etaKick etaInfinity hB hA hW hInfinity hKick z hz hfirstKick
  · exact hbudget
  · exact hentry
  · intro z hz
    apply fullEntryEvent_candidateMargin_of_postEntryTangentCap
      target B A W H etaKick etaInfinity (fullEntryPostEntryEnergyCap target n B A) rho
      hB hA hW hInfinity hKick z hz
    · unfold fullEntryPostEntryEnergyCap
      positivity
    · exact hrho
    · exact fullEntryPostEntryTangentMargin_of_manuscriptBudget_and_widthCalibration
        target B A W etaKick etaInfinity (fullEntryPostEntryEnergyCap target n B A) rho nmu epsilon
        (by unfold fullEntryPostEntryEnergyCap; positivity) hInfinity z (hbudget z hz)
        (hwidth z hz)
  · intro _ _ t _
    exact fullEntryManuscriptBudgetCurvatureSchedule
      target B A W etaKick etaInfinity rho hB hA hInfinity hKick hrho hstable t
  · exact hpl

end

end MMNNTrain
