import MMNNTrain.Initialization.Trajectory.InitializationStoppedRegionCertificateAssembly
import MMNNTrain.Scaffold.Probability.Conditioning.MeasureRealProbabilityLowerBound

/-!
The explicit finite-union probability input for the full-entry stopped-region
certificate.

The stopped-region assembly needs a lower probability bound for `fullEntryEvent`.
That particular input is already available from the scalar Gaussian coordinate
tails, so this file installs it once instead of retaining it as an abstract
certificate premise.  The entry estimate, scalar radius budget, stability,
and ballwise product-tangent PL condition remain explicit: they are the
genuine analytic/dynamical obligations.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The exact finite-coordinate failure charge for `fullEntryEvent`.  Compact
fixed-block support has probability one and therefore contributes no term. -/
def fullEntryTailBound (n r : ℕ) (B A W H : ℝ) : ℝ :=
  ((2 * Real.exp (-B ^ 2 / (2 * (trainableVariance n : ℝ))) +
      ∑ _k : Fin n, 2 * Real.exp (-A ^ 2 / (2 * (trainableVariance n : ℝ)))) +
    ∑ _k : Fin n, ∑ _i : Fin r,
      2 * Real.exp (-W ^ 2 / (2 * (outerWeightVariance r : ℝ)))) +
  (2 * Real.exp (-H ^ 2 / (2 * (trainableVariance n : ℝ))) +
    (∑ _i : Fin r, 2 * Real.exp (-H ^ 2 / (2 * (trainableVariance n : ℝ)))) +
    ∑ _i : Fin r, ∑ _j : Fin n,
      2 * Real.exp (-H ^ 2 / (2 * (trainableVariance n : ℝ))))

/-- The charged full-entry failure bound is nonnegative. -/
theorem fullEntryTailBound_nonneg (n r : ℕ) (B A W H : ℝ) :
    0 ≤ fullEntryTailBound n r B A W H := by
  unfold fullEntryTailBound
  positivity

/-- The existing real-valued full-entry union bound in the native `ENNReal`
probability form required by the stopped-region certificate. -/
theorem one_sub_fullEntryTailBound_le_measure_fullEntryEvent
    (n r : ℕ) {B A W H : ℝ}
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H) :
    1 - ENNReal.ofReal (fullEntryTailBound n r B A W H) ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) (fullEntryEvent n r B A W H) := by
  apply one_sub_ofReal_le_measure_of_one_sub_le_measureReal
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
    (fullEntryEvent n r B A W H) (fullEntryTailBound_nonneg n r B A W H)
  simpa only [fullEntryTailBound] using
    initialization_fullEntry_measure_lower_bound n r hB hA hW hH

/-- The full-entry stopped-region certificate with its finite Gaussian
coordinate failure charge installed.  This eliminates only bookkeeping: the
remaining hypotheses are exactly the entry, curvature, and stopped-ball PL
estimates that cannot be obtained from a union bound. -/
def initializedMMNNStoppedRegionCertificate_of_fullEntryManuscriptBudget_explicitTail
    (target : RealTrigPolynomial) {n r : ℕ}
    (B A W H etaKick etaInfinity E rho nmu epsilon : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hInfinity : 0 < etaInfinity) (hKick : etaInfinity < etaKick)
    (hnmu : 0 < nmu) (hrate : etaInfinity * nmu / 2 ≤ 1) (hepsilon : 0 < epsilon)
    (hrho : 0 ≤ rho)
    (hentry_upper : ∀ z ∈ fullEntryEvent n r B A W H,
      initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤ E)
    (hbudget : ∀ z ∈ fullEntryEvent n r B A W H,
      4 * E * etaInfinity * initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z ≤
        (3 * rho / 4) ^ 2)
    (hentry : ∀ z ∈ fullEntryEvent n r B A W H,
      initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤ epsilon ∨
        nmu * initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤
          initializedMMNNPostEntryGradientSq target etaKick etaInfinity z 0)
    (hmargin : ∀ z ∈ fullEntryEvent n r B A W H,
      4 * etaInfinity ^ 2 *
        (2 * stoppedBallTangentKernelDiagonalEnvelope (decodeInitialization z).1
          ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory 0)
          rho * E) ≤
        (rho / 10) ^ 2)
    (hstable : ∀ z ∈ fullEntryEvent n r B A W H,
      ∀ t < initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z,
        learningRate etaKick etaInfinity (t + 1) *
          populationLossLineUniformCurvatureQuadraticConstant n
            (B + (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho) +
              (n : ℝ) *
                (A + (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho)) +
              target.coefficientSum)
            (A + (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho))
            ((r : ℝ) * W ^ 2) ≤
          1)
    (hpl : ∀ z ∈ fullEntryEvent n r B A W H,
      ProductTangentKernelEnergyLowerOnTrainableBall (decodeInitialization z).1
        ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory 0)
        target.eval (3 * rho / 4) nmu) :
    InitializedMMNNStoppedRegionCertificate (n := n) (r := r)
      target etaKick etaInfinity nmu epsilon := by
  apply initializedMMNNStoppedRegionCertificate_of_fullEntryManuscriptBudget
    target B A W H etaKick etaInfinity E rho nmu epsilon
    (ENNReal.ofReal (fullEntryTailBound n r B A W H))
  · exact one_sub_fullEntryTailBound_le_measure_fullEntryEvent n r hB hA hW hH
  · exact hB
  · exact hA
  · exact hW
  · exact hInfinity
  · exact hKick
  · exact hnmu
  · exact hrate
  · exact hepsilon
  · exact hrho
  · exact hentry_upper
  · exact hbudget
  · exact hentry
  · exact hmargin
  · exact hstable
  · exact hpl

end

end MMNNTrain
