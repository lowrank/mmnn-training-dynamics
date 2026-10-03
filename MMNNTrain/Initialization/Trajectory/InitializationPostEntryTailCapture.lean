import MMNNTrain.Dynamics.Interfaces.InitializedMainTheorem
import MMNNTrain.Dynamics.StoppedPath.TrajectoryTail

/-!
The samplewise first-hitting endpoint for the actual initialized post-entry
MMNN run, conditional on its entry alternative and later-time tail certificate.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- For one initialized run, the time-zero capture-or-PL alternative together
with the strictly later scheduled tail certificate yields capture by the
paper's explicit horizon. -/
theorem initializedMMNNPostEntry_captureBy_paperHorizon_of_tail_and_entry_alternative
    {n r : ℕ} (target : RealTrigPolynomial)
    (etaKick etaInfinity hessianBound nmu epsilon : ℝ)
    (z : InitializationCoordinate n r → ℝ)
    (conditions : ScheduledTrajectoryTailConditions
      (initializedMMNNPostEntryLoss target etaKick etaInfinity z)
      (initializedMMNNPostEntryGradientSq target etaKick etaInfinity z)
      etaKick etaInfinity hessianBound nmu)
    (hentry : initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤ epsilon ∨
      nmu * initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤
        initializedMMNNPostEntryGradientSq target etaKick etaInfinity z 0)
    (hepsilon : 0 < epsilon) (hnmu : 0 < nmu) :
    HitsBy (initializedMMNNPostEntryLoss target etaKick etaInfinity z) epsilon
      (paperHorizon
        (initializedMMNNPostEntryLoss target etaKick etaInfinity z 0) epsilon
        (etaInfinity * nmu / 2)) :=
  conditions.captureBy_paperHorizon_of_entry_alternative hentry hepsilon hnmu

end

end MMNNTrain
