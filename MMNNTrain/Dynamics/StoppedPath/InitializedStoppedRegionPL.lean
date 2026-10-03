import MMNNTrain.Dynamics.Interfaces.InitializedMainTheorem
import MMNNTrain.Dynamics.StoppedPath.StoppedRegionPL

/-!
The stopped-ball PL transfer specialized to the recursively defined MMNN
population-gradient run.  In this concrete run the abstract gradient-field
identification required by `StoppedRegionPL` is definitional, so no additional
analytic hypothesis is needed for that transfer.
-/

namespace MMNNTrain

noncomputable section

/-- A product-tangent-energy lower bound on a ball about the post-entry point
gives the literal PL inequality along the exact recursively defined run. -/
theorem exactPopulationGradientRun_postEntry_pl_of_productTangentKernelEnergyLowerOnBall
    {n r : ℕ} (fixed : FixedParameters n r) (target : RealTrigPolynomial)
    (etaKick etaInfinity : ℝ) (initial : TrainableParameters n r) (radius nmu : ℝ)
    (hlower : ProductTangentKernelEnergyLowerOnTrainableBall fixed
      ((exactPopulationGradientRun fixed target etaKick etaInfinity initial).postEntryTrajectory 0)
      target.eval radius nmu)
    (t : ℕ)
    (ht : trainableEuclideanDistance
      ((exactPopulationGradientRun fixed target etaKick etaInfinity initial).postEntryTrajectory 0)
      ((exactPopulationGradientRun fixed target etaKick etaInfinity initial).postEntryTrajectory t)
        ≤
        radius) :
    nmu *
        ((exactPopulationGradientRun fixed target etaKick etaInfinity initial).postEntryLossTrace t)
      ≤
      trainableNormSq
        ((exactPopulationGradientRun fixed target etaKick etaInfinity initial).parameterGradient
          ((exactPopulationGradientRun fixed target etaKick etaInfinity initial).postEntryTrajectory
            t)) := by
  exact ScheduledMMNNRun.postEntry_pl_of_productTangentKernelEnergyLowerOnBall
    (exactPopulationGradientRun fixed target etaKick etaInfinity initial) radius nmu
    (by intro parameters; rfl) hlower t ht

/-- The preceding transfer pulled back to an actual finite-product
initialization sample.  The only remaining input is the genuine ballwise
product-tangent-energy lower bound. -/
theorem initializedPopulationGradientRun_postEntry_pl_of_productTangentKernelEnergyLowerOnBall
    {n r : ℕ} (target : RealTrigPolynomial) (etaKick etaInfinity : ℝ)
    (z : InitializationCoordinate n r → ℝ) (radius nmu : ℝ)
    (hlower : ProductTangentKernelEnergyLowerOnTrainableBall (decodeInitialization z).1
      ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory 0)
      target.eval radius nmu)
    (t : ℕ)
    (ht : trainableEuclideanDistance
      ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory 0)
      ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory t)
        ≤ radius) :
    nmu * initializedMMNNPostEntryLoss target etaKick etaInfinity z t ≤
      initializedMMNNPostEntryGradientSq target etaKick etaInfinity z t := by
  simpa only [initializedMMNNPostEntryLoss, initializedMMNNPostEntryGradientSq,
    initializedPopulationGradientRun] using
    exactPopulationGradientRun_postEntry_pl_of_productTangentKernelEnergyLowerOnBall
      (decodeInitialization z).1 target etaKick etaInfinity (decodeInitialization z).2 radius nmu
      hlower t ht

/-- A stopped-ball product-energy estimate already supplies the entry-time PL
alternative required by the stopped-prefix certificate: the center belongs to
every ball of nonnegative radius.  Thus callers need not assume entry PL as a
separate analytic input. -/
theorem initializedMMNNPostEntry_entryAlternative_of_productTangentKernelEnergyLowerOnBall
    {n r : ℕ} (target : RealTrigPolynomial) (etaKick etaInfinity epsilon radius nmu : ℝ)
    (z : InitializationCoordinate n r → ℝ) (hradius : 0 ≤ radius)
    (hlower : ProductTangentKernelEnergyLowerOnTrainableBall (decodeInitialization z).1
      ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory 0)
      target.eval radius nmu) :
    initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤ epsilon ∨
      nmu * initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤
        initializedMMNNPostEntryGradientSq target etaKick etaInfinity z 0 := by
  right
  apply initializedPopulationGradientRun_postEntry_pl_of_productTangentKernelEnergyLowerOnBall
    target etaKick etaInfinity z radius nmu hlower 0
  simpa only [trainableEuclideanDistance, dist_self] using hradius

end

end MMNNTrain
