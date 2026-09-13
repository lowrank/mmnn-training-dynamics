import MMNNTrain.InitializedMainTheorem

/-!
Exact reindexing of a literal first-kick capture-or-PL alternative to time zero
of the initialized post-entry MMNN run.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- A capture-or-standard-PL alternative for the literal simultaneous first
update is exactly the corresponding alternative at post-entry time zero of
the recursively defined initialized MMNN run. -/
theorem initializedMMNNPostEntry_capture_or_pl_of_firstKick
    {n r : ℕ} (target : RealTrigPolynomial) (etaKick etaInfinity : ℝ)
    (z : InitializationCoordinate n r → ℝ) (epsilon nmu : ℝ)
    (hentry :
      populationLoss (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
            etaKick)
          target.eval ≤ epsilon ∨
        nmu * populationLoss (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
            etaKick)
          target.eval ≤
        trainableNormSq
          (populationGradient (decodeInitialization z).1
            (simultaneousStep (decodeInitialization z).2
              (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
              etaKick)
            target.eval)) :
    initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤ epsilon ∨
      nmu * initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤
        initializedMMNNPostEntryGradientSq target etaKick etaInfinity z 0 := by
  simpa only [initializedMMNNPostEntryLoss, initializedMMNNPostEntryGradientSq,
    ScheduledMMNNRun.postEntryLossTrace, ScheduledMMNNRun.lossTrace, populationLossTrace,
    ScheduledMMNNRun.postEntryTrajectory, initializedPopulationGradientRun,
    exactPopulationGradientRun, concreteScheduledMMNNRun, populationGradientTrajectory,
    learningRate_zero, zero_add] using hentry

end

end MMNNTrain
