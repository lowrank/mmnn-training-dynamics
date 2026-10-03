import MMNNTrain.Dynamics.Descent.CandidateTaylorDescent

/-!
Finite stopped-region closure with complete candidate segments.

This is the discrete order used in the manuscript: the energy induction keeps
accepted iterates in the strict `3 rho / 4` subball; the one-step margin then
places the whole candidate segment in the radius-`rho` ball; only then can a
local Taylor estimate be consumed to accept the endpoint.
-/

namespace MMNNTrain

noncomputable section

/-- Local candidate-segment Taylor descent closes both the strict accepted
stopped region and the spatial applicability of every candidate segment
through a finite horizon. -/
theorem ScheduledMMNNRun.postEntry_stoppedCandidateRegion_of_localTaylor
    {n r : ℕ} (run : ScheduledMMNNRun n r) (N : ℕ) (E rho H : ℝ)
    (hrho : 0 ≤ rho) (hH : 0 ≤ H) (hInfinity : 0 < run.etaInfinity)
    (hKick : run.etaInfinity < run.etaKick) (hstable : 2 * run.etaInfinity * H ≤ 1)
    (hentry : run.postEntryLossTrace 0 ≤ E)
    (hbudget : 4 * E * run.etaInfinity * N ≤ (3 * rho / 4) ^ 2)
    (hstep : ∀ t < N,
      trainableEuclideanDistance (run.postEntryTrajectory 0) (run.postEntryTrajectory t) ≤
        3 * rho / 4 →
      run.postEntryLossTrace t ≤ E →
      trainableEuclideanDistance (run.postEntryTrajectory t)
        (run.postEntryTrajectory (t + 1)) ≤ rho / 10)
    (hTaylor : ∀ t < N,
      (∀ s : ℝ, 0 ≤ s → s ≤ 1 →
        trainableEuclideanDistance (run.postEntryTrajectory 0)
          (run.postEntryCandidateSegment t s) ≤ rho) →
      populationLoss run.fixed (run.postEntryCandidateSegment t 1) run.target.eval ≤
        populationLoss run.fixed (run.postEntryTrajectory t) run.target.eval -
          learningRate run.etaKick run.etaInfinity (t + 1) *
            (1 - H * learningRate run.etaKick run.etaInfinity (t + 1) / 2) *
              trainableNormSq (run.parameterGradient (run.postEntryTrajectory t))) :
    (∀ t ≤ N,
      trainableEuclideanDistance (run.postEntryTrajectory 0) (run.postEntryTrajectory t) ≤
          3 * rho / 4 ∧
        run.postEntryLossTrace t ≤ E) ∧
      ∀ t < N, ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
        trainableEuclideanDistance (run.postEntryTrajectory 0)
          (run.postEntryCandidateSegment t s) ≤ rho := by
  have hhalf : ∀ t < N,
      trainableEuclideanDistance (run.postEntryTrajectory 0) (run.postEntryTrajectory t) ≤
          3 * rho / 4 →
      run.postEntryLossTrace t ≤ E →
      run.postEntryLossTrace (t + 1) ≤ run.postEntryLossTrace t -
        learningRate run.etaKick run.etaInfinity (t + 1) / 2 *
          trainableNormSq (run.parameterGradient (run.postEntryTrajectory t)) := by
    intro t ht hdistance hloss
    apply run.postEntry_halfDescent_of_candidateTaylor t H rho hH hInfinity hKick hstable
    · intro s hs hsone
      exact run.postEntryCandidateSegment_center_distance_le_of_threeQuarter_tenth t s rho hrho
        hs hsone hdistance (hstep t ht hdistance hloss)
    · exact hTaylor t ht
  have hsubrho : 0 ≤ 3 * rho / 4 := by nlinarith
  have hregion := run.postEntry_stoppedRegion_of_local_halfDescent N E (3 * rho / 4)
    hsubrho hInfinity hKick hentry hbudget hhalf
  refine ⟨hregion, ?_⟩
  intro t ht s hs hsone
  have haccepted := hregion t (Nat.le_of_lt ht)
  exact run.postEntryCandidateSegment_center_distance_le_of_threeQuarter_tenth t s rho hrho hs
    hsone haccepted.1 (hstep t ht haccepted.1 haccepted.2)

/-- The complete candidate-segment Taylor interface and local PL inequality
give the exact paper-horizon hitting conclusion.  No trajectory estimate is
assumed after that finite horizon. -/
theorem ScheduledMMNNRun.postEntry_captureBy_paperHorizon_of_localCandidateTaylor
    {n r : ℕ} (run : ScheduledMMNNRun n r) (E rho nmu epsilon H : ℝ)
    (hrho : 0 ≤ rho) (hH : 0 ≤ H) (hInfinity : 0 < run.etaInfinity)
    (hKick : run.etaInfinity < run.etaKick) (hstable : 2 * run.etaInfinity * H ≤ 1)
    (hnmu : 0 < nmu) (hrate : run.etaInfinity * nmu / 2 ≤ 1) (hepsilon : 0 < epsilon)
    (hentry : run.postEntryLossTrace 0 ≤ E)
    (hbudget : 4 * E * run.etaInfinity *
      paperHorizon (run.postEntryLossTrace 0) epsilon (run.etaInfinity * nmu / 2) ≤
        (3 * rho / 4) ^ 2)
    (hstep : ∀ t <
      paperHorizon (run.postEntryLossTrace 0) epsilon (run.etaInfinity * nmu / 2),
      trainableEuclideanDistance (run.postEntryTrajectory 0) (run.postEntryTrajectory t) ≤
        3 * rho / 4 →
      run.postEntryLossTrace t ≤ E →
      trainableEuclideanDistance (run.postEntryTrajectory t)
        (run.postEntryTrajectory (t + 1)) ≤ rho / 10)
    (hTaylor : ∀ t <
      paperHorizon (run.postEntryLossTrace 0) epsilon (run.etaInfinity * nmu / 2),
      (∀ s : ℝ, 0 ≤ s → s ≤ 1 →
        trainableEuclideanDistance (run.postEntryTrajectory 0)
          (run.postEntryCandidateSegment t s) ≤ rho) →
      populationLoss run.fixed (run.postEntryCandidateSegment t 1) run.target.eval ≤
        populationLoss run.fixed (run.postEntryTrajectory t) run.target.eval -
          learningRate run.etaKick run.etaInfinity (t + 1) *
            (1 - H * learningRate run.etaKick run.etaInfinity (t + 1) / 2) *
              trainableNormSq (run.parameterGradient (run.postEntryTrajectory t)))
    (hpl : ∀ t <
      paperHorizon (run.postEntryLossTrace 0) epsilon (run.etaInfinity * nmu / 2),
      trainableEuclideanDistance (run.postEntryTrajectory 0) (run.postEntryTrajectory t) ≤
        3 * rho / 4 →
      run.postEntryLossTrace t ≤ E →
      nmu * run.postEntryLossTrace t ≤
        trainableNormSq (run.parameterGradient (run.postEntryTrajectory t))) :
    HitsBy run.postEntryLossTrace epsilon
      (paperHorizon (run.postEntryLossTrace 0) epsilon (run.etaInfinity * nmu / 2)) := by
  have hsubrho : 0 ≤ 3 * rho / 4 := by nlinarith
  apply run.postEntry_captureBy_paperHorizon_of_local_stoppedRegion E (3 * rho / 4) nmu epsilon
    hsubrho hInfinity hKick hnmu hrate hepsilon hentry hbudget
  · intro t ht hdistance hloss
    apply run.postEntry_halfDescent_of_candidateTaylor t H rho hH hInfinity hKick hstable
    · intro s hs hsone
      exact run.postEntryCandidateSegment_center_distance_le_of_threeQuarter_tenth t s rho hrho
        hs hsone hdistance (hstep t ht hdistance hloss)
    · exact hTaylor t ht
  · exact hpl

end

end MMNNTrain
