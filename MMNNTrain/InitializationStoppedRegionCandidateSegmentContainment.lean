import MMNNTrain.InitializedStoppedRegionCertificate
import MMNNTrain.InitializedCandidateStepEnvelope

/-!
Candidate-segment containment for the concrete initialized run, using the
finite stopped-region certificate and the paper's one-step tangent margin.
-/

namespace MMNNTrain

noncomputable section

/-- Every candidate segment before the paper horizon stays in the paper tube.

The stopped-region certificate supplies accepted-iterate containment and the
weighted-gradient energy estimate.  `hradius` records the calibration from
its stored radius to the paper radius; `hmargin` is the paper one-step margin
in the existing tangent-envelope form. -/
theorem InitializedMMNNStoppedRegionCertificate.postEntryCandidateSegment_distance_le_of_paperMargin
    {n r : ℕ} (target : RealTrigPolynomial) (etaKick etaInfinity nmu epsilon : ℝ)
    (certificate : InitializedMMNNStoppedRegionCertificate (n := n) (r := r)
      target etaKick etaInfinity nmu epsilon)
    {z : InitializationCoordinate n r → ℝ} (hz : z ∈ certificate.good)
    (rho : ℝ) (hradius : certificate.radius z ≤ 3 * rho / 4)
    (hmargin : 4 * etaInfinity ^ 2 *
      (2 * stoppedBallTangentKernelDiagonalEnvelope (decodeInitialization z).1
        ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory 0)
        rho * certificate.energy z) ≤ (rho / 10) ^ 2) :
    ∀ t < initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z,
      ∀ s, 0 ≤ s → s ≤ 1 →
        trainableEuclideanDistance
          ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory 0)
          ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryCandidateSegment
            t s) ≤ rho := by
  let run := initializedPopulationGradientRun target etaKick etaInfinity z
  let N := initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z
  let E := certificate.energy z
  have hrho : 0 ≤ rho := by
    have hcert := certificate.radius_nonneg z hz
    nlinarith
  have hentry : run.postEntryLossTrace 0 ≤ E := by
    change initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤ E
    exact certificate.entry_upper z hz
  have hcertificateBudget : 4 * E * etaInfinity * N ≤ (certificate.radius z) ^ 2 := by
    simpa only [run, N, E, initializedPopulationGradientRun,
      exactPopulationGradientRun, concreteScheduledMMNNRun,
      initializedMMNNPaperHorizon] using certificate.radius_budget z hz
  have hradiusSq : (certificate.radius z) ^ 2 ≤ (3 * rho / 4) ^ 2 :=
    (sq_le_sq₀ (certificate.radius_nonneg z hz)
      (by positivity : 0 ≤ 3 * rho / 4)).mpr hradius
  have hbudget : 4 * E * etaInfinity * N ≤ rho ^ 2 := by
    calc
      4 * E * etaInfinity * N ≤ (certificate.radius z) ^ 2 := hcertificateBudget
      _ ≤ (3 * rho / 4) ^ 2 := hradiusSq
      _ ≤ rho ^ 2 := by nlinarith [sq_nonneg rho]
  have hdescent : ∀ t < N,
      trainableEuclideanDistance (run.postEntryTrajectory 0) (run.postEntryTrajectory t) ≤
        certificate.radius z →
      run.postEntryLossTrace t ≤ E →
      run.postEntryLossTrace (t + 1) ≤ run.postEntryLossTrace t -
        learningRate run.etaKick run.etaInfinity (t + 1) / 2 *
          trainableNormSq (run.parameterGradient (run.postEntryTrajectory t)) := by
    intro t ht hd hl
    have hd' : initializedMMNNPostEntryDistance target etaKick etaInfinity z t ≤
        certificate.radius z := by
      change trainableEuclideanDistance (run.postEntryTrajectory 0)
        (run.postEntryTrajectory t) ≤ certificate.radius z
      exact hd
    have hl' : initializedMMNNPostEntryLoss target etaKick etaInfinity z t ≤ E := by
      change run.postEntryLossTrace t ≤ E
      exact hl
    have h := certificate.half_descent z hz t (by simpa only [N] using ht) hd' hl'
    change run.postEntryLossTrace (t + 1) ≤ run.postEntryLossTrace t -
      learningRate run.etaKick run.etaInfinity (t + 1) / 2 *
        trainableNormSq (run.parameterGradient (run.postEntryTrajectory t)) at h
    exact h
  have hregion : ∀ t ≤ N,
      trainableEuclideanDistance (run.postEntryTrajectory 0) (run.postEntryTrajectory t) ≤
        certificate.radius z ∧ run.postEntryLossTrace t ≤ E :=
    run.postEntry_stoppedRegion_of_local_halfDescent N E (certificate.radius z)
      (certificate.radius_nonneg z hz) certificate.etaInfinity_pos
      certificate.etaInfinity_lt_kick hentry hcertificateBudget hdescent
  have henergy : run.postEntryWeightedGradientEnergy N ≤ 2 * E :=
    run.postEntryWeightedGradientEnergy_le_of_halfDescent N E hentry (by
      intro t ht
      exact hdescent t ht (hregion t (Nat.le_of_lt ht)).1
        (hregion t (Nat.le_of_lt ht)).2)
  intro t ht s hs hsone
  have hstate := hregion t (Nat.le_of_lt (by simpa only [N] using ht))
  have haccepted : trainableEuclideanDistance (run.postEntryTrajectory 0)
      (run.postEntryTrajectory t) ≤ 3 * rho / 4 := hstate.1.trans hradius
  exact initializedPopulationGradientRun_candidate_distance_le_of_manuscript_budget
    target etaKick etaInfinity z N t E rho s certificate.etaInfinity_pos
    certificate.etaInfinity_lt_kick hrho (Nat.le_of_lt (by simpa only [N] using ht))
    henergy hbudget haccepted hstate.2 hs hsone hmargin

end

end MMNNTrain
