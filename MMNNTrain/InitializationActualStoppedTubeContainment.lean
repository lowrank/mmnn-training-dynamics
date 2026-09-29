import MMNNTrain.InitializedStoppedRegionCertificate

/-!
# Actual trajectory containment from the stopped-region certificate

The stopped-region record stores the descent and PL inputs locally, but does
not itself expose the path-containment consequence.  This module applies the
existing finite-prefix trajectory theorem to the *literal initialized run*.
The result is conditional on that record; it does not construct its analytic
or probabilistic fields.
-/

namespace MMNNTrain

noncomputable section

/-- Every actual post-entry iterate through the paper horizon remains in the
radius stored by an initialized stopped-region certificate.

This is a finite stopped-path consequence of the certificate's local
half-descent field and radius budget.  In particular it applies to the
trajectory used by deterministic-tube renewal, rather than to an auxiliary
candidate curve. -/
theorem InitializedMMNNStoppedRegionCertificate.postEntryTrajectory_distance_le
    {n r : ℕ} (target : RealTrigPolynomial) (etaKick etaInfinity nmu epsilon : ℝ)
    (certificate : InitializedMMNNStoppedRegionCertificate (n := n) (r := r)
      target etaKick etaInfinity nmu epsilon)
    {z : InitializationCoordinate n r → ℝ} (hz : z ∈ certificate.good) :
    ∀ t ≤ initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z,
      initializedMMNNPostEntryDistance target etaKick etaInfinity z t ≤
        certificate.radius z := by
  let run := initializedPopulationGradientRun target etaKick etaInfinity z
  let N := initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z
  let E := certificate.energy z
  let rho := certificate.radius z
  have hentry : run.postEntryLossTrace 0 ≤ E := by
    change initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤ E
    exact certificate.entry_upper z hz
  have hradius : 0 ≤ rho := certificate.radius_nonneg z hz
  have hbudget : 4 * E * run.etaInfinity * N ≤ rho ^ 2 := by
    simpa only [run, N, E, rho, initializedPopulationGradientRun,
      exactPopulationGradientRun, concreteScheduledMMNNRun, initializedMMNNPaperHorizon] using
      certificate.radius_budget z hz
  have hdescent : ∀ t < N,
      trainableEuclideanDistance (run.postEntryTrajectory 0) (run.postEntryTrajectory t) ≤ rho →
      run.postEntryLossTrace t ≤ E →
      run.postEntryLossTrace (t + 1) ≤ run.postEntryLossTrace t -
        learningRate run.etaKick run.etaInfinity (t + 1) / 2 *
          trainableNormSq (run.parameterGradient (run.postEntryTrajectory t)) := by
    intro t ht hd hl
    have hd' : initializedMMNNPostEntryDistance target etaKick etaInfinity z t ≤ rho := by
      change trainableEuclideanDistance (run.postEntryTrajectory 0)
        (run.postEntryTrajectory t) ≤ rho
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
      trainableEuclideanDistance (run.postEntryTrajectory 0) (run.postEntryTrajectory t) ≤ rho ∧
        run.postEntryLossTrace t ≤ E :=
    run.postEntry_stoppedRegion_of_local_halfDescent N E rho hradius
      certificate.etaInfinity_pos certificate.etaInfinity_lt_kick hentry hbudget hdescent
  intro t ht
  have h := hregion t (by simpa only [N] using ht)
  change trainableEuclideanDistance (run.postEntryTrajectory 0)
    (run.postEntryTrajectory t) ≤ rho
  exact h.1

/-- A certificate trajectory also lies in any larger, externally selected
tube radius.  This adapter is convenient when the renewal fit is stated for a
radius larger than the certificate's internal `3/4`-radius. -/
theorem InitializedMMNNStoppedRegionCertificate.postEntryTrajectory_distance_le_of_radius_le
    {n r : ℕ} (target : RealTrigPolynomial) (etaKick etaInfinity nmu epsilon : ℝ)
    (certificate : InitializedMMNNStoppedRegionCertificate (n := n) (r := r)
      target etaKick etaInfinity nmu epsilon)
    {z : InitializationCoordinate n r → ℝ} (hz : z ∈ certificate.good)
    (rho : ℝ) (hradius : certificate.radius z ≤ rho) :
    ∀ t ≤ initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z,
      initializedMMNNPostEntryDistance target etaKick etaInfinity z t ≤ rho := by
  intro t ht
  exact (certificate.postEntryTrajectory_distance_le target etaKick etaInfinity nmu epsilon hz
    t ht).trans hradius

#print axioms InitializedMMNNStoppedRegionCertificate.postEntryTrajectory_distance_le

end

end MMNNTrain
