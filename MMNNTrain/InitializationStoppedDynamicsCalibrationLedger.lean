import MMNNTrain.HorizonComparison
import MMNNTrain.InitializedStoppedRegionCertificate

/-!
The scalar logarithmic-horizon selector for the initialized stopped-region
certificate.

This module only consumes a stopped-region certificate and an explicitly
displayed per-sample logarithmic budget.  In particular, it neither supplies
the adaptive moving-feature estimates needed by that certificate nor treats a
stopped-cavity estimate as independent of the trajectory.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- On its good event, a stopped-region certificate reaches the selected
logarithmic horizon from the explicitly displayed scalar budget. -/
theorem initializedMMNN_mem_selectedLogarithmicHorizon_of_stoppedRegion
    {n r : ℕ} (target : RealTrigPolynomial) (etaKick etaInfinity nmu epsilon : ℝ)
    (Kanc Q lambda deltaExp : ℝ)
    (certificate : InitializedMMNNStoppedRegionCertificate (n := n) (r := r)
      target etaKick etaInfinity nmu epsilon)
    (horizon_budget : ∀ z ∈ certificate.good,
      (2 / (etaInfinity * nmu / 2)) *
          Real.log (2 * initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 / epsilon) +
        1 ≤ (Real.log (n : ℝ)) ^ selectedTimeExponent Kanc Q lambda deltaExp)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ certificate.good) :
    HitsBy (initializedMMNNPostEntryLoss target etaKick etaInfinity z) epsilon
      (logarithmicHorizon n (selectedTimeExponent Kanc Q lambda deltaExp)) := by
  by_cases hentry : initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤ epsilon
  · exact ⟨0, Nat.zero_le _, hentry⟩
  · obtain ⟨t, ht, hloss⟩ :=
      initializedMMNNPostEntry_captureBy_paperHorizon_of_local_stoppedRegion_and_entry
        target etaKick etaInfinity nmu epsilon z (certificate.energy z) (certificate.radius z)
        certificate.etaInfinity_pos certificate.etaInfinity_lt_kick certificate.nmu_pos
        certificate.rate_le_one certificate.epsilon_pos (certificate.entry_upper z hz)
        (certificate.radius_nonneg z hz) (certificate.radius_budget z hz)
        (certificate.entry z hz) (certificate.half_descent z hz) (certificate.pl_succ z hz)
    refine ⟨t, ht.trans ?_, hloss⟩
    apply paperHorizon_le_logarithmicHorizon_of_pos certificate.epsilon_pos
      (lt_of_not_ge hentry)
      (div_pos (mul_pos certificate.etaInfinity_pos certificate.nmu_pos) (by norm_num))
    exact horizon_budget z hz

/-- A stopped-region certificate gives the selected fixed logarithmic
post-entry horizon once its scalar budget holds on the same good event.  The
budget is deliberately stated at the actual post-entry loss, so no
unformalized monotonicity or initialization-envelope transfer is concealed in
this selector. -/
theorem highProbability_initializedMMNN_selectedLogarithmicHorizon_of_stoppedRegion
    {n r : ℕ} (target : RealTrigPolynomial) (etaKick etaInfinity nmu epsilon : ℝ)
    (Kanc Q lambda deltaExp : ℝ)
    (certificate : InitializedMMNNStoppedRegionCertificate (n := n) (r := r)
      target etaKick etaInfinity nmu epsilon)
    (horizon_budget : ∀ z ∈ certificate.good,
      (2 / (etaInfinity * nmu / 2)) *
          Real.log (2 * initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 / epsilon) +
        1 ≤ (Real.log (n : ℝ)) ^ selectedTimeExponent Kanc Q lambda deltaExp) :
    1 - certificate.failure ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | HitsBy (initializedMMNNPostEntryLoss target etaKick etaInfinity z) epsilon
          (logarithmicHorizon n (selectedTimeExponent Kanc Q lambda deltaExp))} := by
  calc
    1 - certificate.failure ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          certificate.good := certificate.good_probability
    _ ≤ (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          {z | HitsBy (initializedMMNNPostEntryLoss target etaKick etaInfinity z) epsilon
            (logarithmicHorizon n (selectedTimeExponent Kanc Q lambda deltaExp))} := by
      apply measure_mono
      intro z hz
      exact initializedMMNN_mem_selectedLogarithmicHorizon_of_stoppedRegion
        target etaKick etaInfinity nmu epsilon Kanc Q lambda deltaExp certificate
          horizon_budget z hz

/-- The selected logarithmic hitting and paper-prefix geometric conclusions
hold on the same stopped-region good event. -/
theorem highProbability_initializedMMNN_selectedLogarithmicHorizon_and_geometric_of_stoppedRegion
    {n r : ℕ} (target : RealTrigPolynomial) (etaKick etaInfinity nmu epsilon : ℝ)
    (Kanc Q lambda deltaExp : ℝ)
    (certificate : InitializedMMNNStoppedRegionCertificate (n := n) (r := r)
      target etaKick etaInfinity nmu epsilon)
    (horizon_budget : ∀ z ∈ certificate.good,
      (2 / (etaInfinity * nmu / 2)) *
          Real.log (2 * initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 / epsilon) +
        1 ≤ (Real.log (n : ℝ)) ^ selectedTimeExponent Kanc Q lambda deltaExp) :
    1 - certificate.failure ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        ({z | HitsBy (initializedMMNNPostEntryLoss target etaKick etaInfinity z) epsilon
            (logarithmicHorizon n (selectedTimeExponent Kanc Q lambda deltaExp))} ∩
          initializedMMNNPostEntryPaperGeometricEvent target etaKick etaInfinity nmu epsilon) := by
  calc
    1 - certificate.failure ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          certificate.good := certificate.good_probability
    _ ≤ (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          ({z | HitsBy (initializedMMNNPostEntryLoss target etaKick etaInfinity z) epsilon
              (logarithmicHorizon n (selectedTimeExponent Kanc Q lambda deltaExp))} ∩
            initializedMMNNPostEntryPaperGeometricEvent
              target etaKick etaInfinity nmu epsilon) := by
      apply measure_mono
      intro z hz
      constructor
      · exact initializedMMNN_mem_selectedLogarithmicHorizon_of_stoppedRegion
          target etaKick etaInfinity nmu epsilon Kanc Q lambda deltaExp certificate
            horizon_budget z hz
      · intro t ht hentryAbove
        exact certificate.exponential_bound target etaKick etaInfinity nmu epsilon hz hentryAbove ht

end

end MMNNTrain
