import MMNNTrain.HorizonComparison
import MMNNTrain.InitializationHorizonBudgetAsymptotics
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

private theorem paperHorizon_mono_of_entry_energy
    {E E' epsilon rate : ℝ}
    (hepsilon : 0 < epsilon) (hentry : epsilon < E) (henergy : E ≤ E')
    (hrate : 0 < rate) :
    paperHorizon E epsilon rate ≤ paperHorizon E' epsilon rate := by
  have hE : 0 < E := hepsilon.trans hentry
  have hlog_arg : 0 < 2 * E / epsilon := by
    exact div_pos (mul_pos (by norm_num) hE) hepsilon
  unfold paperHorizon
  apply Nat.ceil_le_ceil
  apply mul_le_mul_of_nonneg_left
  · apply Real.log_le_log hlog_arg
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left henergy (by norm_num)) hepsilon.le
  · exact (div_pos (by norm_num) hrate).le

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

/-- A deterministic entry-energy cap reduces the stopped-region logarithmic
horizon budget to one scalar inequality.  The zero-time captured branch needs
no logarithm comparison. -/
theorem initializedMMNN_mem_selectedLogarithmicHorizon_of_stoppedRegion_of_energyCap
    {n r : ℕ} (target : RealTrigPolynomial) (etaKick etaInfinity nmu epsilon energyCap : ℝ)
    (Kanc Q lambda deltaExp : ℝ)
    (certificate : InitializedMMNNStoppedRegionCertificate (n := n) (r := r)
      target etaKick etaInfinity nmu epsilon)
    (entry_upper : ∀ z ∈ certificate.good,
      initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤ energyCap)
    (horizon_budget :
      (2 / (etaInfinity * nmu / 2)) * Real.log (2 * energyCap / epsilon) + 1 ≤
        (Real.log (n : ℝ)) ^ selectedTimeExponent Kanc Q lambda deltaExp)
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
    have hentryAbove : epsilon < initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 :=
      lt_of_not_ge hentry
    have henergy : epsilon < energyCap := hentryAbove.trans_le (entry_upper z hz)
    have hrate : 0 < etaInfinity * nmu / 2 := by
      exact div_pos (mul_pos certificate.etaInfinity_pos certificate.nmu_pos) (by norm_num)
    have hpaper : initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z ≤
        paperHorizon energyCap epsilon (etaInfinity * nmu / 2) := by
      unfold initializedMMNNPaperHorizon
      exact paperHorizon_mono_of_entry_energy certificate.epsilon_pos hentryAbove
        (entry_upper z hz) hrate
    have hfixed : paperHorizon energyCap epsilon (etaInfinity * nmu / 2) ≤
        logarithmicHorizon n (selectedTimeExponent Kanc Q lambda deltaExp) := by
      exact paperHorizon_le_logarithmicHorizon_of_pos certificate.epsilon_pos henergy hrate
        horizon_budget
    exact hpaper.trans hfixed

/- The displayed parameter choices discharge the stopped-region horizon
budget eventually. This adapter leaves the certificate and its entry-energy
cap explicit, while removing the repeated logarithmic budget premise from
probability-level callers. -/
theorem eventually_highProbability_initializedMMNN_selectedLogarithmicHorizon_of_selectedStoppedParameters
    {r : ℕ} (target : RealTrigPolynomial)
    (expansion Kanc Q lambda deltaExp zeta energyCap : ℝ)
    (hKanc : 0 ≤ Kanc) (hQ : 0 < Q) (hlambda : 0 < lambda)
    (hdelta : 0 < deltaExp) (henergyCap : 0 < energyCap) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (certificate : InitializedMMNNStoppedRegionCertificate (n := n) (r := r)
        target (etaKick n r expansion)
          (etaInfinity n (selectedStepExponent Kanc deltaExp))
          ((n : ℝ) * (Real.log (n : ℝ)) ^ (-(Q + lambda)))
          (logarithmicTailTolerance n zeta)),
        (∀ z ∈ certificate.good,
          initializedMMNNPostEntryLoss target (etaKick n r expansion)
              (etaInfinity n (selectedStepExponent Kanc deltaExp)) z 0 ≤ energyCap) →
        1 - certificate.failure ≤
          (initializationProbabilitySpace n r :
            Measure (InitializationCoordinate n r → ℝ))
            {z | HitsBy
              (initializedMMNNPostEntryLoss target (etaKick n r expansion)
                (etaInfinity n (selectedStepExponent Kanc deltaExp)) z)
              (logarithmicTailTolerance n zeta)
              (logarithmicHorizon n
                (selectedTimeExponent Kanc Q lambda deltaExp))} := by
  filter_upwards [eventually_selected_stopped_horizon_budget_parameters
    Kanc Q lambda deltaExp zeta energyCap hKanc hQ hlambda hdelta henergyCap] with n hbudget
  intro certificate hentry_upper
  calc
    1 - certificate.failure ≤
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)) certificate.good :=
      certificate.good_probability
    _ ≤ (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ))
          {z | HitsBy
            (initializedMMNNPostEntryLoss target (etaKick n r expansion)
              (etaInfinity n (selectedStepExponent Kanc deltaExp)) z)
            (logarithmicTailTolerance n zeta)
            (logarithmicHorizon n
              (selectedTimeExponent Kanc Q lambda deltaExp))} := by
      apply measure_mono
      intro z hz
      exact initializedMMNN_mem_selectedLogarithmicHorizon_of_stoppedRegion_of_energyCap
        target (etaKick n r expansion) (etaInfinity n (selectedStepExponent Kanc deltaExp))
        ((n : ℝ) * (Real.log (n : ℝ)) ^ (-(Q + lambda)))
        (logarithmicTailTolerance n zeta) energyCap Kanc Q lambda deltaExp certificate
        hentry_upper hbudget z hz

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
