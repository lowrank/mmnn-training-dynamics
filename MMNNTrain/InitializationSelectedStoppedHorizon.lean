import MMNNTrain.InitializationHorizonBudgetAsymptotics
import MMNNTrain.InitializationStoppedDynamicsCalibrationLedger

/-!
The eventual scalar parameter ledger plugged into the initialized stopped
region certificate.  The stopped certificate remains an explicit input.
-/

namespace MMNNTrain

open Filter MeasureTheory Set

noncomputable section

/-- The selected logarithmic parameter choices turn a stopped-region
certificate with a fixed entry-energy cap into the manuscript fixed-horizon
high-probability hitting conclusion, eventually in width. -/
theorem eventually_highProbability_initializedMMNN_selectedHorizon_of_stoppedRegion
    (Kanc Q lambda deltaExp zeta energyCap : ℝ)
    (hKanc : 0 ≤ Kanc) (hQ : 0 < Q) (hlambda : 0 < lambda)
    (hdelta : 0 < deltaExp) (henergyCap : 0 < energyCap)
    (target : RealTrigPolynomial) (etaKick : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ,
      ∀ certificate : InitializedMMNNStoppedRegionCertificate
        (n := n) (r := r) target etaKick
        (etaInfinity n (selectedStepExponent Kanc deltaExp))
        ((n : ℝ) * (Real.log (n : ℝ)) ^ (-(Q + lambda)))
        (logarithmicTailTolerance n zeta),
      (∀ z ∈ certificate.good,
        initializedMMNNPostEntryLoss target etaKick
          (etaInfinity n (selectedStepExponent Kanc deltaExp)) z 0 ≤ energyCap) →
      1 - certificate.failure ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          {z | HitsBy
            (initializedMMNNPostEntryLoss target etaKick
              (etaInfinity n (selectedStepExponent Kanc deltaExp)) z)
            (logarithmicTailTolerance n zeta)
            (logarithmicHorizon n (selectedTimeExponent Kanc Q lambda deltaExp))} := by
  filter_upwards [eventually_selected_stopped_horizon_budget_parameters
    Kanc Q lambda deltaExp zeta energyCap hKanc hQ hlambda hdelta henergyCap] with n hbudget
  intro r certificate hentry
  calc
    1 - certificate.failure ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          certificate.good := certificate.good_probability
    _ ≤ (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          {z | HitsBy
            (initializedMMNNPostEntryLoss target etaKick
              (etaInfinity n (selectedStepExponent Kanc deltaExp)) z)
            (logarithmicTailTolerance n zeta)
            (logarithmicHorizon n (selectedTimeExponent Kanc Q lambda deltaExp))} := by
      apply measure_mono
      intro z hz
      exact initializedMMNN_mem_selectedLogarithmicHorizon_of_stoppedRegion_of_energyCap
        target etaKick (etaInfinity n (selectedStepExponent Kanc deltaExp))
        ((n : ℝ) * (Real.log (n : ℝ)) ^ (-(Q + lambda)))
        (logarithmicTailTolerance n zeta) energyCap Kanc Q lambda deltaExp
        certificate hentry hbudget z hz

end

end MMNNTrain
