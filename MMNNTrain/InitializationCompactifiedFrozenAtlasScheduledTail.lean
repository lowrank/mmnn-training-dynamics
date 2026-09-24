import MMNNTrain.InitializationCompactifiedFrozenAtlasSharedCaps

/-!
# Scheduled shared-event charge for the frozen-score atlas

The existing continuum coefficient-energy tail, standardized-amplitude
Gaussian tail, scheduled environment bound, and full-entry budget now feed
the same finite-net atlas estimate. Only numerical calibration and the
frozen-to-literal comparison remain outside this finite-scale theorem.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The full frozen-score continuum small-ball probability has one shared
failure charge plus the fifth-power atlas grid charge. -/
theorem measure_compactifiedFrozenFullScore_uniformSmallBall_le_of_scheduled_shared_energy
    {n r M Nenv K : ℕ} (hn : 0 < n) (hr : r ≠ 0)
    (target : RealTrigPolynomial) (hrank : 2 * (M + 3) < r)
    (energyFloor amplitudeCap B A W H deltaEnv Benv D : ℝ) {delta sigma radius : ℝ}
    (hdelta : 0 < delta) (hdeltaSmall : delta ≤ 20 * (r : ℝ))
    (henergyFloor : 0 ≤ energyFloor) (hamplitudeCap : 0 ≤ amplitudeCap)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hBenv : 0 ≤ Benv) (hD : 0 ≤ D) (hlog : 1 < Real.log (n : ℝ))
    {lowerCharge : ℝ≥0∞}
    (hlower :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | ∃ p : CompactifiedChordEndpoint,
          compactifiedChordConditionalCoefficientEnergy n r M target p.1.1 p.1.2
            (nonAmplitudeEnvironmentTuple n r z)
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤
              energyFloor} ≤ lowerCharge)
    (hT : 0 < 5 * (outerWeightVariance r : ℝ) *
      (amplitudeCap ^ 2 *
        (Benv + target.coefficientSum + frozenResidualNormLogarithmicRadius n D) ^ 2))
    (hsigmaSq : sigma ^ 2 ≤
      ((outerWeightVariance r : ℝ) * energyFloor) ^ 5 * (1 / 32 : ℝ) /
        (5 * (outerWeightVariance r : ℝ) *
          (amplitudeCap ^ 2 *
            (Benv + target.coefficientSum + frozenResidualNormLogarithmicRadius n D) ^ 2)) ^ 4)
    (hsigma : 0 < sigma) (hK : 0 < K) (hradius : 0 ≤ radius)
    (hmesh : (((n : ℝ) * W) *
      (A * (Benv + target.coefficientSum + frozenResidualNormLogarithmicRadius n D))) *
        (4 / (K : ℝ)) ≤ radius / 2) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∃ p : CompactifiedChordEndpoint,
        ‖initializationCompactifiedFrozenFullScore n r M target.eval p z‖ ≤ radius} ≤
      (lowerCharge +
        ENNReal.ofReal (∑ _k : Fin n,
          2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ)))) +
        (scheduledAdaptedChordGoodEnvironmentFailure n r M Nenv deltaEnv Benv +
          ENNReal.ofReal (logarithmicTailTolerance n D)) +
        ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H + delta)) +
        ((K + 1) ^ 2 : ℝ≥0∞) *
          (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
            ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) * (3 * radius / 2)))) ^ 5 := by
  have hresidualCap : 0 ≤
      Benv + target.coefficientSum + frozenResidualNormLogarithmicRadius n D :=
    add_nonneg (add_nonneg hBenv target.coefficientSum_nonneg)
      (frozenResidualNormLogarithmicRadius_nonneg n D)
  have hatlas := measure_compactifiedFrozenFullScore_uniformSmallBall_le_of_shared_caps
    (B := B) (H := H) (L := factorialCauchyAllOrderCalibrationAmplitude r delta)
    hn target hrank henergyFloor hamplitudeCap hresidualCap hA hW hT hsigmaSq
      hsigma hK hradius hmesh
  have hshared := measure_sharedActualScoreEnergyBand_compl_le_of_goodEnvironment
    (N := Nenv) (M := M) (r := r) (n := n) (Nat.ne_of_gt hn) hr target
      energyFloor amplitudeCap B A W H deltaEnv Benv D hdelta hdeltaSmall
      hamplitudeCap hB hA hW hH hBenv hD hlog hlower
  exact hatlas.trans (add_le_add hshared le_rfl)

#print axioms measure_compactifiedFrozenFullScore_uniformSmallBall_le_of_scheduled_shared_energy

end

end MMNNTrain
