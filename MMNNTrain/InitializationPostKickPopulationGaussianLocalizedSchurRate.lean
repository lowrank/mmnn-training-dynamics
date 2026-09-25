import MMNNTrain.InitializationPostKickPopulationGaussianLocalizedSchurCalibration
import MMNNTrain.InitializationPostKickStrictReferenceAnalyticKernelEnvironmentShell

/-!
# Scale-dependent localized Schur covariance bound

The fixed `1/64` certificate is insufficient for the Gaussian entry tail.
This module keeps the same Schur argument quantitative in a positive radius
that may tend to zero with the network width.
-/

namespace MMNNTrain

noncomputable section

/-- Increasing the lower chord by the reciprocal square of `κ` reduces the
population covariance Schur radius to `κ/128`. -/
theorem postKickPopulationGaussianLocalizedSchurBound_le_scaled
    {r : ℕ} (hr : r ≠ 0) {lower κ : ℝ}
    (hlower : 0 < lower) (hκ : 0 < κ)
    (hgrowth : 6144 * Real.pi * (r : ℝ) ≤ lower * κ ^ 2) :
    postKickPopulationGaussianLocalizedSchurBound r lower ≤ κ / 128 := by
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
  let a : ℝ := lower / (6 * (r : ℝ))
  have ha : 0 < a := by dsimp [a]; positivity
  have hratio : Real.pi / a ≤ (κ / 32) ^ 2 := by
    rw [div_le_iff₀ ha]
    dsimp only [a]
    have hden : 0 < 6 * (r : ℝ) := by positivity
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hden).2
    nlinarith [hgrowth]
  have hsqrt : Real.sqrt (Real.pi / a) ≤ κ / 32 := by
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hratio⟩
  unfold postKickPopulationGaussianLocalizedSchurBound
  dsimp only [a] at hsqrt
  nlinarith

/-- A matching empirical comparison share gives a covariance bound that
shrinks linearly in the chosen radius. -/
theorem postKickPopulationGaussianLocalizedSchur_add_empirical_le_scaled
    {r : ℕ} (hr : r ≠ 0) {lower κ empiricalError : ℝ}
    (hlower : 0 < lower) (hκ : 0 < κ)
    (hgrowth : 6144 * Real.pi * (r : ℝ) ≤ lower * κ ^ 2)
    (hempirical : empiricalError ≤ κ / 128) :
    postKickPopulationGaussianLocalizedSchurBound r lower + empiricalError ≤ κ / 64 := by
  have hschur := postKickPopulationGaussianLocalizedSchurBound_le_scaled
    hr hlower hκ hgrowth
  linarith

/-- The measurable localized environment shell has a width-dependent
covariance radius whenever its chord and empirical comparison are calibrated
at the same scale. -/
theorem finiteSourceFeatureCovariance_strictReferenceCandidate_le_scaled_on_localizedShell
    {n r d L N : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N)
    (target : RealTrigPolynomial) (expansion : ℝ)
    {B A W H step epsilon lower κ : ℝ}
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hstep : 0 < step) (hepsilon : 0 ≤ epsilon)
    (hreach : 2 * initializationPostFirstKickAnalyticTaylorCoefficientRadius
      n r B A W H target expansion ≤ step * L)
    (hlower : 0 < lower) (hκ : 0 < κ)
    (hgrowth : 6144 * Real.pi * (r : ℝ) ≤ lower * κ ^ 2)
    (herror : initializationPostKickAnalyticCurveNetOperatorError
      n r d L N B A W H step epsilon target expansion ≤ κ / 128)
    {lowerChordShell : Set
      (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n)}
    (hlowerChord : ∀ (e : NonAmplitudeEnvironment n r)
      (high : InitialAmplitudeEuclideanSpace n), (e, high) ∈ lowerChordShell →
      initializationPostFirstKickStrictFrozenHighSample e high ∈
        initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
          n r target expansion lower) :
    ∀ (e : NonAmplitudeEnvironment n r) (high : InitialAmplitudeEuclideanSpace n),
      (e, high) ∈
        initializationPostKickStrictReferenceLocalizedCovarianceEnvironmentShell
          d L N target B A W H step epsilon expansion lowerChordShell →
      ‖finiteSourceFeatureCovariance
        (initializationPostFirstKickStrictReferenceCandidateFeatureMap target
          (etaKick n r expansion) e high)‖ ≤ κ / 64 := by
  intro e high heh
  have hbase := norm_finiteSourceFeatureCovariance_strictReferenceCandidate_le_localizedSchur_add
    hr target expansion hlower
      (environmentShell := initializationPostKickStrictReferenceLocalizedCovarianceEnvironmentShell
        d L N target B A W H step epsilon expansion lowerChordShell)
      (fun e high heh ↦ hlowerChord e high heh.2)
      (fun e high heh ↦
        norm_finiteSourceFeatureCovariance_strictReferenceCandidate_sub_population_le_of_mem_analyticKernelEnvironmentShell
          hn hr hN target expansion hB hA hW hH hstep hepsilon hreach heh.1)
      e high heh
  exact hbase.trans (postKickPopulationGaussianLocalizedSchur_add_empirical_le_scaled
    hr hlower hκ hgrowth herror)

#print axioms postKickPopulationGaussianLocalizedSchurBound_le_scaled
#print axioms postKickPopulationGaussianLocalizedSchur_add_empirical_le_scaled
#print axioms finiteSourceFeatureCovariance_strictReferenceCandidate_le_scaled_on_localizedShell

end

end MMNNTrain
