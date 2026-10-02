import MMNNTrain.InitializationPostKickPopulationGaussianLocalizedSchur
import MMNNTrain.InitializationPostKickAnalyticCurveNetCoreStoppedRegionCertificate

/-!
# Canonical scalar calibration for the localized Gaussian Schur bound

An explicit lower-chord share of `1/128` and an empirical-comparison share of
`1/128` give the `1/64` covariance bound consumed by the canonical Gaussian
headline.  The shellwise theorem below has exactly its `hcovariance` shape.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- Sufficient manuscript-scale lower chord for the localized Schur share.
It is linear in hidden rank because the Gaussian kernel has variance scale
`r / lower`. -/
def postKickPopulationGaussianCanonicalLowerChordThreshold (r : ℕ) : ℝ :=
  6144 * Real.pi * (r : ℝ)

/-- A quadratic lower-chord share calibrates any positive covariance bound,
including shrinking inverse-logarithmic bounds for the sharp-energy tail. -/
theorem postKickPopulationGaussianLocalizedSchurBound_le_of_share
    {r : ℕ} (hr : r ≠ 0) {lower share : ℝ} (hlower : 0 < lower) (hshare : 0 < share)
    (hgrowth : 6 * Real.pi * (r : ℝ) ≤ 16 * share ^ 2 * lower) :
    postKickPopulationGaussianLocalizedSchurBound r lower ≤ share := by
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
  let a : ℝ := lower / (6 * (r : ℝ))
  have ha : 0 < a := by
    dsimp only [a]
    positivity
  have hratio : Real.pi / a ≤ (4 * share) ^ 2 := by
    rw [div_le_iff₀ ha]
    dsimp only [a]
    rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < 6 * (r : ℝ))]
    nlinarith
  have hsqrt : Real.sqrt (Real.pi / a) ≤ 4 * share :=
    Real.sqrt_le_iff.mpr ⟨by positivity, hratio⟩
  unfold postKickPopulationGaussianLocalizedSchurBound
  dsimp only [a] at hsqrt
  nlinarith

/-- The threshold `lower ≥ 6144 π r` makes the population Schur contribution
at most `1/128`. -/
theorem postKickPopulationGaussianLocalizedSchurBound_le_one_div_128
    {r : ℕ} (hr : r ≠ 0) {lower : ℝ} (hlower : 0 < lower)
    (hgrowth : postKickPopulationGaussianCanonicalLowerChordThreshold r ≤ lower) :
    postKickPopulationGaussianLocalizedSchurBound r lower ≤ 1 / 128 := by
  apply postKickPopulationGaussianLocalizedSchurBound_le_of_share hr hlower (by norm_num)
  dsimp only [postKickPopulationGaussianCanonicalLowerChordThreshold] at hgrowth
  nlinarith

#print axioms postKickPopulationGaussianLocalizedSchurBound_le_of_share

/-- Two equal covariance shares close the canonical `1/64` requirement. -/
theorem postKickPopulationGaussianLocalizedSchur_add_empirical_le_one_div_64
    {r : ℕ} (hr : r ≠ 0) {lower empiricalError : ℝ}
    (hlower : 0 < lower)
    (hgrowth : postKickPopulationGaussianCanonicalLowerChordThreshold r ≤ lower)
    (hempirical : empiricalError ≤ 1 / 128) :
    postKickPopulationGaussianLocalizedSchurBound r lower + empiricalError ≤
      1 / 64 := by
  have hschur := postKickPopulationGaussianLocalizedSchurBound_le_one_div_128
    hr hlower hgrowth
  linarith

/-- Exact shellwise covariance premise expected by
`measureReal_refinedSafeCoreDirectCanonicalGaussianHeadline_lower`.

Thus the headline no longer needs an opaque covariance-norm assumption: it
needs only lower-chord membership of each frozen environment and its explicit
empirical/population operator comparison.  A probabilistic construction of
that comparison shell and its complement tail remains separate. -/
theorem finiteSourceFeatureCovariance_strictReferenceCandidate_le_one_div_64_on_shell
    {n r : ℕ} (hr : r ≠ 0) (target : RealTrigPolynomial)
    (expansion : ℝ) {lower empiricalError : ℝ} (hlower : 0 < lower)
    (hgrowth : postKickPopulationGaussianCanonicalLowerChordThreshold r ≤ lower)
    (hempirical : empiricalError ≤ 1 / 128)
    {environmentShell : Set
      (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n)}
    (hlowerChord : ∀ (e : NonAmplitudeEnvironment n r)
      (high : InitialAmplitudeEuclideanSpace n), (e, high) ∈ environmentShell →
      initializationPostFirstKickStrictFrozenHighSample e high ∈
        initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
          n r target expansion lower)
    (hcomparison : ∀ (e : NonAmplitudeEnvironment n r)
      (high : InitialAmplitudeEuclideanSpace n), (e, high) ∈ environmentShell →
      ‖finiteSourceFeatureCovariance
          (initializationPostFirstKickStrictReferenceCandidateFeatureMap target
            (etaKick n r expansion) e high) -
        postKickPopulationGaussianCovarianceOperator hr
          (initializationPostFirstKickHiddenCurveContinuousMap target expansion
            (initializationPostFirstKickStrictFrozenHighSample e high))‖ ≤
        empiricalError) :
    ∀ (e : NonAmplitudeEnvironment n r) (high : InitialAmplitudeEuclideanSpace n),
      (e, high) ∈ environmentShell →
      ‖finiteSourceFeatureCovariance
        (initializationPostFirstKickStrictReferenceCandidateFeatureMap target
          (etaKick n r expansion) e high)‖ ≤ 1 / 64 := by
  intro e high heh
  have hcovariance :=
    norm_finiteSourceFeatureCovariance_strictReferenceCandidate_le_localizedSchur_add
      hr target expansion hlower hlowerChord hcomparison e high heh
  exact hcovariance.trans
    (postKickPopulationGaussianLocalizedSchur_add_empirical_le_one_div_64
      hr hlower hgrowth hempirical)

/-- Headline-variable specialization: the lower parameter is exactly the
analytic-core chord floor.  This result can be passed as `hcovariance` with
`covarianceBound := 1 / 64`. -/
theorem finiteSourceFeatureCovariance_strictReferenceCandidate_le_one_div_64_on_shell_of_coreChord
    {n r : ℕ} (hr : r ≠ 0) (target : RealTrigPolynomial)
    (expansion H scoreRadius empiricalError : ℝ)
    (hlower : 0 < RealTrigPolynomial.initializationPostKickAnalyticCurveNetCoreChordLower
      n r H expansion scoreRadius)
    (hgrowth : postKickPopulationGaussianCanonicalLowerChordThreshold r ≤
      RealTrigPolynomial.initializationPostKickAnalyticCurveNetCoreChordLower
        n r H expansion scoreRadius)
    (hempirical : empiricalError ≤ 1 / 128)
    {environmentShell : Set
      (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n)}
    (hlowerChord : ∀ (e : NonAmplitudeEnvironment n r)
      (high : InitialAmplitudeEuclideanSpace n), (e, high) ∈ environmentShell →
      initializationPostFirstKickStrictFrozenHighSample e high ∈
        initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
          n r target expansion
            (RealTrigPolynomial.initializationPostKickAnalyticCurveNetCoreChordLower
              n r H expansion scoreRadius))
    (hcomparison : ∀ (e : NonAmplitudeEnvironment n r)
      (high : InitialAmplitudeEuclideanSpace n), (e, high) ∈ environmentShell →
      ‖finiteSourceFeatureCovariance
          (initializationPostFirstKickStrictReferenceCandidateFeatureMap target
            (etaKick n r expansion) e high) -
        postKickPopulationGaussianCovarianceOperator hr
          (initializationPostFirstKickHiddenCurveContinuousMap target expansion
            (initializationPostFirstKickStrictFrozenHighSample e high))‖ ≤
        empiricalError) :
    ∀ (e : NonAmplitudeEnvironment n r) (high : InitialAmplitudeEuclideanSpace n),
      (e, high) ∈ environmentShell →
      ‖finiteSourceFeatureCovariance
        (initializationPostFirstKickStrictReferenceCandidateFeatureMap target
          (etaKick n r expansion) e high)‖ ≤ 1 / 64 := by
  exact finiteSourceFeatureCovariance_strictReferenceCandidate_le_one_div_64_on_shell
    hr target expansion hlower hgrowth hempirical hlowerChord hcomparison

end

end MMNNTrain
