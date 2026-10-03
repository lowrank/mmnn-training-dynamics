import MMNNTrain.Initialization.EntryKick.Reference.InitializationPostKickStrictReferenceCandidateProjectedEnergyGlobalTail
import MMNNTrain.Initialization.EntryKick.Reference.InitializationPostKickStrictReferenceHilbertShellRedundancy

/-!
# Scalar schedule for the sharp conditional Gaussian entry field

The localized covariance radius tends to zero while the normalized trace
stays bounded.  This file chooses the ridge and Chernoff threshold explicitly
and verifies the constants needed for the manuscript radius `2 / 3`.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- Ridge used in the sharp reference-field tail. -/
def sharpEntryReferenceRidge (covarianceBound : ℝ) : ℝ :=
  Real.sqrt covarianceBound

/-- Resolvent-energy threshold corresponding to reference radius `2 / 3`. -/
def sharpEntryReferenceEnergyThreshold (covarianceBound : ℝ) : ℝ :=
  (4 / 9 : ℝ) / (covarianceBound + sharpEntryReferenceRidge covarianceBound)

/-- The square-root ridge simultaneously satisfies the eighth-domain, the
exact norm-transfer budget, and a genuinely decaying Chernoff exponent. -/
theorem sharpEntryReferenceGaussian_scalar_schedule
    {covarianceBound : ℝ} (hcovariance : 0 < covarianceBound)
    (hsmall : covarianceBound ≤ 1 / 64) :
    let mu := sharpEntryReferenceRidge covarianceBound
    let threshold := sharpEntryReferenceEnergyThreshold covarianceBound
    0 < mu ∧
      (covarianceBound / mu) / 3 ≤ 1 / 8 ∧
      (covarianceBound + mu) * threshold ≤ (2 / 3 : ℝ) ^ 2 ∧
      -(threshold / 2) + (4 / 21 : ℝ) * mu⁻¹ ≤
        -(1 / (200 * mu)) := by
  let mu := sharpEntryReferenceRidge covarianceBound
  let threshold := sharpEntryReferenceEnergyThreshold covarianceBound
  have hmu : 0 < mu := by
    simpa only [mu, sharpEntryReferenceRidge] using Real.sqrt_pos.2 hcovariance
  have hmu_sq : mu ^ 2 = covarianceBound := by
    simpa only [mu, sharpEntryReferenceRidge] using Real.sq_sqrt hcovariance.le
  have hmu_le : mu ≤ 1 / 8 := by
    dsimp only [mu, sharpEntryReferenceRidge]
    apply Real.sqrt_le_iff.mpr
    constructor
    · norm_num
    · norm_num at hsmall ⊢
      exact hsmall
  have hcovariance_eq : covarianceBound = mu * mu := by
    nlinarith [hmu_sq]
  have hsum : 0 < covarianceBound + mu := add_pos hcovariance hmu
  refine ⟨hmu, ?_, ?_, ?_⟩
  · change (covarianceBound / mu) / 3 ≤ 1 / 8
    rw [hcovariance_eq]
    field_simp [ne_of_gt hmu]
    nlinarith
  · change (covarianceBound + mu) *
        ((4 / 9 : ℝ) / (covarianceBound + mu)) ≤ (2 / 3 : ℝ) ^ 2
    field_simp [ne_of_gt hsum]
    norm_num
  · change -(((4 / 9 : ℝ) / (covarianceBound + mu)) / 2) +
        (4 / 21 : ℝ) * mu⁻¹ ≤ -(1 / (200 * mu))
    rw [hcovariance_eq]
    have hmu_ne : mu ≠ 0 := ne_of_gt hmu
    have hmu_one_pos : 0 < mu + 1 := by linarith
    have hdenom : 0 < mu * (mu + 1) := mul_pos hmu hmu_one_pos
    have hcoeff : (4 / 21 : ℝ) + 1 / 200 ≤ 16 / 81 := by norm_num
    have hrecip : 16 / 81 / mu ≤
        (2 / 9 : ℝ) / (mu * (mu + 1)) := by
      apply (div_le_div_iff₀ hmu hdenom).2
      nlinarith
    have htarget : (4 / 21 : ℝ) / mu + 1 / (200 * mu) ≤
        (2 / 9 : ℝ) / (mu * (mu + 1)) := by
      calc
        (4 / 21 : ℝ) / mu + 1 / (200 * mu) =
            ((4 / 21 : ℝ) + 1 / 200) / mu := by field_simp
        _ ≤ (16 / 81 : ℝ) / mu :=
          div_le_div_of_nonneg_right hcoeff hmu.le
        _ ≤ (2 / 9 : ℝ) / (mu * (mu + 1)) := hrecip
    have hthresholdHalf :
        ((4 / 9 : ℝ) / (mu * (mu + 1))) / 2 =
          (2 / 9 : ℝ) / (mu * (mu + 1)) := by
      ring
    rw [show mu * mu + mu = mu * (mu + 1) by ring, hthresholdHalf]
    rw [inv_eq_one_div]
    rw [show (4 / 21 : ℝ) * (1 / mu) = (4 / 21 : ℝ) / mu by ring]
    linarith

/-- The energy threshold for the half-ridge event, where the actual resolvent
uses half the reference ridge. -/
def sharpEntryReferenceHalfRidgeEnergyThreshold (covarianceBound : ℝ) : ℝ :=
  (4 / 9 : ℝ) /
    (covarianceBound + sharpEntryReferenceRidge covarianceBound / 2)

/-- Calibrate the localized Chernoff tail at the half-ridge resolvent scale.
The smaller covariance cutoff compensates for the doubled resolvent term. -/
theorem sharpEntryReferenceHalfRidgeGaussian_scalar_schedule
    {covarianceBound : ℝ} (hcovariance : 0 < covarianceBound)
    (hsmall : covarianceBound ≤ 1 / 256) :
    let mu := sharpEntryReferenceRidge covarianceBound
    let threshold := sharpEntryReferenceHalfRidgeEnergyThreshold covarianceBound
    0 < mu ∧
      (covarianceBound / (mu / 2)) / 3 ≤ 1 / 8 ∧
      (covarianceBound + mu / 2) * threshold ≤ (2 / 3 : ℝ) ^ 2 ∧
      -(threshold / 2) + (4 / 21 : ℝ) * (mu / 2)⁻¹ ≤ -(1 / (200 * mu)) := by
  let mu := sharpEntryReferenceRidge covarianceBound
  let threshold := sharpEntryReferenceHalfRidgeEnergyThreshold covarianceBound
  have hmu : 0 < mu := by
    simpa only [mu, sharpEntryReferenceRidge] using Real.sqrt_pos.2 hcovariance
  have hmu_sq : mu ^ 2 = covarianceBound := by
    simpa only [mu, sharpEntryReferenceRidge] using Real.sq_sqrt hcovariance.le
  have hmu_le : mu ≤ 1 / 16 := by
    dsimp only [mu, sharpEntryReferenceRidge]
    apply Real.sqrt_le_iff.mpr
    constructor
    · norm_num
    · norm_num at hsmall ⊢
      exact hsmall
  have hcovariance_eq : covarianceBound = mu * mu := by
    nlinarith [hmu_sq]
  have hsum : 0 < covarianceBound + mu / 2 := add_pos hcovariance (by linarith)
  have hdenPos : 0 < 1 + 2 * mu := by positivity
  have hdenUpper : 1 + 2 * mu ≤ 9 / 8 := by nlinarith [hmu_le]
  have hrecip : (8 / 9 : ℝ) ≤ (1 + 2 * mu)⁻¹ := by
    simpa using one_div_le_one_div_of_le hdenPos hdenUpper
  have hcoef : (8 / 21 : ℝ) + 1 / 200 ≤ 4 / (9 * (1 + 2 * mu)) := by
    calc
      (8 / 21 : ℝ) + 1 / 200 ≤ 32 / 81 := by norm_num
      _ = (4 / 9 : ℝ) * (8 / 9) := by norm_num
      _ ≤ (4 / 9 : ℝ) * (1 + 2 * mu)⁻¹ :=
        mul_le_mul_of_nonneg_left hrecip (by norm_num)
      _ = 4 / (9 * (1 + 2 * mu)) := by field_simp
  have hexponentSimple :
      -(4 / (9 * (1 + 2 * mu))) + 8 / 21 ≤ -1 / 200 := by
    linarith
  have hexponentRewrite :
      -(((4 / 9 : ℝ) / (mu * (1 + 2 * mu) / 2)) / 2) +
          (4 / 21 : ℝ) * (mu / 2)⁻¹ =
        (-(4 / (9 * (1 + 2 * mu))) + 8 / 21) / mu := by
    field_simp [ne_of_gt hmu, ne_of_gt hdenPos]
    ring
  refine ⟨hmu, ?_, ?_, ?_⟩
  · change (covarianceBound / (mu / 2)) / 3 ≤ 1 / 8
    rw [hcovariance_eq]
    field_simp [ne_of_gt hmu]
    nlinarith [hmu_le]
  · change (covarianceBound + mu / 2) *
        ((4 / 9 : ℝ) / (covarianceBound + mu / 2)) ≤ (2 / 3 : ℝ) ^ 2
    field_simp [ne_of_gt hsum]
    norm_num
  · change -(((4 / 9 : ℝ) /
        (covarianceBound + sharpEntryReferenceRidge covarianceBound / 2)) / 2) +
        (4 / 21 : ℝ) * (sharpEntryReferenceRidge covarianceBound / 2)⁻¹ ≤
          -(1 / (200 * sharpEntryReferenceRidge covarianceBound))
    rw [show sharpEntryReferenceRidge covarianceBound = mu by rfl]
    rw [hcovariance_eq]
    rw [show mu * mu + mu / 2 = mu * (1 + 2 * mu) / 2 by ring]
    rw [hexponentRewrite]
    calc
      (-(4 / (9 * (1 + 2 * mu))) + 8 / 21) / mu ≤
          (-1 / 200 : ℝ) / mu :=
        div_le_div_of_nonneg_right hexponentSimple hmu.le
      _ = -(1 / (200 * mu)) := by field_simp [ne_of_gt hmu]

/-- A wider reference ridge still admits a logarithmic Chernoff parameter
provided the localized covariance is at most one sixteenth of the ridge.
This is the scalar schedule needed when the capture ridge is fixed by the
stopped-dynamics exponents rather than by the shell covariance itself. -/
theorem sharpEntryReferenceHalfRidgeGaussian_scalar_schedule_of_covariance_dominated
    {covarianceBound mu ell : ℝ} (hcovariance : 0 < covarianceBound)
    (hmu : 0 < mu) (hell : 1 ≤ ell)
    (hdominated : covarianceBound ≤ mu / 16)
    (hlogCovariance : ell * covarianceBound ≤ 1 / 64) :
    let c := mu * ell
    let threshold := (4 / 9 : ℝ) / (covarianceBound + mu / 2)
    0 ≤ c ∧
      c * (covarianceBound / (mu / 2)) / 3 ≤ 1 / 8 ∧
      (covarianceBound + mu / 2) * threshold ≤ (2 / 3 : ℝ) ^ 2 ∧
      -(c * threshold / 2) + (4 / 21 : ℝ) * c * (mu / 2)⁻¹ ≤
        -(8 / 567 : ℝ) * ell := by
  let c := mu * ell
  let threshold := (4 / 9 : ℝ) / (covarianceBound + mu / 2)
  have hden : 0 < covarianceBound + mu / 2 := by positivity
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · change c * (covarianceBound / (mu / 2)) / 3 ≤ 1 / 8
    have hcancel : c * (covarianceBound / (mu / 2)) / 3 =
        (2 / 3 : ℝ) * ell * covarianceBound := by
      field_simp [ne_of_gt hmu] <;> ring
    rw [hcancel]
    nlinarith [hlogCovariance]
  · change (covarianceBound + mu / 2) *
        ((4 / 9 : ℝ) / (covarianceBound + mu / 2)) ≤ (2 / 3 : ℝ) ^ 2
    field_simp [ne_of_gt hden]
    norm_num
  · have hreciprocal : (32 / 81 : ℝ) / mu ≤
        (2 / 9 : ℝ) / (covarianceBound + mu / 2) := by
      apply (div_le_div_iff₀ hmu hden).2
      nlinarith [hdominated]
    have hnegative : -((2 / 9 : ℝ) / (covarianceBound + mu / 2)) ≤
        -((32 / 81 : ℝ) / mu) := neg_le_neg hreciprocal
    have hthreshold : threshold / 2 =
        (2 / 9 : ℝ) / (covarianceBound + mu / 2) := by
      change (((4 / 9 : ℝ) / (covarianceBound + mu / 2)) / 2) = _
      field_simp [ne_of_gt hden] <;> norm_num
    have hpositive : (4 / 21 : ℝ) * (mu / 2)⁻¹ = (8 / 21 : ℝ) / mu := by
      field_simp [ne_of_gt hmu] <;> norm_num
    have hexponent : -(threshold / 2) +
        (4 / 21 : ℝ) * (mu / 2)⁻¹ ≤ -(8 / 567 : ℝ) / mu := by
      rw [hthreshold, hpositive]
      have hconstant : -((32 / 81 : ℝ) / mu) + (8 / 21 : ℝ) / mu =
          -(8 / 567 : ℝ) / mu := by
          field_simp [ne_of_gt hmu] <;> norm_num
      have hshift := add_le_add_right hnegative ((8 / 21 : ℝ) / mu)
      have hshift' :
          -((2 / 9 : ℝ) / (covarianceBound + mu / 2)) +
            (8 / 21 : ℝ) / mu ≤
          -((32 / 81 : ℝ) / mu) + (8 / 21 : ℝ) / mu := by
        simpa [add_comm] using hshift
      exact hshift'.trans_eq hconstant
    have hell0 : 0 ≤ ell := by linarith
    have hscaled := mul_le_mul_of_nonneg_left hexponent
      (mul_nonneg hmu.le hell0)
    change -(c * threshold / 2) + (4 / 21 : ℝ) * c * (mu / 2)⁻¹ ≤
      -(8 / 567 : ℝ) * ell
    calc
      _ = c * (-(threshold / 2) + (4 / 21 : ℝ) * (mu / 2)⁻¹) := by ring
      _ ≤ c * (-(8 / 567 : ℝ) / mu) := by simpa only [c] using hscaled
      _ = -(8 / 567 : ℝ) * ell := by
        field_simp [ne_of_gt hmu] <;> ring

/-- The scalar choice inserted into the localized frozen-reference field
tail.  The resulting charge is explicit and tends to zero whenever the
localized covariance operator bound tends to zero. -/
theorem
    measure_initializationPostFirstKickStrictReferenceCandidateComplementNormTailEvent_inter_environmentHigh_le_canonical
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0) (eta tau : ℝ)
    (covarianceBound : ℝ) (hcovarianceBound : 0 < covarianceBound)
    (hsmall : covarianceBound ≤ 1 / 64)
    (A : Set (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n))
    (hA : MeasurableSet A)
    (hcovariance : ∀ (e : NonAmplitudeEnvironment n r)
      (high : InitialAmplitudeEuclideanSpace n), (e, high) ∈ A →
      ‖finiteSourceFeatureCovariance
        (initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e high)‖ ≤
          covarianceBound) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationPostFirstKickStrictReferenceCandidateComplementNormTailEvent
          target n r M eta tau (2 / 3) ∩
        {z | initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z ∈ A}) ≤
      ENNReal.ofReal
        (Real.exp (-(1 / (200 * sharpEntryReferenceRidge covarianceBound)))) := by
  let mu := sharpEntryReferenceRidge covarianceBound
  let threshold := sharpEntryReferenceEnergyThreshold covarianceBound
  obtain ⟨hmu, hhalf, hbudget, hexponent⟩ :=
    sharpEntryReferenceGaussian_scalar_schedule hcovarianceBound hsmall
  have htail :=
    measure_initializationPostFirstKickStrictReferenceCandidateComplementNormTailEvent_inter_environmentHigh_le
      (M := M) target hn eta tau hmu threshold (2 / 3) 1 covarianceBound
        (by norm_num) (by norm_num)
        A hA hcovariance (by simpa only [one_mul] using hhalf) hbudget
  apply htail.trans
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  simpa only [one_mul, mul_one, threshold] using hexponent

/-- The localized candidate ridge-energy tail at the half-ridge scale. This
is the exact Gaussian event used by the strict-reference half-ridge splice. -/
theorem
    measure_initializationPostFirstKickStrictReferenceCandidate_energyTail_inter_environmentHigh_le_halfRidge_canonical
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0) (eta tau : ℝ)
    (covarianceBound : ℝ) (hcovarianceBound : 0 < covarianceBound)
    (hsmall : covarianceBound ≤ 1 / 256)
    (A : Set (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n))
    (hA : MeasurableSet A)
    (hcovariance : ∀ (e : NonAmplitudeEnvironment n r)
      (high : InitialAmplitudeEuclideanSpace n), (e, high) ∈ A →
      ‖finiteSourceFeatureCovariance
        (initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e high)‖ ≤
          covarianceBound) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationActualStrictComplementCovarianceResolventEnergyEvent (M := M)
        (fun e high ↦
          initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e high)
        tau (sharpEntryReferenceRidge covarianceBound / 2)
          (div_pos (Real.sqrt_pos.2 hcovarianceBound) (by norm_num))
        (sharpEntryReferenceHalfRidgeEnergyThreshold covarianceBound) ∩
        {z | initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z ∈ A}) ≤
      ENNReal.ofReal
        (Real.exp (-(1 / (200 * sharpEntryReferenceRidge covarianceBound)))) := by
  let mu := sharpEntryReferenceRidge covarianceBound
  let threshold := sharpEntryReferenceHalfRidgeEnergyThreshold covarianceBound
  obtain ⟨hmu, hhalf, _hbudget, hexponent⟩ :=
    sharpEntryReferenceHalfRidgeGaussian_scalar_schedule hcovarianceBound hsmall
  have hmuHalf : 0 < mu / 2 := by
    dsimp only [mu]
    exact div_pos hmu (by norm_num)
  have htail :=
    initializationPostFirstKickStrictReferenceCandidate_energyTail_inter_environmentHigh_of_covarianceBound
      target (n := n) (r := r) (M := M) hn eta tau hmuHalf threshold 1 covarianceBound
      (by norm_num) A hA hcovariance (by simpa only [one_mul, mu] using hhalf)
  apply htail.trans
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  simpa only [one_mul, mul_one, mu, threshold,
    sharpEntryReferenceHalfRidgeEnergyThreshold, sharpEntryReferenceRidge] using hexponent

/-- Canonical half-ridge probability splice. It installs the square-root
covariance ridge and a calibrated energy threshold, leaving only the actual
shell, its covariance cap, and the other event charges to the caller. -/
theorem
    measureReal_inter_strictReferenceHalfRidgeGoodEvent_lower_of_candidateLocalizedEnergy_canonical
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau covarianceBound : ℝ}
    (hcovarianceBound : 0 < covarianceBound) (hsmall : covarianceBound ≤ 1 / 256)
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition target eta M tau
      (sharpEntryReferenceRidge covarianceBound) (Real.sqrt_pos.2 hcovarianceBound)
      shell dimensionBound covarianceError)
    (hreference : condition.referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta)
    (hn : n ≠ 0) (B A W H fullRadius complementRadius : ℝ)
    (good : Set (InitializationCoordinate n r → ℝ))
    (environmentHigh : Set (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n))
    (hEnvironmentHigh : MeasurableSet environmentHigh)
    (hcovariance : ∀ (e : NonAmplitudeEnvironment n r)
      (high : InitialAmplitudeEuclideanSpace n), (e, high) ∈ environmentHigh →
      ‖finiteSourceFeatureCovariance
        (initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e high)‖ ≤
          covarianceBound)
    {goodFailure complementFailure hilbertFailure : ℝ}
    (hgood : 1 - goodFailure ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real good)
    (hgoodEntry : good ⊆ fullEntryEvent n r B A W H)
    (hgoodEnvironment : good ⊆ {z | initializationActualStrictEnvironmentHigh
      (n := n) (r := r) M tau z ∈ environmentHigh})
    (hcomplement :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationActualStrictComplementSourceTailEvent n r M tau complementRadius) ≤
        complementFailure)
    (hhilbert :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationSourceInitialAmplitudeL2HilbertTailEvent n r fullRadius) ≤
        hilbertFailure) :
    1 - (goodFailure + complementFailure + hilbertFailure +
        Real.exp (-(1 / (200 * sharpEntryReferenceRidge covarianceBound)))) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (good ∩ initializationPostKickStrictReferenceHalfRidgeGoodEvent condition B A W H
          fullRadius complementRadius
          (sharpEntryReferenceHalfRidgeEnergyThreshold covarianceBound)) := by
  let mu := sharpEntryReferenceRidge covarianceBound
  let threshold := sharpEntryReferenceHalfRidgeEnergyThreshold covarianceBound
  obtain ⟨_hmu, hhalf, _hbudget, hexponent⟩ :=
    sharpEntryReferenceHalfRidgeGaussian_scalar_schedule hcovarianceBound hsmall
  have hcoreExponent :
      -(1 * threshold / 2) + (4 / 21 : ℝ) * 1 * (mu / 2)⁻¹ ≤
        -(1 / (200 * mu)) := by
    simpa only [one_mul, mul_one, mu, threshold,
      sharpEntryReferenceHalfRidgeEnergyThreshold, sharpEntryReferenceRidge] using hexponent
  have hcore :=
    measureReal_inter_strictReferenceHalfRidgeGoodEvent_lower_of_candidateLocalizedEnergy
      condition hreference hn B A W H fullRadius complementRadius threshold good
      environmentHigh hEnvironmentHigh 1 covarianceBound (by norm_num) hcovariance
      (by simpa only [one_mul, mu] using hhalf) hgood hgoodEntry hgoodEnvironment
      hcomplement hhilbert
  have hfailure := add_le_add_left (Real.exp_le_exp.mpr hcoreExponent)
    (goodFailure + complementFailure + hilbertFailure)
  have hleft :
      1 - (goodFailure + complementFailure + hilbertFailure +
          Real.exp (-(1 / (200 * mu)))) ≤
        1 - (goodFailure + complementFailure + hilbertFailure +
          Real.exp (-(1 * threshold / 2) + (4 / 21 : ℝ) * 1 * (mu / 2)⁻¹)) := by
    linarith
  simpa only [mu] using hleft.trans hcore

#print axioms sharpEntryReferenceHalfRidgeGaussian_scalar_schedule
#print axioms
  measure_initializationPostFirstKickStrictReferenceCandidate_energyTail_inter_environmentHigh_le_halfRidge_canonical
#print axioms
  measureReal_inter_strictReferenceHalfRidgeGoodEvent_lower_of_candidateLocalizedEnergy_canonical

end

end MMNNTrain
