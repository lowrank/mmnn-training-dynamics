import MMNNTrain.Initialization.EntryKick.Reference.InitializationPostKickStrictReferenceComplementEnergyTail
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryBounds
import MMNNTrain.Initialization.Reference.InitializationActualStrictHighSourceTail
import MMNNTrain.Initialization.EntryKick.Reference.InitializationPostKickStrictReferenceComplementErrorBound
import MMNNTrain.Initialization.Fields.Residual.InitializationResidualOffsetL2FullEntry
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationStandardizedAmplitudeNormBound
import MMNNTrain.Initialization.EntryKick.Fields.InitializationPostKickAnalyticCurveNetOperatorBound
import MMNNTrain.Initialization.EntryKick.Covariance.InitializationPostKickAnalyticCurveNetParametrixRidge

/-!
Full-entry bounds for the elementary terms of the strict-reference ridge
ledger.

The target resolvent energy, strict-high source field, frozen complementary
energy, and adaptive feature-map error require the substantive entry analysis.
The initial output bias and the two output-block corrections do not.  This
file records their direct deterministic full-entry bounds once, so a later
probability ledger need not rederive elementary residual-integral estimates.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- On full entry, the initial output-bias field in the canonical half-ridge
ledger is bounded by its ordinary output-bias threshold. -/
theorem fullEntryEvent_norm_initialOutputBias_oneL2_le
    {n r : ℕ} (B A W H : ℝ) (hB : 0 ≤ B)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H) :
    ‖(decodeInitialization z).2.outputBias • RealTrigPolynomial.oneL2‖ ≤ B := by
  have houtput := fullEntryEvent_decoded_outputBlock_bounds B A W H z hz
  rw [norm_smul, Real.norm_eq_abs]
  calc
    |(decodeInitialization z).2.outputBias| * ‖RealTrigPolynomial.oneL2‖ ≤
        B * ‖RealTrigPolynomial.oneL2‖ :=
      mul_le_mul_of_nonneg_right houtput.1 (norm_nonneg _)
    _ ≤ B * 1 := mul_le_mul_of_nonneg_left RealTrigPolynomial.norm_oneL2_le_one hB
    _ = B := by ring

/-- The output-bias correction after the first simultaneous population-gradient
kick is at most the step size times the full-entry residual envelope. -/
theorem fullEntryEvent_norm_initializationPostFirstKickOutputBiasCorrection_le
    {n r : ℕ} (B A W H : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) (eta : ℝ) :
    ‖initializationPostFirstKickOutputBiasCorrection target eta z‖ ≤
      |eta| * (B + (n : ℝ) * A + target.coefficientSum) := by
  let R : ℝ := B + (n : ℝ) * A + target.coefficientSum
  have hR : 0 ≤ R := by
    dsimp only [R]
    exact add_nonneg (add_nonneg hB (mul_nonneg (by positivity) hA))
      target.coefficientSum_nonneg
  have hresidual (y : ℝ) :
      |residual (decodeInitialization z).1 (decodeInitialization z).2 target.eval y| ≤ R := by
    simpa only [R] using
      fullEntryEvent_abs_decodedInitialization_residual_le B A W H hB hA z hz target y
  have hintegral :
      |∫ y, residual (decodeInitialization z).1 (decodeInitialization z).2 target.eval y
        ∂normalizedIntervalMeasure| ≤ R :=
    abs_integral_normalizedIntervalMeasure_le_of_abs_le hresidual
  unfold initializationPostFirstKickOutputBiasCorrection
  rw [norm_smul, Real.norm_eq_abs, abs_mul]
  calc
    |eta| * |∫ y, residual (decodeInitialization z).1 (decodeInitialization z).2 target.eval y
        ∂normalizedIntervalMeasure| * ‖RealTrigPolynomial.oneL2‖ ≤
        (|eta| * R) * ‖RealTrigPolynomial.oneL2‖ := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hintegral (abs_nonneg _)) (norm_nonneg _)
    _ ≤ (|eta| * R) * 1 :=
      mul_le_mul_of_nonneg_left RealTrigPolynomial.norm_oneL2_le_one
        (mul_nonneg (abs_nonneg _) hR)
    _ = |eta| * R := by ring

/-- The output-amplitude correction after the first simultaneous
population-gradient kick is at most the step size times `n` copies of the
same full-entry residual envelope. -/
theorem fullEntryEvent_norm_initializationPostFirstKickOutputAmplitudeCorrection_le
    {n r : ℕ} (B A W H : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) (eta : ℝ) :
    ‖initializationPostFirstKickOutputAmplitudeCorrection target eta z‖ ≤
      |eta| * ((n : ℝ) * (B + (n : ℝ) * A + target.coefficientSum)) := by
  let R : ℝ := B + (n : ℝ) * A + target.coefficientSum
  let updated := simultaneousStep (decodeInitialization z).2
    (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval) eta
  have hR : 0 ≤ R := by
    dsimp only [R]
    exact add_nonneg (add_nonneg hB (mul_nonneg (by positivity) hA))
      target.coefficientSum_nonneg
  have hresidual (y : ℝ) :
      |residual (decodeInitialization z).1 (decodeInitialization z).2 target.eval y| ≤ R := by
    simpa only [R] using
      fullEntryEvent_abs_decodedInitialization_residual_le B A W H hB hA z hz target y
  have hcoefficient (k : Fin n) :
      |∫ y, residual (decodeInitialization z).1 (decodeInitialization z).2 target.eval y *
        outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k y
          ∂normalizedIntervalMeasure| ≤ R := by
    apply abs_integral_normalizedIntervalMeasure_le_of_abs_le
    intro y
    rw [abs_mul]
    calc
      |residual (decodeInitialization z).1 (decodeInitialization z).2 target.eval y| *
          |outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k y| ≤ R * 1 :=
        mul_le_mul (hresidual y)
          (abs_outerFeature_le_one (decodeInitialization z).1 (decodeInitialization z).2 k y)
          (abs_nonneg _) hR
      _ = R := by ring
  have hsynthesis :
      ‖outerFeatureSynthesis (decodeInitialization z).1 updated (fun k =>
        ∫ y, residual (decodeInitialization z).1 (decodeInitialization z).2 target.eval y *
          outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k y
            ∂normalizedIntervalMeasure)‖ ≤ (n : ℝ) * R := by
    calc
      ‖outerFeatureSynthesis (decodeInitialization z).1 updated (fun k =>
          ∫ y, residual (decodeInitialization z).1 (decodeInitialization z).2 target.eval y *
            outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k y
              ∂normalizedIntervalMeasure)‖ ≤
          ∑ k, |∫ y, residual (decodeInitialization z).1 (decodeInitialization z).2 target.eval y *
            outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k y
              ∂normalizedIntervalMeasure| :=
        norm_outerFeatureSynthesis_le_sum_abs (decodeInitialization z).1 updated _
      _ ≤ ∑ _k : Fin n, R := Finset.sum_le_sum fun k _ => hcoefficient k
      _ = (n : ℝ) * R := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold initializationPostFirstKickOutputAmplitudeCorrection
  change ‖eta • outerFeatureSynthesis (decodeInitialization z).1 updated (fun k =>
    ∫ y, residual (decodeInitialization z).1 (decodeInitialization z).2 target.eval y *
      outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k y
        ∂normalizedIntervalMeasure)‖ ≤ |eta| * ((n : ℝ) * R)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hsynthesis (abs_nonneg _)

/-- The three elementary full-entry contributions to the canonical half-ridge
ledger have one explicit squared scalar upper bound.  The remaining four
ledger contributions are precisely the target ridge, frozen-complement
ridge, strict-high, and adaptive feature-map-error terms. -/
theorem fullEntryEvent_strictReferenceHalfRidgeLedger_ordinaryTerms_le
    {n r : ℕ} (B A W H : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) (eta : ℝ) :
    32 * ‖(decodeInitialization z).2.outputBias • RealTrigPolynomial.oneL2‖ ^ 2 +
      8 * ‖initializationPostFirstKickOutputBiasCorrection target eta z‖ ^ 2 +
        8 * ‖initializationPostFirstKickOutputAmplitudeCorrection target eta z‖ ^ 2 ≤
      32 * B ^ 2 +
        8 * (|eta| * (B + (n : ℝ) * A + target.coefficientSum)) ^ 2 +
          8 * (|eta| * ((n : ℝ) * (B + (n : ℝ) * A + target.coefficientSum))) ^ 2 := by
  have hbias := fullEntryEvent_norm_initialOutputBias_oneL2_le B A W H hB z hz
  have hbiasCorrection :=
    fullEntryEvent_norm_initializationPostFirstKickOutputBiasCorrection_le
      B A W H hB hA z hz target eta
  have hamplitudeCorrection :=
    fullEntryEvent_norm_initializationPostFirstKickOutputAmplitudeCorrection_le
      B A W H hB hA z hz target eta
  have hR : 0 ≤ B + (n : ℝ) * A + target.coefficientSum :=
    add_nonneg (add_nonneg hB (mul_nonneg (by positivity) hA))
      target.coefficientSum_nonneg
  have hbiasSq : ‖(decodeInitialization z).2.outputBias • RealTrigPolynomial.oneL2‖ ^ 2 ≤ B ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) hB).mpr hbias
  have hbiasCorrectionSq :
      ‖initializationPostFirstKickOutputBiasCorrection target eta z‖ ^ 2 ≤
        (|eta| * (B + (n : ℝ) * A + target.coefficientSum)) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg _) hR)).mpr hbiasCorrection
  have hamplitudeCorrectionSq :
      ‖initializationPostFirstKickOutputAmplitudeCorrection target eta z‖ ^ 2 ≤
        (|eta| * ((n : ℝ) * (B + (n : ℝ) * A + target.coefficientSum))) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (abs_nonneg _) (mul_nonneg (by positivity) hR))).mpr
      hamplitudeCorrection
  nlinarith

/-- On full entry, component bounds for the four non-elementary terms reduce
the literal canonical half-ridge ledger to one scalar inequality.  This is
the exact adapter for a future common good event: it needs only target ridge,
frozen-complement ridge, strict-high, and adaptive-error estimates. -/
theorem fullEntryEvent_initializationPostFirstKickStrictReferenceHalfRidgeLedger_le
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (B A W H : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (targetEnergy frozenEnergy strictHighBound errorBound : ℝ)
    (htarget : mu * inner ℝ
      (finiteRankCovarianceResolvent
        (initializationPostFirstKickStrictReferenceFeatureMapAt condition z)
        (mu / 2) (by linarith) target.evalL2) target.evalL2 ≤ targetEnergy)
    (hfrozen : mu * inner ℝ
      (finiteRankCovarianceResolvent
        (initializationPostFirstKickStrictReferenceFeatureMapAt condition z)
        (mu / 2) (by linarith)
        (initializationPostFirstKickStrictReferenceComplementField condition z))
        (initializationPostFirstKickStrictReferenceComplementField condition z) ≤ frozenEnergy)
    (hstrictHighBound : 0 ≤ strictHighBound)
    (hstrictHigh : ‖initializationPostFirstKickOutputStrictHighField target (M := M)
      eta tau z‖ ≤ strictHighBound)
    (herrorBound : 0 ≤ errorBound)
    (herror : ‖initializationPostFirstKickStrictComplementFieldError condition z‖ ≤ errorBound) :
    initializationPostFirstKickStrictReferenceHalfRidgeLedger condition z ≤
      16 * targetEnergy + 8 * frozenEnergy + 16 * strictHighBound ^ 2 +
        16 * errorBound ^ 2 + 32 * B ^ 2 +
          8 * (|eta| * (B + (n : ℝ) * A + target.coefficientSum)) ^ 2 +
            8 * (|eta| * ((n : ℝ) * (B + (n : ℝ) * A + target.coefficientSum))) ^ 2 := by
  have hord := fullEntryEvent_strictReferenceHalfRidgeLedger_ordinaryTerms_le
    B A W H hB hA z hz target eta
  have hstrictHighSq : ‖initializationPostFirstKickOutputStrictHighField target (M := M)
      eta tau z‖ ^ 2 ≤ strictHighBound ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) hstrictHighBound).mpr hstrictHigh
  have herrorSq : ‖initializationPostFirstKickStrictComplementFieldError condition z‖ ^ 2 ≤
      errorBound ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) herrorBound).mpr herror
  unfold initializationPostFirstKickStrictReferenceHalfRidgeLedger
  nlinarith

/-- The common entry event needed for the canonical half-ridge ledger.  Its
four non-elementary bounds are intentionally retained as named components so
their probability charges can be supplied separately and then intersected
without redoing the deterministic residual algebra. -/
noncomputable def initializationPostFirstKickStrictReferenceHalfRidgeComponentEvent
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (B A W H targetEnergy frozenEnergy strictHighBound errorBound : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  fullEntryEvent n r B A W H ∩
    {z | mu * inner ℝ
      (finiteRankCovarianceResolvent
        (initializationPostFirstKickStrictReferenceFeatureMapAt condition z)
        (mu / 2) (by linarith) target.evalL2) target.evalL2 ≤ targetEnergy} ∩
      {z | mu * inner ℝ
        (finiteRankCovarianceResolvent
          (initializationPostFirstKickStrictReferenceFeatureMapAt condition z)
          (mu / 2) (by linarith)
          (initializationPostFirstKickStrictReferenceComplementField condition z))
          (initializationPostFirstKickStrictReferenceComplementField condition z) ≤ frozenEnergy} ∩
        {z | ‖initializationPostFirstKickOutputStrictHighField target (M := M) eta tau z‖ ≤
          strictHighBound} ∩
          {z | ‖initializationPostFirstKickStrictComplementFieldError condition z‖ ≤ errorBound}

/-- A member of the named common component event is in the literal canonical
half-ridge ledger event as soon as its displayed scalar sum fits the chosen
budget. -/
theorem mem_initializationPostFirstKickStrictReferenceHalfRidgeLedgerEvent_of_memComponentEvent
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu zeta : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (B A W H targetEnergy frozenEnergy strictHighBound errorBound : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hbudget :
      16 * targetEnergy + 8 * frozenEnergy + 16 * strictHighBound ^ 2 +
        16 * errorBound ^ 2 + 32 * B ^ 2 +
          8 * (|eta| * (B + (n : ℝ) * A + target.coefficientSum)) ^ 2 +
            8 * (|eta| * ((n : ℝ) * (B + (n : ℝ) * A + target.coefficientSum))) ^ 2 ≤
      zeta ^ 2 / 2)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostFirstKickStrictReferenceHalfRidgeComponentEvent
      condition B A W H targetEnergy frozenEnergy strictHighBound errorBound) :
    z ∈ initializationPostFirstKickStrictReferenceHalfRidgeLedgerEvent condition zeta := by
  simp only [initializationPostFirstKickStrictReferenceHalfRidgeComponentEvent,
    Set.mem_inter_iff, Set.mem_setOf_eq] at hz
  rcases hz with ⟨⟨⟨⟨hentry, htarget⟩, hfrozen⟩, hstrictHigh⟩, herror⟩
  have hstrictHighBound : 0 ≤ strictHighBound := (norm_nonneg _).trans hstrictHigh
  have herrorBound : 0 ≤ errorBound := (norm_nonneg _).trans herror
  change initializationPostFirstKickStrictReferenceHalfRidgeLedger condition z ≤ zeta ^ 2 / 2
  exact (fullEntryEvent_initializationPostFirstKickStrictReferenceHalfRidgeLedger_le
    condition B A W H hB hA z hentry targetEnergy frozenEnergy strictHighBound errorBound
    htarget hfrozen hstrictHighBound hstrictHigh herrorBound herror).trans hbudget

/-- The uniform target-energy estimate removes the target component from a
future component-event membership proof. -/
theorem mem_initializationPostFirstKickStrictReferenceHalfRidgeComponentEvent_of_targetCoefficientBound
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (B A W H frozenEnergy strictHighBound errorBound : ℝ)
    {z : InitializationCoordinate n r → ℝ}
    (hentry : z ∈ fullEntryEvent n r B A W H)
    (hfrozen : mu * inner ℝ
      (finiteRankCovarianceResolvent
        (initializationPostFirstKickStrictReferenceFeatureMapAt condition z)
        (mu / 2) (by linarith)
        (initializationPostFirstKickStrictReferenceComplementField condition z))
        (initializationPostFirstKickStrictReferenceComplementField condition z) ≤
      frozenEnergy)
    (hstrictHigh : ‖initializationPostFirstKickOutputStrictHighField target (M := M)
      eta tau z‖ ≤ strictHighBound)
    (herror : ‖initializationPostFirstKickStrictComplementFieldError condition z‖ ≤ errorBound) :
    z ∈ initializationPostFirstKickStrictReferenceHalfRidgeComponentEvent condition B A W H
      (2 * target.coefficientSum ^ 2) frozenEnergy strictHighBound errorBound := by
  have htarget := initializationPostFirstKickStrictReference_targetRidgeEnergy_le_two_coefficientSum_sq
    condition z
  simp only [initializationPostFirstKickStrictReferenceHalfRidgeComponentEvent,
    Set.mem_inter_iff, Set.mem_setOf_eq]
  exact ⟨⟨⟨⟨hentry, htarget⟩, hfrozen⟩, hstrictHigh⟩, herror⟩

/-- The normalized post-kick output map is contractive, while the strict-high
source cutoff has singular value at least `tau`.  Together they convert the
existing source high-field tail into an output strict-high-field tail. -/
theorem norm_initializationPostFirstKickOutputStrictHighField_le_inv_tau_mul_sourceStrictHighField
    {n r M : ℕ} (target : RealTrigPolynomial) (hn : n ≠ 0) (eta tau : ℝ)
    (htau : 0 < tau) (z : InitializationCoordinate n r → ℝ) :
    ‖initializationPostFirstKickOutputStrictHighField target (M := M) eta tau z‖ ≤
      tau⁻¹ * ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
        (nonAmplitudeEnvironmentTuple n r z)
        ((sourceActualCompressionStrictHighProjectionMatrix (M := M)
          (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z))‖ := by
  let e : NonAmplitudeEnvironment n r := nonAmplitudeEnvironmentTuple n r z
  let xi : InitialAmplitudeEuclideanSpace n :=
    initializationStandardizedOutputAmplitudeEuclideanVector n r z
  let high : InitialAmplitudeEuclideanSpace n :=
    (sourceActualCompressionStrictHighProjectionMatrix (M := M) e tau).toEuclideanLin xi
  let T : InitialAmplitudeEuclideanSpace n →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
    initializationPostFirstKickOutputFeatureEuclideanSynthesis target eta z
  have hT : euclideanBasisHilbertSchmidtNorm T ≤ 1 := by
    dsimp only [T]
    exact euclideanBasisHilbertSchmidtNorm_normalizedOutputFeatureEuclideanSynthesis_le_one
      hn _ _
  have houtput : ‖T high‖ ≤ ‖high‖ := by
    calc
      ‖T high‖ ≤ ‖high‖ * euclideanBasisHilbertSchmidtNorm T :=
        norm_apply_le_norm_mul_euclideanBasisHilbertSchmidtNorm T high
      _ ≤ ‖high‖ * 1 :=
        mul_le_mul_of_nonneg_left hT (norm_nonneg _)
      _ = ‖high‖ := by ring
  let _ : FiniteDimensional ℝ (shiftedLegendreL2HilbertSubspace r M) :=
    finiteDimensional_shiftedLegendreL2HilbertSubspace r M
  let _ : CompleteSpace (shiftedLegendreL2HilbertSubspace r M) :=
    FiniteDimensional.complete ℝ (shiftedLegendreL2HilbertSubspace r M)
  have hcompression :
      ‖sourceShiftedLegendreL2HilbertEuclideanCompression e M high‖ ≤
        ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e high‖ := by
    rw [sourceShiftedLegendreL2HilbertEuclideanCompression_apply]
    exact (shiftedLegendreL2HilbertSubspace r M).norm_orthogonalProjectionOnto_apply_le _
  have hsource : tau * ‖high‖ ≤
      ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e high‖ :=
    (norm_sourceCompression_strictHighProjection_lower e tau xi).trans hcompression
  have hhigh : ‖high‖ ≤ tau⁻¹ *
      ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e high‖ := by
    have hdiv : ‖high‖ ≤
        ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e high‖ / tau := by
      apply (le_div_iff₀ htau).2
      simpa only [mul_comm] using hsource
    simpa only [div_eq_mul_inv, mul_comm] using hdiv
  change ‖T high‖ ≤ tau⁻¹ *
    ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e high‖
  exact houtput.trans hhigh

/-- The output strict-high bad event is charged by the existing full-source
and strict-complement source tails.  The post-kick feature map contributes no
new width factor because its normalized Hilbert--Schmidt norm is at most one. -/
theorem measure_initializationPostFirstKickOutputStrictHighField_badEvent_le
    {n r M : ℕ} (target : RealTrigPolynomial) (hn : n ≠ 0) (eta tau : ℝ)
    (htau : 0 < tau) (fullRadius complementRadius : ℝ) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | (fullRadius + complementRadius) / tau <
        ‖initializationPostFirstKickOutputStrictHighField target (M := M) eta tau z‖} ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationSourceInitialAmplitudeL2HilbertTailEvent n r
          fullRadius) +
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationActualStrictComplementSourceTailEvent n r M tau complementRadius) := by
  have hsubset :
      {z | (fullRadius + complementRadius) / tau <
        ‖initializationPostFirstKickOutputStrictHighField target (M := M) eta tau z‖} ⊆
        initializationActualStrictHighSourceTailEvent n r M tau
          (fullRadius + complementRadius) := by
    intro z hz
    have houtput :=
      norm_initializationPostFirstKickOutputStrictHighField_le_inv_tau_mul_sourceStrictHighField
        (M := M) target hn eta tau htau z
    change (fullRadius + complementRadius) / tau <
      ‖initializationPostFirstKickOutputStrictHighField target (M := M) eta tau z‖ at hz
    change fullRadius + complementRadius ≤
      ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
        (nonAmplitudeEnvironmentTuple n r z)
        ((sourceActualCompressionStrictHighProjectionMatrix (M := M)
          (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z))‖
    have hdiv : (fullRadius + complementRadius) / tau <
        tau⁻¹ * ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
          (nonAmplitudeEnvironmentTuple n r z)
          ((sourceActualCompressionStrictHighProjectionMatrix (M := M)
            (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z))‖ :=
      hz.trans_le houtput
    have hdiv' : (fullRadius + complementRadius) / tau <
        (‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
          (nonAmplitudeEnvironmentTuple n r z)
          ((sourceActualCompressionStrictHighProjectionMatrix (M := M)
            (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z))‖) / tau := by
      simpa only [div_eq_mul_inv, mul_comm] using hdiv
    exact (le_of_lt ((div_lt_div_iff_of_pos_right htau).mp hdiv'))
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | (fullRadius + complementRadius) / tau <
          ‖initializationPostFirstKickOutputStrictHighField target (M := M) eta tau z‖} ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationActualStrictHighSourceTailEvent n r M tau
            (fullRadius + complementRadius)) := measure_mono hsubset
    _ ≤ _ := measure_initializationActualStrictHighSourceTailEvent_le
      tau fullRadius complementRadius

/- The actual/reference error has the same economical source-tail split as the
strict-high field.  This adapter installs all pointwise inputs from full entry
and the two Hilbert source-tail exclusions, leaving only the displayed scalar
error budget for the later common-event ledger. -/
theorem norm_initializationPostFirstKickStrictComplementFieldError_le_of_fullEntry_sourceTails
    {n r M : ℕ} {target : RealTrigPolynomial} {tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)}
    {dimensionBound covarianceError : ℝ}
    (expansion : ℝ)
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target (etaKick n r expansion) M tau mu hmu shell dimensionBound covarianceError)
    (hreference : condition.referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target
        (etaKick n r expansion))
    (hn : n ≠ 0) (B A W H fullRadius complementRadius : ℝ)
    (hA : 0 ≤ A) (hW : 0 ≤ W) (z : InitializationCoordinate n r → ℝ)
    (hentry : z ∈ fullEntryEvent n r B A W H)
    (hfullTail : z ∉ initializationSourceInitialAmplitudeL2HilbertTailEvent n r
      fullRadius)
    (hcomplementTail : z ∉
      initializationActualStrictComplementSourceTailEvent n r M tau complementRadius) :
    ‖initializationPostFirstKickStrictComplementFieldError condition z‖ ≤
      ((n : ℝ) * A) *
        ((r : ℝ) * W *
          (Real.sqrt (r : ℝ) * |expansion| *
            (2 * complementRadius *
              (B + target.coefficientSum +
                2 * (fullRadius + complementRadius) + complementRadius)))) := by
  have hD : ‖initialResidualOffsetL2 (nonAmplitudeEnvironmentTuple n r z)
      target.eval target.continuous_eval‖ ≤ B + target.coefficientSum :=
    target.norm_initialResidualOffsetL2_le_fullEntry B A W H z hentry
  have hhigh_lt := norm_sourceInitialAmplitude_actualStrictHigh_lt_add_of_not_tails
    tau fullRadius complementRadius z hfullTail hcomplementTail
  have hH : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2‖ ≤
      fullRadius + complementRadius := hhigh_lt.le
  have hE : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationActualStrictComplement (n := n) (r := r) M tau z)‖ ≤
      complementRadius := by
    have htail := hcomplementTail
    change ¬ complementRadius ≤
      ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationActualStrictComplement (n := n) (r := r) M tau z)‖ at htail
    exact (lt_of_not_ge htail).le
  have hxi : ‖initializationStandardizedOutputAmplitudeEuclideanVector n r z‖ ≤
      (n : ℝ) * A :=
    norm_initializationStandardizedOutputAmplitudeEuclideanVector_le z hA
      (fun k ↦ (fullEntryEvent_decoded_outputBlock_bounds B A W H z hentry).2 k)
  have hamplitude : ‖initializationActualStrictComplement (n := n) (r := r) M tau z‖ ≤
      (n : ℝ) * A := by
    change ‖(sourceActualCompressionStrictHighComplementMatrix (M := M)
      (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ≤
      (n : ℝ) * A
    exact (norm_sourceActualCompressionStrictHighComplement_apply_le
      (nonAmplitudeEnvironmentTuple n r z) tau
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z)).trans hxi
  have hL : 0 ≤ (r : ℝ) * W := mul_nonneg (Nat.cast_nonneg _) hW
  have hrow : ∀ k : Fin n,
      ∑ i, |(decodeInitialization z).1.outerWeight k i| ≤ (r : ℝ) * W := by
    intro k
    calc
      (∑ i, |(decodeInitialization z).1.outerWeight k i|) ≤
          ∑ _i : Fin r, W := by
        apply Finset.sum_le_sum
        intro i _
        exact fullEntryEvent_decoded_outerWeight_bounds B A W H z hentry k i
      _ = (r : ℝ) * W := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have herr := norm_initializationPostFirstKickStrictComplementFieldError_le_of_candidate
    expansion condition hreference hn z (B + target.coefficientSum)
    (fullRadius + complementRadius) complementRadius ((r : ℝ) * W)
    hD hH hE hL hrow
  have hDnonneg : 0 ≤ B + target.coefficientSum := (norm_nonneg _).trans hD
  have hHnonneg : 0 ≤ fullRadius + complementRadius := (norm_nonneg _).trans hH
  have hEnonneg : 0 ≤ complementRadius := (norm_nonneg _).trans hE
  have hfactor : 0 ≤ (r : ℝ) * W *
      (Real.sqrt (r : ℝ) * |expansion| *
        (2 * complementRadius *
          (B + target.coefficientSum +
            2 * (fullRadius + complementRadius) + complementRadius))) := by
    positivity
  calc
    ‖initializationPostFirstKickStrictComplementFieldError condition z‖ ≤
        ‖initializationActualStrictComplement (n := n) (r := r) M tau z‖ *
          ((r : ℝ) * W *
            (Real.sqrt (r : ℝ) * |expansion| *
              (2 * complementRadius *
                ((B + target.coefficientSum) +
                  2 * (fullRadius + complementRadius) + complementRadius)))) := herr
    _ ≤ ((n : ℝ) * A) *
          ((r : ℝ) * W *
            (Real.sqrt (r : ℝ) * |expansion| *
              (2 * complementRadius *
                ((B + target.coefficientSum) +
                  2 * (fullRadius + complementRadius) + complementRadius)))) :=
      mul_le_mul_of_nonneg_right hamplitude hfactor
    _ = ((n : ℝ) * A) *
          ((r : ℝ) * W *
            (Real.sqrt (r : ℝ) * |expansion| *
              (2 * complementRadius *
                (B + target.coefficientSum +
                  2 * (fullRadius + complementRadius) + complementRadius)))) := by ring

/- The corresponding error failure event is contained in full-entry failure
or one of the two source tails.  This is an ENNReal measure splice; the three
terms remain explicit so the caller can insert the calibrated charges without
duplicating the pointwise error proof. -/
theorem measure_initializationPostFirstKickStrictComplementFieldError_badEvent_le_of_fullEntry_sourceTails
    {n r M : ℕ} {target : RealTrigPolynomial} {tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)}
    {dimensionBound covarianceError : ℝ}
    (expansion : ℝ)
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target (etaKick n r expansion) M tau mu hmu shell dimensionBound covarianceError)
    (hreference : condition.referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target
        (etaKick n r expansion))
    (hn : n ≠ 0) (B A W H fullRadius complementRadius : ℝ)
    (hA : 0 ≤ A) (hW : 0 ≤ W)
    (errorBound : ℝ)
    (herrorBound : errorBound = ((n : ℝ) * A) * ((r : ℝ) * W *
        (Real.sqrt (r : ℝ) * |expansion| *
          (2 * complementRadius *
            (B + target.coefficientSum +
              2 * (fullRadius + complementRadius) + complementRadius))))) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | errorBound <
          ‖initializationPostFirstKickStrictComplementFieldError condition z‖} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (fullEntryEvent n r B A W H)ᶜ +
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationSourceInitialAmplitudeL2HilbertTailEvent n r fullRadius) +
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationActualStrictComplementSourceTailEvent n r M tau complementRadius) := by
  rw [herrorBound]
  let bad : Set (InitializationCoordinate n r → ℝ) :=
    {z | ((n : ℝ) * A) * ((r : ℝ) * W *
      (Real.sqrt (r : ℝ) * |expansion| *
        (2 * complementRadius *
          (B + target.coefficientSum +
            2 * (fullRadius + complementRadius) + complementRadius)))) <
      ‖initializationPostFirstKickStrictComplementFieldError condition z‖}
  let failure : Set (InitializationCoordinate n r → ℝ) :=
    ((fullEntryEvent n r B A W H)ᶜ ∪
      initializationSourceInitialAmplitudeL2HilbertTailEvent n r fullRadius) ∪
        initializationActualStrictComplementSourceTailEvent n r M tau complementRadius
  have hsubset : bad ⊆ failure := by
    intro z hz
    change ((n : ℝ) * A) * ((r : ℝ) * W *
      (Real.sqrt (r : ℝ) * |expansion| *
        (2 * complementRadius *
          (B + target.coefficientSum +
            2 * (fullRadius + complementRadius) + complementRadius)))) <
      ‖initializationPostFirstKickStrictComplementFieldError condition z‖ at hz
    by_contra hnot
    have hnot' : z ∉ ((fullEntryEvent n r B A W H)ᶜ ∪
        initializationSourceInitialAmplitudeL2HilbertTailEvent n r fullRadius) ∧
        z ∉ initializationActualStrictComplementSourceTailEvent n r M tau complementRadius := by
      simpa only [failure, Set.mem_union, not_or] using hnot
    have hnotEntryOrFull : z ∉ (fullEntryEvent n r B A W H)ᶜ ∪
        initializationSourceInitialAmplitudeL2HilbertTailEvent n r fullRadius := hnot'.1
    have hnotEntry : z ∉ (fullEntryEvent n r B A W H)ᶜ := by
      intro hzbad
      exact hnotEntryOrFull (Or.inl hzbad)
    have hentry : z ∈ fullEntryEvent n r B A W H := not_not.mp hnotEntry
    have hnotFull : z ∉ initializationSourceInitialAmplitudeL2HilbertTailEvent n r fullRadius := by
      intro hzbad
      exact hnotEntryOrFull (Or.inr hzbad)
    have hnotComplement : z ∉
        initializationActualStrictComplementSourceTailEvent n r M tau complementRadius := by
      exact hnot'.2
    have herr := norm_initializationPostFirstKickStrictComplementFieldError_le_of_fullEntry_sourceTails
      expansion condition hreference hn B A W H fullRadius complementRadius hA hW z hentry
      hnotFull hnotComplement
    exact (not_lt_of_ge herr) hz
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | ((n : ℝ) * A) * ((r : ℝ) * W *
          (Real.sqrt (r : ℝ) * |expansion| *
            (2 * complementRadius *
              (B + target.coefficientSum +
                2 * (fullRadius + complementRadius) + complementRadius)))) <
          ‖initializationPostFirstKickStrictComplementFieldError condition z‖} ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) failure := by
      exact measure_mono (by simpa only [bad] using hsubset)
    _ ≤ (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          ((fullEntryEvent n r B A W H)ᶜ ∪
            initializationSourceInitialAmplitudeL2HilbertTailEvent n r fullRadius) +
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationActualStrictComplementSourceTailEvent n r M tau complementRadius) := by
      dsimp only [failure]
      exact measure_union_le _ _
    _ ≤ (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (fullEntryEvent n r B A W H)ᶜ +
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationSourceInitialAmplitudeL2HilbertTailEvent n r fullRadius) +
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationActualStrictComplementSourceTailEvent n r M tau complementRadius) := by
      calc
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
            ((fullEntryEvent n r B A W H)ᶜ ∪
              initializationSourceInitialAmplitudeL2HilbertTailEvent n r fullRadius) +
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
            (initializationActualStrictComplementSourceTailEvent n r M tau complementRadius) ≤
          ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
              (fullEntryEvent n r B A W H)ᶜ +
            (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
              (initializationSourceInitialAmplitudeL2HilbertTailEvent n r fullRadius)) +
          (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
              (initializationActualStrictComplementSourceTailEvent n r M tau complementRadius) :=
          add_le_add_left (measure_union_le _ _) _
        _ = _ := by rfl

/- The three surviving pointwise exclusions now assemble directly into the
canonical component event.  The target term is uniform, the strict-high term
comes from the same two source tails, and the complement-energy exclusion is
left in its natural conditional-Gaussian form. -/
theorem mem_initializationPostFirstKickStrictReferenceHalfRidgeComponentEvent_of_fullEntry_sourceTails_not_frozenEnergy
    {n r M : ℕ} {target : RealTrigPolynomial} {tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)}
    {dimensionBound covarianceError : ℝ}
    (expansion : ℝ)
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target (etaKick n r expansion) M tau mu hmu shell dimensionBound covarianceError)
    (hreference : condition.referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target
        (etaKick n r expansion))
    (hn : n ≠ 0) (B A W H fullRadius complementRadius threshold : ℝ)
    (hA : 0 ≤ A) (hW : 0 ≤ W) (htau : 0 < tau)
    {z : InitializationCoordinate n r → ℝ}
    (hentry : z ∈ fullEntryEvent n r B A W H)
    (hfullTail : z ∉ initializationSourceInitialAmplitudeL2HilbertTailEvent n r
      fullRadius)
    (hcomplementTail : z ∉
      initializationActualStrictComplementSourceTailEvent n r M tau complementRadius)
    (hfrozen : z ∉ initializationPostFirstKickStrictReferenceComplementRidgeEnergyEvent
      condition (mu / 2) (by linarith) threshold) :
    z ∈ initializationPostFirstKickStrictReferenceHalfRidgeComponentEvent condition
      B A W H (2 * target.coefficientSum ^ 2) (mu * threshold)
      ((fullRadius + complementRadius) / tau)
      (((n : ℝ) * A) * ((r : ℝ) * W *
        (Real.sqrt (r : ℝ) * |expansion| *
          (2 * complementRadius *
            (B + target.coefficientSum +
              2 * (fullRadius + complementRadius) + complementRadius))))) := by
  have hsourceHigh := norm_sourceInitialAmplitude_actualStrictHigh_lt_add_of_not_tails
    tau fullRadius complementRadius z hfullTail hcomplementTail
  have houtput :=
    norm_initializationPostFirstKickOutputStrictHighField_le_inv_tau_mul_sourceStrictHighField
      (M := M) target hn (etaKick n r expansion) tau htau z
  have hstrictHigh :
      ‖initializationPostFirstKickOutputStrictHighField target (M := M)
          (etaKick n r expansion) tau z‖ ≤
        (fullRadius + complementRadius) / tau := by
    calc
      ‖initializationPostFirstKickOutputStrictHighField target (M := M)
          (etaKick n r expansion) tau z‖ ≤
          tau⁻¹ * ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
            (nonAmplitudeEnvironmentTuple n r z)
            ((sourceActualCompressionStrictHighProjectionMatrix (M := M)
              (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z))‖ := houtput
      _ ≤ tau⁻¹ * (fullRadius + complementRadius) :=
        mul_le_mul_of_nonneg_left hsourceHigh.le (inv_nonneg.mpr htau.le)
      _ = (fullRadius + complementRadius) / tau := by
        simp only [div_eq_mul_inv, mul_comm]
  have herror :=
    norm_initializationPostFirstKickStrictComplementFieldError_le_of_fullEntry_sourceTails
      expansion condition hreference hn B A W H fullRadius complementRadius hA hW z hentry
      hfullTail hcomplementTail
  have hfrozen_lt : inner ℝ
      (finiteRankCovarianceResolvent
        (initializationPostFirstKickStrictReferenceFeatureMapAt condition z)
        (mu / 2) (by linarith)
        (initializationPostFirstKickStrictReferenceComplementField condition z))
        (initializationPostFirstKickStrictReferenceComplementField condition z) < threshold := by
    apply lt_of_not_ge
    intro hthreshold
    apply hfrozen
    change threshold ≤ _
    exact hthreshold
  have hfrozen_le : mu * inner ℝ
      (finiteRankCovarianceResolvent
        (initializationPostFirstKickStrictReferenceFeatureMapAt condition z)
        (mu / 2) (by linarith)
        (initializationPostFirstKickStrictReferenceComplementField condition z))
        (initializationPostFirstKickStrictReferenceComplementField condition z) ≤
      mu * threshold :=
    mul_le_mul_of_nonneg_left hfrozen_lt.le hmu.le
  simp only [initializationPostFirstKickStrictReferenceHalfRidgeComponentEvent,
    Set.mem_inter_iff, Set.mem_setOf_eq]
  exact ⟨⟨⟨⟨hentry,
    initializationPostFirstKickStrictReference_targetRidgeEnergy_le_two_coefficientSum_sq
      condition z⟩, hfrozen_le⟩, hstrictHigh⟩, herror⟩

/-- The complement-energy event already carrying the global conditional
Gaussian Chernoff tail supplies the frozen-energy component of the common
half-ridge ledger event.  This is a deterministic bridge; when the reference
is the literal frozen-high candidate, the existing tail theorem can charge
the excluded event directly. -/
theorem mem_initializationPostFirstKickStrictReferenceHalfRidgeComponentEvent_of_not_frozenEnergy
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (B A W H targetEnergy strictHighBound errorBound threshold : ℝ)
    {z : InitializationCoordinate n r → ℝ}
    (hentry : z ∈ fullEntryEvent n r B A W H)
    (htarget : mu * inner ℝ
      (finiteRankCovarianceResolvent
        (initializationPostFirstKickStrictReferenceFeatureMapAt condition z)
        (mu / 2) (by linarith) target.evalL2) target.evalL2 ≤ targetEnergy)
    (hstrictHigh : ‖initializationPostFirstKickOutputStrictHighField target (M := M) eta tau z‖ ≤
      strictHighBound)
    (herror : ‖initializationPostFirstKickStrictComplementFieldError condition z‖ ≤ errorBound)
    (hfrozen : z ∉ initializationPostFirstKickStrictReferenceComplementRidgeEnergyEvent
      condition (mu / 2) (by linarith) threshold) :
    z ∈ initializationPostFirstKickStrictReferenceHalfRidgeComponentEvent
      condition B A W H targetEnergy (mu * threshold) strictHighBound errorBound := by
  have hfrozen_lt : inner ℝ
      (finiteRankCovarianceResolvent
        (initializationPostFirstKickStrictReferenceFeatureMapAt condition z)
        (mu / 2) (by linarith)
        (initializationPostFirstKickStrictReferenceComplementField condition z))
        (initializationPostFirstKickStrictReferenceComplementField condition z) < threshold := by
    apply lt_of_not_ge
    intro hthreshold
    apply hfrozen
    change threshold ≤ _
    exact hthreshold
  have hfrozen_le : mu * inner ℝ
      (finiteRankCovarianceResolvent
        (initializationPostFirstKickStrictReferenceFeatureMapAt condition z)
        (mu / 2) (by linarith)
        (initializationPostFirstKickStrictReferenceComplementField condition z))
        (initializationPostFirstKickStrictReferenceComplementField condition z) ≤
      mu * threshold :=
    mul_le_mul_of_nonneg_left hfrozen_lt.le hmu.le
  simp only [initializationPostFirstKickStrictReferenceHalfRidgeComponentEvent,
    Set.mem_inter_iff, Set.mem_setOf_eq]
  exact ⟨⟨⟨⟨hentry, htarget⟩, hfrozen_le⟩, hstrictHigh⟩, herror⟩

/-- The concrete target parametrix, analytic-curve-net covariance event, and
existing full-entry/source-tail component bounds give the canonical ridge
reconstruction budget for the literal residual.  Scalar budget inequalities
and every failure event remain explicit; this is a deterministic assembly,
not a probability estimate. -/
theorem InitializationPostFirstKickStrictReferenceCondition.hasRidgeReconstructionBudget_of_targetParametrix_entryTails_and_frozenEnergy
    {n r M d L N : ℕ} {target : RealTrigPolynomial} {expansion tau mu zeta delta : ℝ}
    {shell : Set (InitializationCoordinate n r → ℝ)}
    {dimensionBound covarianceError : ℝ} {hmu : 0 < mu}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target (etaKick n r expansion) M tau mu hmu shell dimensionBound covarianceError)
    (hreference : condition.referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target
        (etaKick n r expansion))
    (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N)
    {B A W H step epsilon lower upper scale cutoff : ℝ}
    {fullRadius complementRadius : ℝ}
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hstep : 0 < step) (hepsilon : 0 ≤ epsilon)
    (hreach :
      2 * initializationPostFirstKickAnalyticTaylorCoefficientRadius
        n r B A W H target expansion ≤ step * L)
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale)
    (hcutoff : 0 ≤ cutoff) (htau : 0 < tau)
    {z : InitializationCoordinate n r → ℝ}
    (hzShell : z ∈ shell)
    (hzNet : z ∈ initializationPostKickAnalyticCurveNetGoodEvent
      n r d L N B A W H
        (initializationPostFirstKickAnalyticTaylorCoefficientRadius
          n r B A W H target expansion) step epsilon)
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper)
    (hcenteredEnergy : 0 < target.centeredTargetL2Energy)
    (hentry : z ∈ fullEntryEvent n r B A W H)
    (hfullTail : z ∉ initializationSourceInitialAmplitudeL2HilbertTailEvent n r
      fullRadius)
    (hcomplementTail : z ∉
      initializationActualStrictComplementSourceTailEvent n r M tau complementRadius)
    (threshold targetEnergy frozenEnergy strictHighBound errorBound : ℝ)
    (hparamBudget :
      initializationPostFirstKickStrictReferenceTargetParametrixRidgeEnergyBound
          target mu
          (target.initializationPostFirstKickTargetHardCutoffParametrixNormConstant
            hr expansion hlower hupper hscale hcutoff hzLower hzUpper)
          (target.initializationPostFirstKickTargetHardCutoffDefectConstant
              hr expansion hlower hupper hscale hcutoff hzLower hzUpper +
            (initializationPostKickAnalyticCurveNetOperatorError
                n r d L N B A W H step epsilon target expansion + covarianceError) *
              target.initializationPostFirstKickTargetHardCutoffParametrixNormConstant
                hr expansion hlower hupper hscale hcutoff hzLower hzUpper) ≤
        targetEnergy)
    (hfrozen : z ∉ initializationPostFirstKickStrictReferenceComplementRidgeEnergyEvent
      condition (mu / 2) (by linarith) threshold)
    (hfrozenBudget : mu * threshold ≤ frozenEnergy)
    (hstrictHighBudget : (fullRadius + complementRadius) / tau ≤
      strictHighBound)
    (herrorBudget :
      (((n : ℝ) * A) * ((r : ℝ) * W *
        (Real.sqrt (r : ℝ) * |expansion| *
          (2 * complementRadius *
            (B + target.coefficientSum +
              2 * (fullRadius + complementRadius) + complementRadius))))) ≤ errorBound)
    (hledgerBudget :
      16 * targetEnergy + 8 * frozenEnergy + 16 * strictHighBound ^ 2 +
        16 * errorBound ^ 2 + 32 * B ^ 2 +
          8 * (|etaKick n r expansion| *
            (B + (n : ℝ) * A + target.coefficientSum)) ^ 2 +
          8 * (|etaKick n r expansion| *
            ((n : ℝ) * (B + (n : ℝ) * A + target.coefficientSum))) ^ 2 ≤
        zeta ^ 2 / 2)
    (hzeta : 0 ≤ zeta) {residualUpper residualFloor : ℝ}
    (hresidualUpper : ‖initializationPostFirstKickOutputResidual target
      (etaKick n r expansion) z‖ ≤ residualUpper)
    (hfloor_nonneg : 0 ≤ residualFloor)
    (hresidualFloor : residualFloor ≤ ‖initializationPostFirstKickOutputResidual target
      (etaKick n r expansion) z‖)
    (hbudget : 2 * zeta * residualUpper + 2 * zeta ^ 2 ≤
      delta ^ 2 * residualFloor ^ 2) :
    condition.HasRidgeReconstructionBudget z delta := by
  have hpopulationError :
      ‖finiteSourceFeatureCovariance
          (initializationPostFirstKickOutputFeatureEuclideanSynthesis target
            (etaKick n r expansion) z) -
        postKickPopulationGaussianCovarianceOperator hr
          (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)‖ ≤
        initializationPostKickAnalyticCurveNetOperatorError
          n r d L N B A W H step epsilon target expansion := by
    have h := norm_initializationPostFirstKickOutputFeatureCovariance_sub_population_le_of_analyticCurveNet
      hn hr hN hB hA hW hH hstep hepsilon target expansion hreach hzNet
    rw [finiteSourceFeatureCovariance_initializationPostFirstKickOutputFeatureEuclideanSynthesis
      target hn]
    exact h
  have htarget := initializationPostFirstKickStrictReference_targetRidgeEnergy_le_targetParametrix
    condition hn hr expansion hlower hupper hscale hcutoff hzShell hzLower hzUpper
      hcenteredEnergy
      (initializationPostKickAnalyticCurveNetOperatorError
        n r d L N B A W H step epsilon target expansion) hpopulationError
  have hcomponents :=
    mem_initializationPostFirstKickStrictReferenceHalfRidgeComponentEvent_of_fullEntry_sourceTails_not_frozenEnergy
      expansion condition hreference hn B A W H fullRadius complementRadius threshold
      hA hW htau hentry hfullTail hcomplementTail hfrozen
  simp only [initializationPostFirstKickStrictReferenceHalfRidgeComponentEvent,
    Set.mem_inter_iff, Set.mem_setOf_eq] at hcomponents
  rcases hcomponents with ⟨⟨⟨⟨_, _⟩, hfrozenExact⟩, hstrictHighExact⟩, herrorExact⟩
  have hstrictHigh :
      ‖initializationPostFirstKickOutputStrictHighField target (M := M)
          (etaKick n r expansion) tau z‖ ≤ strictHighBound :=
    hstrictHighExact.trans hstrictHighBudget
  have herror :
      ‖initializationPostFirstKickStrictComplementFieldError condition z‖ ≤ errorBound :=
    herrorExact.trans herrorBudget
  have hcomponent :
      z ∈ initializationPostFirstKickStrictReferenceHalfRidgeComponentEvent condition
        B A W H targetEnergy frozenEnergy strictHighBound errorBound := by
    simp only [initializationPostFirstKickStrictReferenceHalfRidgeComponentEvent,
      Set.mem_inter_iff, Set.mem_setOf_eq]
    exact ⟨⟨⟨⟨hentry, htarget.trans hparamBudget⟩,
      hfrozenExact.trans hfrozenBudget⟩, hstrictHigh⟩, herror⟩
  have hledger :=
    mem_initializationPostFirstKickStrictReferenceHalfRidgeLedgerEvent_of_memComponentEvent
      condition B A W H targetEnergy frozenEnergy strictHighBound errorBound hB hA
      hledgerBudget hcomponent
  exact condition.hasRidgeReconstructionBudget_of_memHalfRidgeLedger
    hn hzeta hledger hresidualUpper hfloor_nonneg hresidualFloor hbudget

end

end MMNNTrain
