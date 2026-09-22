import MMNNTrain.InitializationPostKickActualResidualStrictSourceSplit
import MMNNTrain.InitializationPostKickStrictReferenceCandidateProjectedEnergyGlobalTail
import MMNNTrain.InitializationPostKickStrictReferenceRidgeTransfer
import MMNNTrain.InitializationPostKickStrictReferenceCanonicalRidgeBudget

/-!
The frozen-reference complementary-field energy event.

The candidate field already has a global conditional Gaussian ridge-energy
tail.  This file transports that existing tail to the corresponding field in
an installed strict-reference condition when its feature map is the literal
frozen-high candidate.  It does not control the actual/reference field error,
the strict-high field, the target term, or the update corrections.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- The target/bias part of the residual needs only the target ridge energy
and the scalar initial output-bias norm at the canonical half ridge. -/
theorem mu_mul_initializationPostFirstKickTargetBiasResidual_referenceHalfRidge_le
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (z : InitializationCoordinate n r → ℝ) :
    mu * inner ℝ
      (finiteRankCovarianceResolvent
        (condition.referenceFeatureMap (nonAmplitudeEnvironmentTuple n r z)
          ((sourceActualCompressionStrictHighProjectionMatrix (M := M)
            (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z)))
        (mu / 2) (by linarith) (initializationPostFirstKickTargetBiasResidual target z))
      (initializationPostFirstKickTargetBiasResidual target z) ≤
      2 * mu * inner ℝ
        (finiteRankCovarianceResolvent
          (condition.referenceFeatureMap (nonAmplitudeEnvironmentTuple n r z)
            ((sourceActualCompressionStrictHighProjectionMatrix (M := M)
              (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z)))
          (mu / 2) (by linarith) target.evalL2) target.evalL2 +
        4 * ‖(decodeInitialization z).2.outputBias • RealTrigPolynomial.oneL2‖ ^ 2 := by
  simpa only [initializationPostFirstKickTargetBiasResidual] using
    finiteRankCovarianceHalfRidgeResolvent_quadratic_sub_le
      (condition.referenceFeatureMap (nonAmplitudeEnvironmentTuple n r z)
        ((sourceActualCompressionStrictHighProjectionMatrix (M := M)
          (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)))
      hmu ((decodeInitialization z).2.outputBias • RealTrigPolynomial.oneL2) target.evalL2

/-- The explicit scalar component ledger for the canonical half-ridge
quadratic of the literal post-kick residual. -/
noncomputable def initializationPostFirstKickStrictReferenceHalfRidgeLedger
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (z : InitializationCoordinate n r → ℝ) : ℝ :=
  16 * mu * inner ℝ
      (finiteRankCovarianceResolvent
        (initializationPostFirstKickStrictReferenceFeatureMapAt condition z)
        (mu / 2) (by linarith) target.evalL2) target.evalL2 +
    8 * mu * inner ℝ
      (finiteRankCovarianceResolvent
        (initializationPostFirstKickStrictReferenceFeatureMapAt condition z)
        (mu / 2) (by linarith)
        (initializationPostFirstKickStrictReferenceComplementField condition z))
      (initializationPostFirstKickStrictReferenceComplementField condition z) +
    32 * ‖(decodeInitialization z).2.outputBias • RealTrigPolynomial.oneL2‖ ^ 2 +
      16 * ‖initializationPostFirstKickOutputStrictHighField target (M := M) eta tau z‖ ^ 2 +
        16 * ‖initializationPostFirstKickStrictComplementFieldError condition z‖ ^ 2 +
          8 * ‖initializationPostFirstKickOutputBiasCorrection target eta z‖ ^ 2 +
            8 * ‖initializationPostFirstKickOutputAmplitudeCorrection target eta z‖ ^ 2

/-- The pointwise canonical half-ridge ledger event at a target quadratic
budget.  Its probability estimate is the remaining entry-side analytic tail. -/
noncomputable def initializationPostFirstKickStrictReferenceHalfRidgeLedgerEvent
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (zeta : ℝ) : Set (InitializationCoordinate n r → ℝ) :=
  {z | initializationPostFirstKickStrictReferenceHalfRidgeLedger condition z ≤ zeta ^ 2 / 2}

/-- The canonical half-ridge quadratic of the literal residual is reduced to
the target ridge energy, frozen-complement energy, and four ordinary norm
terms.  It is the deterministic analytic-tail ledger; no displayed component
bound is supplied here. -/
theorem mu_mul_initializationPostFirstKickOutputResidual_referenceHalfRidge_le_ledger
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (hn : n ≠ 0) (z : InitializationCoordinate n r → ℝ) :
    mu * inner ℝ
      (finiteRankCovarianceResolvent
        (initializationPostFirstKickStrictReferenceFeatureMapAt condition z)
        (mu / 2) (by linarith) (initializationPostFirstKickOutputResidual target eta z))
      (initializationPostFirstKickOutputResidual target eta z) ≤
      initializationPostFirstKickStrictReferenceHalfRidgeLedger condition z := by
  let T := initializationPostFirstKickStrictReferenceFeatureMapAt condition z
  let R := finiteRankCovarianceResolvent T (mu / 2) (by linarith)
  have hhalf : 0 < mu / 2 := by linarith
  have hledger := initializationPostFirstKickOutputResidual_quadratic_le_referenceComplementLedger
    condition R (finiteRankCovarianceResolvent_isSelfAdjoint T hhalf)
    (fun u ↦ finiteRankCovarianceResolvent_quadratic_nonneg T hhalf u) hn z
  have hscaled := mul_le_mul_of_nonneg_left hledger hmu.le
  have htargetBias :
      mu * inner ℝ (R (initializationPostFirstKickTargetBiasResidual target z))
          (initializationPostFirstKickTargetBiasResidual target z) ≤
        2 * mu * inner ℝ (R target.evalL2) target.evalL2 +
          4 * ‖(decodeInitialization z).2.outputBias • RealTrigPolynomial.oneL2‖ ^ 2 := by
    simpa only [T, R, initializationPostFirstKickStrictReferenceFeatureMapAt] using
      mu_mul_initializationPostFirstKickTargetBiasResidual_referenceHalfRidge_le condition z
  have hnorm (u : Lp ℝ 2 normalizedIntervalMeasure) :
      mu * inner ℝ (R u) u ≤ 2 * ‖u‖ ^ 2 := by
    have henergy := finiteRankCovarianceResolvent_quadratic_le_norm_sq T hhalf u
    calc
      mu * inner ℝ (R u) u = 2 * ((mu / 2) * inner ℝ (R u) u) := by ring
      _ ≤ 2 * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_left henergy (by norm_num)
  have hhigh := hnorm
    (initializationPostFirstKickOutputStrictHighField target (M := M) eta tau z)
  have herror := hnorm (initializationPostFirstKickStrictComplementFieldError condition z)
  have hbiasCorrection := hnorm (initializationPostFirstKickOutputBiasCorrection target eta z)
  have hamplitudeCorrection := hnorm
    (initializationPostFirstKickOutputAmplitudeCorrection target eta z)
  unfold initializationPostFirstKickStrictReferenceHalfRidgeLedger
  change mu * inner ℝ (R (initializationPostFirstKickOutputResidual target eta z))
      (initializationPostFirstKickOutputResidual target eta z) ≤
    16 * mu * inner ℝ (R target.evalL2) target.evalL2 +
      8 * mu * inner ℝ (R (initializationPostFirstKickStrictReferenceComplementField condition z))
        (initializationPostFirstKickStrictReferenceComplementField condition z) +
        32 * ‖(decodeInitialization z).2.outputBias • RealTrigPolynomial.oneL2‖ ^ 2 +
          16 * ‖initializationPostFirstKickOutputStrictHighField target (M := M) eta tau z‖ ^ 2 +
            16 * ‖initializationPostFirstKickStrictComplementFieldError condition z‖ ^ 2 +
              8 * ‖initializationPostFirstKickOutputBiasCorrection target eta z‖ ^ 2 +
                8 * ‖initializationPostFirstKickOutputAmplitudeCorrection target eta z‖ ^ 2
  linarith

/-- Membership in the explicit half-ridge ledger event supplies the canonical
reconstruction budget after the residual upper/floor and scalar budget inputs
have been established. -/
theorem InitializationPostFirstKickStrictReferenceCondition.hasRidgeReconstructionBudget_of_memHalfRidgeLedger
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu zeta : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (hn : n ≠ 0) {z : InitializationCoordinate n r → ℝ} {delta : ℝ}
    (hzeta : 0 ≤ zeta)
    (hz : z ∈ initializationPostFirstKickStrictReferenceHalfRidgeLedgerEvent condition zeta)
    {residualUpper residualFloor : ℝ}
    (hresidualUpper : ‖initializationPostFirstKickOutputResidual target eta z‖ ≤ residualUpper)
    (hfloor_nonneg : 0 ≤ residualFloor)
    (hresidualFloor : residualFloor ≤ ‖initializationPostFirstKickOutputResidual target eta z‖)
    (hbudget : 2 * zeta * residualUpper + 2 * zeta ^ 2 ≤ delta ^ 2 * residualFloor ^ 2) :
    condition.HasRidgeReconstructionBudget z delta := by
  change initializationPostFirstKickStrictReferenceHalfRidgeLedger condition z ≤ zeta ^ 2 / 2 at hz
  apply condition.hasRidgeReconstructionBudget_of_canonicalQuadraticBounds z delta hzeta
  · exact (mu_mul_initializationPostFirstKickOutputResidual_referenceHalfRidge_le_ledger
      condition hn z).trans hz
  · exact hresidualUpper
  · exact hfloor_nonneg
  · exact hresidualFloor
  · exact hbudget

/-- The ridge-energy failure event for the frozen complementary field selected
by a strict-reference condition. -/
noncomputable def initializationPostFirstKickStrictReferenceComplementRidgeEnergyEvent
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (rho : ℝ) (hrho : 0 < rho) (threshold : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  {z | threshold ≤ inner ℝ
    (finiteRankCovarianceResolvent
      (condition.referenceFeatureMap (nonAmplitudeEnvironmentTuple n r z)
        ((sourceActualCompressionStrictHighProjectionMatrix (M := M)
          (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)))
      rho hrho
      (initializationPostFirstKickStrictReferenceComplementField condition z))
    (initializationPostFirstKickStrictReferenceComplementField condition z)}

/-- When a strict-reference condition uses the literal frozen-high candidate,
its complementary-field ridge event is exactly the existing conditional
Gaussian candidate-energy event. -/
theorem initializationPostFirstKickStrictReferenceComplementRidgeEnergyEvent_eq_candidate
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (hreference : condition.referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta)
    (rho : ℝ) (hrho : 0 < rho) (threshold : ℝ) :
    initializationPostFirstKickStrictReferenceComplementRidgeEnergyEvent
      condition rho hrho threshold =
      initializationActualStrictComplementCovarianceResolventEnergyEvent (M := M)
        (fun e high ↦
          initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e high)
        tau rho hrho threshold := by
  ext z
  simp only [Set.mem_setOf_eq,
    initializationPostFirstKickStrictReferenceComplementRidgeEnergyEvent,
    initializationActualStrictComplementCovarianceResolventEnergyEvent,
    initializationActualStrictComplementCovarianceResolventEnergyPairEvent,
    initializationActualStrictEnvironmentHigh, initializationActualStrictComplement,
    initializationPostFirstKickStrictReferenceComplementField_apply,
    sourceActualCompressionStrictProjectedAmplitudePair_eq_toEuclideanLin]
  rw [hreference]

/-- The existing global candidate Chernoff estimate is therefore a tail for
the frozen complementary field in any installed candidate condition. -/
theorem measure_initializationPostFirstKickStrictReferenceComplementRidgeEnergyEvent_le_exp
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (hreference : condition.referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta)
    (hn : n ≠ 0) (rho : ℝ) (hrho : 0 < rho) (threshold : ℝ) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationPostFirstKickStrictReferenceComplementRidgeEnergyEvent
        condition rho hrho threshold) ≤
      ENNReal.ofReal (Real.exp (-(rho * threshold / 2) + rho * rho⁻¹ / 3)) := by
  rw [initializationPostFirstKickStrictReferenceComplementRidgeEnergyEvent_eq_candidate
    condition hreference]
  exact initializationPostFirstKickStrictReferenceCandidate_globalEnergyTail
    target hn eta tau hrho threshold

/-- Real-probability form of the frozen-complement Chernoff tail, ready for
the finite common-event union bound. -/
theorem measureReal_initializationPostFirstKickStrictReferenceComplementRidgeEnergyEvent_le_exp
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (hreference : condition.referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta)
    (hn : n ≠ 0) (rho : ℝ) (hrho : 0 < rho) (threshold : ℝ) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostFirstKickStrictReferenceComplementRidgeEnergyEvent
          condition rho hrho threshold) ≤
      Real.exp (-(rho * threshold / 2) + rho * rho⁻¹ / 3) := by
  have hENN := measure_initializationPostFirstKickStrictReferenceComplementRidgeEnergyEvent_le_exp
    condition hreference hn rho hrho threshold
  change ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationPostFirstKickStrictReferenceComplementRidgeEnergyEvent
        condition rho hrho threshold)).toReal ≤ _
  calc
    ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationPostFirstKickStrictReferenceComplementRidgeEnergyEvent
          condition rho hrho threshold)).toReal ≤
        (ENNReal.ofReal (Real.exp (-(rho * threshold / 2) + rho * rho⁻¹ / 3))).toReal :=
      (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hENN
    _ = Real.exp (-(rho * threshold / 2) + rho * rho⁻¹ / 3) :=
      ENNReal.toReal_ofReal (Real.exp_pos _).le

end

end MMNNTrain
