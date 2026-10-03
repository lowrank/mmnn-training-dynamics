import MMNNTrain.Model.Operators.FiniteSourceRidgeQuadraticMeasurability
import MMNNTrain.Initialization.Reference.InitializationActualStrictComplementRidgeEnergyGlobalTail
import MMNNTrain.Initialization.EntryKick.Reference.InitializationPostKickStrictReferenceCandidateProjectedEnergyTail
import MMNNTrain.Initialization.Reference.InitializationFrozenHighScalarContinuity
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
The global strict-complement ridge-energy tail for the literal frozen-high
first-kick candidate.  Its only former global premise was pair-energy
measurability.  Finite source dimension reduces that premise to the already
continuous candidate feature columns and a measurable finite Gram inverse.

This is a concentration statement for the candidate reference field only.  It
does not compare the actual first kick to that field, reconstruct the literal
residual, or transport a covariance lower bound along gradient descent.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

private instance : IsFiniteMeasure normalizedIntervalMeasure :=
  ⟨by rw [normalizedIntervalMeasure_univ]; norm_num⟩

private instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

private instance : MeasurableSpace (Lp ℝ 2 normalizedIntervalMeasure) :=
  borel (Lp ℝ 2 normalizedIntervalMeasure)

private instance : BorelSpace (Lp ℝ 2 normalizedIntervalMeasure) := ⟨rfl⟩

private instance : SecondCountableTopology (Lp ℝ 2 normalizedIntervalMeasure) := by
  infer_instance

/-- The ordinary norm tail for the independent strict-complement field of
the literal frozen-high reference candidate. -/
def initializationPostFirstKickStrictReferenceCandidateComplementNormTailEvent
    (target : RealTrigPolynomial) (n r M : ℕ) (eta tau radius : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  {z | radius ≤ ‖initializationStrictHighReferenceComplementField
    (fun e high ↦
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e high)
    (nonAmplitudeEnvironmentTuple n r z) M tau
    (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖}

/-- The exposed frozen-high candidate's covariance-resolvent energy is Borel
in the environment/high pair and strict-complement source input. -/
theorem measurable_initializationPostFirstKickStrictReferenceCandidate_covarianceResolventEnergy
    (target : RealTrigPolynomial) {n r : ℕ} (eta : ℝ) {mu : ℝ} (hmu : 0 < mu) :
    Measurable (fun p :
      (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) ×
        InitialAmplitudeEuclideanSpace n ↦
      inner ℝ
        (finiteRankCovarianceResolvent
          (initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta p.1.1 p.1.2)
          mu hmu
          (initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta p.1.1 p.1.2
            p.2))
        (initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta p.1.1 p.1.2
          p.2)) := by
  let T : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n →
      InitialAmplitudeEuclideanSpace n →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
    fun eh ↦ initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta eh.1 eh.2
  change Measurable (fun p :
      (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) ×
        InitialAmplitudeEuclideanSpace n ↦
      inner ℝ (finiteRankCovarianceResolvent (T p.1) mu hmu (T p.1 p.2))
        (T p.1 p.2))
  refine measurable_uncurry_finiteRankCovarianceResolvent_rangeEnergy T hmu ?_
  intro k
  simpa only [T] using
    measurable_initializationPostFirstKickStrictReferenceCandidateFeatureMap_apply
      target eta (EuclideanSpace.basisFun (Fin n) ℝ k)

/-- The literal candidate now satisfies the global strict-complement
covariance-resolvent energy tail.  The exponent is the exact uniform
finite-source Chernoff charge `-mu * threshold / 2 + 1 / 3`. -/
theorem
  initializationPostFirstKickStrictReferenceCandidate_globalEnergyTail
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0) (eta tau : ℝ)
    {mu : ℝ} (hmu : 0 < mu) (threshold : ℝ) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationActualStrictComplementCovarianceResolventEnergyEvent
        (M := M)
        (fun e high ↦
          initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e high)
        tau mu hmu threshold) ≤
      ENNReal.ofReal (Real.exp (-(mu * threshold / 2) + mu * mu⁻¹ / 3)) := by
  apply measure_initializationActualStrictComplementCovarianceResolventEnergyEvent_le_exp
    (fun e high ↦
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e high)
    tau hmu threshold mu mu⁻¹ hn hmu.le
  · exact
      measurable_initializationPostFirstKickStrictReferenceCandidate_covarianceResolventEnergy
        target eta hmu
  · intro e high
    exact initializationPostFirstKickStrictReferenceCandidate_strictComplement_trace_le_inv
      target hn eta e high tau hmu
  · exact initializationPostFirstKickStrictReferenceCandidate_inv_trace_half_domain hmu

/-- The sharp concentration variant for the literal frozen-high candidate.
Its trace is still controlled by the universal `mu⁻¹` budget, but the
Chernoff half-domain is supplied by a separate spectral-radius estimate.
This permits a growing Chernoff parameter when shell localization makes the
largest covariance mode small. -/
theorem
  initializationPostFirstKickStrictReferenceCandidate_globalEnergyTail_of_eigenvalueBound
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0) (eta tau : ℝ)
    {mu : ℝ} (hmu : 0 < mu) (threshold c eigenvalueBound : ℝ)
    (hc : 0 ≤ c)
    (heigenvalue : ∀ (e : NonAmplitudeEnvironment n r)
      (high : InitialAmplitudeEuclideanSpace n) (k : Fin n),
      (initializationActualStrictComplementSourceSpectralDiagonalization
        (M := M)
        (initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e high)
        e tau hmu hn).eigenvalue k ≤ eigenvalueBound)
    (hhalf : c * eigenvalueBound / 3 ≤ 1 / 2) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationActualStrictComplementCovarianceResolventEnergyEvent
        (M := M)
        (fun e high ↦
          initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e high)
        tau mu hmu threshold) ≤
      ENNReal.ofReal (Real.exp (-(c * threshold / 2) + c * mu⁻¹ / 3)) := by
  apply
    measure_initializationActualStrictComplementCovarianceResolventEnergyEvent_le_exp_of_eigenvalueBound
      (fun e high ↦
        initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e high)
      tau hmu threshold c eigenvalueBound mu⁻¹ hn hc
  · exact
      measurable_initializationPostFirstKickStrictReferenceCandidate_covarianceResolventEnergy
        target eta hmu
  · exact heigenvalue
  · exact hhalf
  · intro e high
    exact initializationPostFirstKickStrictReferenceCandidate_strictComplement_trace_le_inv
      target hn eta e high tau hmu

/-- A uniform covariance operator-norm estimate supplies the separate
spectral-radius input automatically.  This is the manuscript-facing sharp
tail: shell localization enters only through `covarianceBound`, while the
trace remains controlled by the normalized feature mass. -/
theorem
  initializationPostFirstKickStrictReferenceCandidate_globalEnergyTail_of_covarianceBound
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0) (eta tau : ℝ)
    {mu : ℝ} (hmu : 0 < mu) (threshold c covarianceBound : ℝ)
    (hc : 0 ≤ c)
    (hcovariance : ∀ (e : NonAmplitudeEnvironment n r)
      (high : InitialAmplitudeEuclideanSpace n),
      ‖finiteSourceFeatureCovariance
        (initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e high)‖ ≤
          covarianceBound)
    (hhalf : c * (covarianceBound / mu) / 3 ≤ 1 / 2) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationActualStrictComplementCovarianceResolventEnergyEvent
        (M := M)
        (fun e high ↦
          initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e high)
        tau mu hmu threshold) ≤
      ENNReal.ofReal (Real.exp (-(c * threshold / 2) + c * mu⁻¹ / 3)) := by
  apply initializationPostFirstKickStrictReferenceCandidate_globalEnergyTail_of_eigenvalueBound
    target hn eta tau hmu threshold c (covarianceBound / mu) hc
  · intro e high k
    let T := initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e high
    let P := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
      (sourceActualCompressionStrictHighComplementMatrix (M := M) e tau)
    apply finiteSourceCovarianceResolventQuadraticSpectral_eigenvalue_le_covarianceBound_div
      T P hmu hn covarianceBound
    · simpa only [T, finiteSourceFeatureCovariance] using hcovariance e high
    · intro x
      change ‖(Matrix.toEuclideanLin
        (sourceActualCompressionStrictHighComplementMatrix (M := M) e tau)) x‖ ≤ ‖x‖
      exact norm_sourceActualCompressionStrictHighComplement_apply_le e tau x
  · exact hhalf

/-- Localized candidate concentration on a measurable exposed shell.  The
covariance operator cap is required only for reference curves in `A`, and no
probability is charged for `Aᶜ` because the conclusion is the joint event. -/
theorem
  initializationPostFirstKickStrictReferenceCandidate_energyTail_inter_environmentHigh_of_covarianceBound
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0) (eta tau : ℝ)
    {mu : ℝ} (hmu : 0 < mu) (threshold c covarianceBound : ℝ)
    (hc : 0 ≤ c)
    (A : Set (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n))
    (hA : MeasurableSet A)
    (hcovariance : ∀ (e : NonAmplitudeEnvironment n r)
      (high : InitialAmplitudeEuclideanSpace n), (e, high) ∈ A →
      ‖finiteSourceFeatureCovariance
        (initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e high)‖ ≤
          covarianceBound)
    (hhalf : c * (covarianceBound / mu) / 3 ≤ 1 / 8) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationActualStrictComplementCovarianceResolventEnergyEvent
          (M := M)
          (fun e high ↦
            initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e high)
          tau mu hmu threshold ∩
        {z | initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z ∈ A}) ≤
      ENNReal.ofReal
        (Real.exp (-(c * threshold / 2) + (4 / 21 : ℝ) * c * mu⁻¹)) := by
  apply
    measure_initializationActualStrictComplementCovarianceResolventEnergyEvent_inter_environmentHigh_le_exp_of_eigenvalueBound
      (fun e high ↦
        initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e high)
      tau hmu threshold c (covarianceBound / mu) mu⁻¹ hn hc A hA
  · exact
      measurable_initializationPostFirstKickStrictReferenceCandidate_covarianceResolventEnergy
        target eta hmu
  · intro e high he k
    let T := initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e high
    let P := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
      (sourceActualCompressionStrictHighComplementMatrix (M := M) e tau)
    apply finiteSourceCovarianceResolventQuadraticSpectral_eigenvalue_le_covarianceBound_div
      T P hmu hn covarianceBound
    · simpa only [T, finiteSourceFeatureCovariance] using hcovariance e high he
    · intro x
      change ‖(Matrix.toEuclideanLin
        (sourceActualCompressionStrictHighComplementMatrix (M := M) e tau)) x‖ ≤ ‖x‖
      exact norm_sourceActualCompressionStrictHighComplement_apply_le e tau x
  · exact hhalf
  · intro e high _
    exact initializationPostFirstKickStrictReferenceCandidate_strictComplement_trace_le_inv
      target hn eta e high tau hmu

/-- A covariance cap converts the candidate's ordinary field-norm tail into
its covariance-resolvent energy tail. -/
theorem initializationPostFirstKickStrictReferenceCandidateComplementNormTailEvent_subset_energy
    (target : RealTrigPolynomial) {n r M : ℕ} (eta tau : ℝ)
    {mu : ℝ} (hmu : 0 < mu) (threshold radius covarianceBound : ℝ)
    (hradius : 0 ≤ radius)
    (hcovariance : ∀ (e : NonAmplitudeEnvironment n r)
      (high : InitialAmplitudeEuclideanSpace n),
      ‖finiteSourceFeatureCovariance
        (initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e high)‖ ≤
          covarianceBound)
    (hbudget : (covarianceBound + mu) * threshold ≤ radius ^ 2) :
    initializationPostFirstKickStrictReferenceCandidateComplementNormTailEvent
        target n r M eta tau radius ⊆
      initializationActualStrictComplementCovarianceResolventEnergyEvent
        (M := M)
        (fun e high ↦
          initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e high)
        tau mu hmu threshold := by
  intro z hz
  let e := nonAmplitudeEnvironmentTuple n r z
  let xi := initializationStandardizedOutputAmplitudeEuclideanVector n r z
  let high := (sourceActualCompressionStrictHighProjectionMatrix (M := M) e tau).toEuclideanLin xi
  let complement :=
    (sourceActualCompressionStrictHighComplementMatrix (M := M) e tau).toEuclideanLin xi
  let T := initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e high
  have hcov : ‖T.comp (ContinuousLinearMap.adjoint T)‖ ≤ covarianceBound := by
    simpa only [T, finiteSourceFeatureCovariance] using hcovariance e high
  have hcovariance_nonneg : 0 ≤ covarianceBound :=
    (norm_nonneg (T.comp (ContinuousLinearMap.adjoint T))).trans hcov
  have hsum : 0 < covarianceBound + mu := add_pos_of_nonneg_of_pos hcovariance_nonneg hmu
  have hfield : radius ≤ ‖T complement‖ := by
    simpa only [initializationPostFirstKickStrictReferenceCandidateComplementNormTailEvent,
      initializationStrictHighReferenceComplementField, e, xi, high, complement, T,
      Set.mem_setOf_eq] using hz
  have hradius_sq : radius ^ 2 ≤ ‖T complement‖ ^ 2 :=
    (sq_le_sq₀ hradius (norm_nonneg _)).mpr hfield
  have hnormEnergy :=
    norm_sq_le_covarianceBound_add_mul_finiteRankCovarianceResolvent_quadratic
      T hmu hcov (T complement)
  have hscaled : (covarianceBound + mu) * threshold ≤
      (covarianceBound + mu) *
        inner ℝ (finiteRankCovarianceResolvent T mu hmu (T complement)) (T complement) :=
    hbudget.trans (hradius_sq.trans hnormEnergy)
  have henergy : threshold ≤
      inner ℝ (finiteRankCovarianceResolvent T mu hmu (T complement)) (T complement) :=
    le_of_mul_le_mul_left hscaled hsum
  simpa only [initializationActualStrictComplementCovarianceResolventEnergyEvent,
    initializationActualStrictComplementCovarianceResolventEnergyPairEvent,
    initializationActualStrictEnvironmentHigh, initializationActualStrictComplement,
    sourceActualCompressionStrictProjectedAmplitudePair_eq_toEuclideanLin,
    e, xi, high, complement, T, Set.mem_setOf_eq] using henergy

/-- The sharp global norm tail for the independent candidate field.  A shell
covariance cap controls concentration, while normalized feature mass controls
the trace; no Markov loss is paid at the fixed norm threshold. -/
theorem measure_initializationPostFirstKickStrictReferenceCandidateComplementNormTailEvent_le
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0) (eta tau : ℝ)
    {mu : ℝ} (hmu : 0 < mu)
    (threshold radius c covarianceBound : ℝ) (hradius : 0 ≤ radius) (hc : 0 ≤ c)
    (hcovariance : ∀ (e : NonAmplitudeEnvironment n r)
      (high : InitialAmplitudeEuclideanSpace n),
      ‖finiteSourceFeatureCovariance
        (initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e high)‖ ≤
          covarianceBound)
    (hhalf : c * (covarianceBound / mu) / 3 ≤ 1 / 2)
    (hbudget : (covarianceBound + mu) * threshold ≤ radius ^ 2) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationPostFirstKickStrictReferenceCandidateComplementNormTailEvent
        target n r M eta tau radius) ≤
      ENNReal.ofReal (Real.exp (-(c * threshold / 2) + c * mu⁻¹ / 3)) := by
  apply (measure_mono
    (initializationPostFirstKickStrictReferenceCandidateComplementNormTailEvent_subset_energy
      target eta tau hmu threshold radius covarianceBound hradius hcovariance hbudget)).trans
  exact initializationPostFirstKickStrictReferenceCandidate_globalEnergyTail_of_covarianceBound
    target hn eta tau hmu threshold c covarianceBound hc hcovariance hhalf

/-- Localized ordinary field-norm concentration on an exposed shell event.
This is the joint form used in the manuscript: covariance localization is
required only when the frozen reference belongs to the deterministic tube. -/
theorem measure_initializationPostFirstKickStrictReferenceCandidateComplementNormTailEvent_inter_environmentHigh_le
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0) (eta tau : ℝ)
    {mu : ℝ} (hmu : 0 < mu)
    (threshold radius c covarianceBound : ℝ) (hradius : 0 ≤ radius) (hc : 0 ≤ c)
    (A : Set (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n))
    (hA : MeasurableSet A)
    (hcovariance : ∀ (e : NonAmplitudeEnvironment n r)
      (high : InitialAmplitudeEuclideanSpace n), (e, high) ∈ A →
      ‖finiteSourceFeatureCovariance
        (initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e high)‖ ≤
          covarianceBound)
    (hhalf : c * (covarianceBound / mu) / 3 ≤ 1 / 8)
    (hbudget : (covarianceBound + mu) * threshold ≤ radius ^ 2) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationPostFirstKickStrictReferenceCandidateComplementNormTailEvent
          target n r M eta tau radius ∩
        {z | initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z ∈ A}) ≤
      ENNReal.ofReal
        (Real.exp (-(c * threshold / 2) + (4 / 21 : ℝ) * c * mu⁻¹)) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let environmentEvent :=
    {z : InitializationCoordinate n r → ℝ |
      initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z ∈ A}
  let energyEvent : Set (InitializationCoordinate n r → ℝ) :=
    initializationActualStrictComplementCovarianceResolventEnergyEvent
    (n := n) (r := r) (M := M)
    (fun (e : NonAmplitudeEnvironment n r) (high : InitialAmplitudeEuclideanSpace n) ↦
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e high)
    tau mu hmu threshold
  have hsubset :
      initializationPostFirstKickStrictReferenceCandidateComplementNormTailEvent
          target n r M eta tau radius ∩ environmentEvent ⊆
        energyEvent ∩ environmentEvent := by
    intro z hz
    refine ⟨?_, hz.2⟩
    let e := nonAmplitudeEnvironmentTuple n r z
    let xi := initializationStandardizedOutputAmplitudeEuclideanVector n r z
    let high := (sourceActualCompressionStrictHighProjectionMatrix (M := M) e tau).toEuclideanLin xi
    let complement :=
      (sourceActualCompressionStrictHighComplementMatrix (M := M) e tau).toEuclideanLin xi
    let T := initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e high
    have hAactual : (e, high) ∈ A := by
      simpa only [environmentEvent, initializationActualStrictEnvironmentHigh,
        sourceActualCompressionStrictProjectedAmplitudePair_eq_toEuclideanLin,
        e, xi, high, Set.mem_setOf_eq] using hz.2
    have hcov : ‖T.comp (ContinuousLinearMap.adjoint T)‖ ≤ covarianceBound := by
      simpa only [T, finiteSourceFeatureCovariance] using hcovariance e high hAactual
    have hcovariance_nonneg : 0 ≤ covarianceBound :=
      (norm_nonneg (T.comp (ContinuousLinearMap.adjoint T))).trans hcov
    have hsum : 0 < covarianceBound + mu := add_pos_of_nonneg_of_pos hcovariance_nonneg hmu
    have hfield : radius ≤ ‖T complement‖ := by
      simpa only [initializationPostFirstKickStrictReferenceCandidateComplementNormTailEvent,
        initializationStrictHighReferenceComplementField, e, xi, high, complement, T,
        Set.mem_setOf_eq] using hz.1
    have hradius_sq : radius ^ 2 ≤ ‖T complement‖ ^ 2 :=
      (sq_le_sq₀ hradius (norm_nonneg _)).mpr hfield
    have hnormEnergy :=
      norm_sq_le_covarianceBound_add_mul_finiteRankCovarianceResolvent_quadratic
        T hmu hcov (T complement)
    have hscaled : (covarianceBound + mu) * threshold ≤
        (covarianceBound + mu) *
          inner ℝ (finiteRankCovarianceResolvent T mu hmu (T complement)) (T complement) :=
      hbudget.trans (hradius_sq.trans hnormEnergy)
    have henergy : threshold ≤
        inner ℝ (finiteRankCovarianceResolvent T mu hmu (T complement)) (T complement) :=
      le_of_mul_le_mul_left hscaled hsum
    simpa only [energyEvent,
      initializationActualStrictComplementCovarianceResolventEnergyEvent,
      initializationActualStrictComplementCovarianceResolventEnergyPairEvent,
      initializationActualStrictEnvironmentHigh, initializationActualStrictComplement,
      sourceActualCompressionStrictProjectedAmplitudePair_eq_toEuclideanLin,
      e, xi, high, complement, T, Set.mem_setOf_eq] using henergy
  apply (measure_mono hsubset).trans
  exact
    initializationPostFirstKickStrictReferenceCandidate_energyTail_inter_environmentHigh_of_covarianceBound
      target hn eta tau hmu threshold c covarianceBound hc A hA hcovariance hhalf

end

end MMNNTrain
