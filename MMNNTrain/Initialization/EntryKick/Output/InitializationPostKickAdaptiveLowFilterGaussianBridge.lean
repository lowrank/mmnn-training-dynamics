import MMNNTrain.Initialization.EntryKick.Reference.InitializationPostKickStrictReferenceComplementEnergyTail

/-!
# Conditional Gaussian quadratic charge in the adaptive low-filter estimate

The independent strict-complement amplitude is a centered Gaussian after
freezing the environment and strict-high amplitude.  The existing finite-source
Chernoff theorem controls its covariance-resolvent quadratic through the
effective-dimension trace and the unit spectral-radius bound.  This module
records the exact `3 U` energy threshold and `exp (-U / 2)` charge used in the
paper's low-filter split, including the joint-shell form.  It does not assert
that the shell itself is preserved by conditioning.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

namespace InitializationPostFirstKickStrictReferenceCondition

set_option maxHeartbeats 800000 in
/-- Shell-local concentration requires a trace bound only on a measurable
event of the exposed environment and high amplitude, not on every fiber.
The full-sample shell need not itself be preserved under conditioning. -/
theorem measure_adaptiveLowFilterGaussian_complement_energy_inter_shell_le_of_local_trace
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)}
    {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (hn : n ≠ 0) (threshold c traceBound : ℝ) (hc : 0 ≤ c)
    (hhalf : c / 3 ≤ 1 / 8)
    (A : Set (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n))
    (hA : MeasurableSet A)
    (hshell : ∀ z ∈ shell, initializationActualStrictEnvironmentHigh
      (n := n) (r := r) M tau z ∈ A)
    (htrace : ∀ e high, (e, high) ∈ A →
      (finiteSourceCovarianceResolventQuadraticMatrix (condition.referenceFeatureMap e high)
        ((condition.referenceFeatureMap e high).comp
          (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
            (sourceActualCompressionStrictHighComplementMatrix (M := M) e tau)))
        (mu / 2) (by linarith)).trace ≤ traceBound) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (shell ∩ initializationPostFirstKickStrictReferenceComplementRidgeEnergyEvent
        condition (mu / 2) (by linarith) threshold) ≤
      ENNReal.ofReal (Real.exp (-(c * threshold / 2) + (4 / 21 : ℝ) * c * traceBound)) := by
  let T : NonAmplitudeEnvironment n r → InitialAmplitudeEuclideanSpace n →
      InitialAmplitudeEuclideanSpace n →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
    condition.referenceFeatureMap
  let Tpair : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n →
      InitialAmplitudeEuclideanSpace n →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
    fun eh ↦ condition.referenceFeatureMap eh.1 eh.2
  have hhalfRidge : 0 < mu / 2 := by linarith
  have hmeas : Measurable (fun p :
      (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) ×
        InitialAmplitudeEuclideanSpace n ↦
      inner ℝ (finiteRankCovarianceResolvent (Tpair p.1) (mu / 2) hhalfRidge
        (Tpair p.1 p.2)) (Tpair p.1 p.2)) := by
    refine measurable_uncurry_finiteRankCovarianceResolvent_rangeEnergy Tpair hhalfRidge ?_
    intro k
    exact condition.measurable_referenceFeatureMap_apply
      (EuclideanSpace.basisFun (Fin n) ℝ k)
  have heigen : ∀ e high, (e, high) ∈ A → ∀ k : Fin n,
      (initializationActualStrictComplementSourceSpectralDiagonalization
        (M := M) (T e high) e tau hhalfRidge hn).eigenvalue k ≤ 1 := by
    intro e high _ k
    let P := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
      (sourceActualCompressionStrictHighComplementMatrix (M := M) e tau)
    have hP : ∀ x, ‖P x‖ ≤ ‖x‖ := by
      intro x
      exact norm_sourceActualCompressionStrictHighComplement_apply_le e tau x
    simpa only [T, P, initializationActualStrictComplementSourceSpectralDiagonalization,
      initializationActualStrictComplementCovarianceSourceMap] using
      finiteSourceCovarianceResolventQuadraticSpectral_eigenvalue_le_one_of_source_contraction
        (condition.referenceFeatureMap e high) P hhalfRidge hn hP k
  have htail :=
    measure_initializationActualStrictComplementCovarianceResolventEnergyEvent_inter_environmentHigh_le_exp_of_eigenvalueBound
      (M := M) T tau hhalfRidge threshold c 1 traceBound hn hc A hA hmeas heigen
      (by simpa using hhalf) htrace
  apply le_trans (measure_mono ?_) htail
  intro z hz
  refine ⟨?_, hshell z hz.1⟩
  simpa only [T, Set.mem_setOf_eq,
    initializationPostFirstKickStrictReferenceComplementRidgeEnergyEvent,
    initializationPostFirstKickStrictReferenceFeatureMapAt,
    initializationPostFirstKickStrictReferenceComplementField_apply,
    initializationActualStrictComplementCovarianceResolventEnergyEvent,
    initializationActualStrictComplementCovarianceResolventEnergyPairEvent,
    initializationActualStrictEnvironmentHigh, initializationActualStrictComplement,
    sourceActualCompressionStrictProjectedAmplitudePair_eq_toEuclideanLin] using hz.2

#print axioms
  measure_adaptiveLowFilterGaussian_complement_energy_inter_shell_le_of_local_trace

/-- A local trace budget `7 U / 8` gives the paper's `3 U` energy threshold
and `exp (-U / 2)` charge, without the coarse global inverse-ridge dimension. -/
theorem measureReal_adaptiveLowFilterGaussian_complement_energy_inter_shell_le_exp_of_local_trace
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)}
    {dimensionBound covarianceError U : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (hn : n ≠ 0)
    (A : Set (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n))
    (hA : MeasurableSet A)
    (hshell : ∀ z ∈ shell, initializationActualStrictEnvironmentHigh
      (n := n) (r := r) M tau z ∈ A)
    (htrace : ∀ e high, (e, high) ∈ A →
      (finiteSourceCovarianceResolventQuadraticMatrix (condition.referenceFeatureMap e high)
        ((condition.referenceFeatureMap e high).comp
          (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
            (sourceActualCompressionStrictHighComplementMatrix (M := M) e tau)))
        (mu / 2) (by linarith)).trace ≤ (7 / 8 : ℝ) * U) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      (shell ∩ initializationPostFirstKickStrictReferenceComplementRidgeEnergyEvent
        condition (mu / 2) (by linarith) (3 * U)) ≤ Real.exp (-U / 2) := by
  have h := condition.measure_adaptiveLowFilterGaussian_complement_energy_inter_shell_le_of_local_trace
    hn (3 * U) (3 / 8) ((7 / 8) * U) (by norm_num) (by norm_num)
    A hA hshell htrace
  rw [show -((3 / 8 : ℝ) * (3 * U) / 2) +
    (4 / 21 : ℝ) * (3 / 8) * ((7 / 8) * U) = -U / 2 by ring] at h
  rw [Measure.real]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
    (ENNReal.toReal_ofReal (Real.exp_pos _).le)

#print axioms
  measureReal_adaptiveLowFilterGaussian_complement_energy_inter_shell_le_exp_of_local_trace

/-- At the local trace bound itself, the complementary quadratic has an
exponentially small joint-shell tail. This uses the amplitude variance `1/3`
already built into the conditional Gaussian theorem; no global dimension
bound is substituted for the exposed-fiber trace. -/
theorem measureReal_adaptiveLowFilterGaussian_complement_energy_inter_shell_le_trace_exp
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)}
    {dimensionBound covarianceError S : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (hn : n ≠ 0)
    (A : Set (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n))
    (hA : MeasurableSet A)
    (hshell : ∀ z ∈ shell, initializationActualStrictEnvironmentHigh
      (n := n) (r := r) M tau z ∈ A)
    (htrace : ∀ e high, (e, high) ∈ A →
      (finiteSourceCovarianceResolventQuadraticMatrix (condition.referenceFeatureMap e high)
        ((condition.referenceFeatureMap e high).comp
          (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
            (sourceActualCompressionStrictHighComplementMatrix (M := M) e tau)))
        (mu / 2) (by linarith)).trace ≤ S) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      (shell ∩ initializationPostFirstKickStrictReferenceComplementRidgeEnergyEvent
        condition (mu / 2) (by linarith) S) ≤ Real.exp (-(13 / 112 : ℝ) * S) := by
  have h := condition.measure_adaptiveLowFilterGaussian_complement_energy_inter_shell_le_of_local_trace
    hn S (3 / 8) S (by norm_num) (by norm_num) A hA hshell htrace
  rw [show -((3 / 8 : ℝ) * S / 2) + (4 / 21 : ℝ) * (3 / 8) * S =
    -(13 / 112 : ℝ) * S by ring] at h
  rw [Measure.real]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
    (ENNReal.toReal_ofReal (Real.exp_pos _).le)

#print axioms
  measureReal_adaptiveLowFilterGaussian_complement_energy_inter_shell_le_trace_exp

/-- At the TeX concentration threshold `3 U`, the conditional Gaussian
strict-complement ridge energy has tail `exp (-U / 2)`.  The displayed
dimension hypothesis is the precise conversion from the reference
effective-dimension ledger to the trace at half ridge. -/
theorem measure_adaptiveLowFilterGaussian_complement_energy_le_exp
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)}
    {dimensionBound covarianceError U : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (hn : n ≠ 0) (hU : 0 < U)
    (hdimension : dimensionBound ≤ (3 / 2 : ℝ) * U) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationPostFirstKickStrictReferenceComplementRidgeEnergyEvent
        condition (mu / 2) (by linarith) (3 * U)) ≤
      ENNReal.ofReal (Real.exp (-U / 2)) := by
  have htail :=
    condition.measure_strictComplement_energy_le_exp_of_unit_spectralRadius
      hn (3 * U) 1 (by norm_num) (by norm_num)
  have htailExpBound :
      (initializationProbabilitySpace n r : Measure
        (InitializationCoordinate n r → ℝ))
        (initializationPostFirstKickStrictReferenceComplementRidgeEnergyEvent
          condition (mu / 2) (by linarith) (3 * U)) ≤
      ENNReal.ofReal
        (Real.exp (-(1 * (3 * U) / 2) + 1 * (2 * dimensionBound) / 3)) := by
    simpa only [Set.mem_setOf_eq,
      initializationPostFirstKickStrictReferenceComplementRidgeEnergyEvent,
      initializationPostFirstKickStrictReferenceFeatureMapAt,
      initializationPostFirstKickStrictReferenceComplementField_apply,
      initializationActualStrictComplementCovarianceResolventEnergyEvent,
      initializationActualStrictComplementCovarianceResolventEnergyPairEvent,
      initializationActualStrictEnvironmentHigh, initializationActualStrictComplement,
      sourceActualCompressionStrictProjectedAmplitudePair_eq_toEuclideanLin] using htail
  have hexponent :
      -(1 * (3 * U) / 2) + 1 * (2 * dimensionBound) / 3 ≤ -U / 2 := by
    nlinarith [hdimension]
  have htailFinal :
      (initializationProbabilitySpace n r : Measure
        (InitializationCoordinate n r → ℝ))
        (initializationPostFirstKickStrictReferenceComplementRidgeEnergyEvent
          condition (mu / 2) (by linarith) (3 * U)) ≤
      ENNReal.ofReal (Real.exp (-U / 2)) := by
    apply htailExpBound.trans
    apply ENNReal.ofReal_le_ofReal
    exact Real.exp_le_exp.mpr hexponent
  exact htailFinal

/-- The same conditional-Gaussian charge remains valid jointly with any
shell event: intersecting with the shell only
shrinks the already-integrated event.  This is the probability bookkeeping
needed when shell membership depends on the full sample. -/
theorem measureReal_adaptiveLowFilterGaussian_complement_energy_inter_shell_le_exp
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)}
    {dimensionBound covarianceError U : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (hn : n ≠ 0) (hU : 0 < U)
    (hdimension : dimensionBound ≤ (3 / 2 : ℝ) * U) :
    (initializationProbabilitySpace n r : Measure
      (InitializationCoordinate n r → ℝ)).real
      (shell ∩ initializationPostFirstKickStrictReferenceComplementRidgeEnergyEvent
        condition (mu / 2) (by linarith) (3 * U)) ≤ Real.exp (-U / 2) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) :=
    initializationProbabilitySpace n r
  let E := initializationPostFirstKickStrictReferenceComplementRidgeEnergyEvent
    condition (mu / 2) (by linarith) (3 * U)
  have htailENN : μ E ≤ ENNReal.ofReal (Real.exp (-U / 2)) := by
    simpa only [μ, E, Set.mem_setOf_eq,
      initializationPostFirstKickStrictReferenceComplementRidgeEnergyEvent,
      initializationPostFirstKickStrictReferenceFeatureMapAt,
      initializationPostFirstKickStrictReferenceComplementField_apply,
      initializationActualStrictComplementCovarianceResolventEnergyEvent,
      initializationActualStrictComplementCovarianceResolventEnergyPairEvent,
      initializationActualStrictEnvironmentHigh, initializationActualStrictComplement,
      sourceActualCompressionStrictProjectedAmplitudePair_eq_toEuclideanLin] using
      condition.measure_adaptiveLowFilterGaussian_complement_energy_le_exp
        hn hU hdimension
  have htailReal : μ.real E ≤ Real.exp (-U / 2) := by
    rw [Measure.real]
    calc
      (μ E).toReal ≤ (ENNReal.ofReal (Real.exp (-U / 2))).toReal :=
        (ENNReal.toReal_le_toReal (measure_ne_top μ E) ENNReal.ofReal_ne_top).mpr htailENN
      _ = Real.exp (-U / 2) := ENNReal.toReal_ofReal (Real.exp_pos _).le
  change μ.real (shell ∩ E) ≤ Real.exp (-U / 2)
  exact (measureReal_mono Set.inter_subset_right).trans htailReal

/-- At confidence parameter `x`, it suffices that the effective-dimension
scale dominates `2 x`.  This is the precise scalar obligation behind the
paper's choice `x = (D + 4) log log n` and the assertion `U_n / x → ∞`. -/
theorem measureReal_adaptiveLowFilterGaussian_complement_energy_inter_shell_le_exp_of_confidence
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)}
    {dimensionBound covarianceError U x : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (hn : n ≠ 0) (hU : 0 < U) (hdimension : dimensionBound ≤ (3 / 2 : ℝ) * U)
    (hconfidence : 2 * x ≤ U) :
    (initializationProbabilitySpace n r : Measure
      (InitializationCoordinate n r → ℝ)).real
      (shell ∩ initializationPostFirstKickStrictReferenceComplementRidgeEnergyEvent
        condition (mu / 2) (by linarith) (3 * U)) ≤ Real.exp (-x) := by
  calc
    _ ≤ Real.exp (-U / 2) :=
      measureReal_adaptiveLowFilterGaussian_complement_energy_inter_shell_le_exp
        condition hn hU hdimension
    _ ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)

#print axioms
  measure_adaptiveLowFilterGaussian_complement_energy_le_exp
#print axioms
  measureReal_adaptiveLowFilterGaussian_complement_energy_inter_shell_le_exp
#print axioms
  measureReal_adaptiveLowFilterGaussian_complement_energy_inter_shell_le_exp_of_confidence

end InitializationPostFirstKickStrictReferenceCondition

end

end MMNNTrain
