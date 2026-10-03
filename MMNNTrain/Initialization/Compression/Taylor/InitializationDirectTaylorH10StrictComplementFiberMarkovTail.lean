import MMNNTrain.Initialization.Reference.InitializationActualStrictComplementSourceFiberMarkovTail
import MMNNTrain.Initialization.Compression.Taylor.InitializationDirectTaylorH10ActualComplementHilbertSchmidt
import MMNNTrain.Initialization.Compression.Taylor.InitializationDirectTaylorH10StrictGaussianConditional

/-!
Conditional Markov tails for the full direct-Taylor `H^10` source complement.

The preceding module gives a deterministic rank-effective Hilbert--Schmidt
bound.  Here the pre-existing Gaussian second-moment/Markov theorem is
applied to the corresponding conditional strict-complement fiber.  Thus the
tail is a genuine conditional probability statement, without paying the
ambient amplitude dimension.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- The direct-Taylor `H^10` strict complement after the non-amplitude
environment and strict-high amplitude are exposed. -/
noncomputable def initializationDirectTaylorH10StrictEnvironmentHighComplementKernel
    (n r M : ℕ) (tau : ℝ) :
    Kernel (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n)
      (InitialAmplitudeEuclideanSpace n) :=
  Kernel.prodMkRight (InitialAmplitudeEuclideanSpace n)
    (initializationSourceDirectTaylorH10StrictProjectedAmplitudePairConditionalKernel
      n r M tau).snd

/-- The literal initialized direct-Taylor `H^10` strict complement. -/
noncomputable def initializationDirectTaylorH10StrictComplement
    (n r M : ℕ) (tau : ℝ) :
    (InitializationCoordinate n r → ℝ) → InitialAmplitudeEuclideanSpace n :=
  fun z ↦
    (sourceDirectTaylorH10StrictProjectedAmplitudePair
      (nonAmplitudeEnvironmentTuple n r z) M tau
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z)).snd

/-- The environment together with the direct-Taylor `H^10` strict-high
amplitude. -/
noncomputable def initializationDirectTaylorH10StrictEnvironmentHigh
    (n r M : ℕ) (tau : ℝ) :
    (InitializationCoordinate n r → ℝ) →
      NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n :=
  fun z ↦
    (nonAmplitudeEnvironmentTuple n r z,
      (sourceDirectTaylorH10StrictProjectedAmplitudePair
        (nonAmplitudeEnvironmentTuple n r z) M tau
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)).fst)

/-- The direct-Taylor `H^10` complement has its explicit conditional law
after the environment/high pair is exposed. -/
theorem initialization_directTaylorH10StrictComplement_hasCondDistrib_given_environment_high
    {n r : ℕ} (hn : n ≠ 0) (M : ℕ) (tau : ℝ) :
    HasCondDistrib
      (initializationDirectTaylorH10StrictComplement n r M tau)
      (initializationDirectTaylorH10StrictEnvironmentHigh n r M tau)
      (initializationDirectTaylorH10StrictEnvironmentHighComplementKernel n r M tau)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  change HasCondDistrib
    (fun z : InitializationCoordinate n r → ℝ ↦
      (sourceDirectTaylorH10StrictProjectedAmplitudePair
        (nonAmplitudeEnvironmentTuple n r z) M tau
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)).snd)
    (fun z : InitializationCoordinate n r → ℝ ↦
      (nonAmplitudeEnvironmentTuple n r z,
        (sourceDirectTaylorH10StrictProjectedAmplitudePair
          (nonAmplitudeEnvironmentTuple n r z) M tau
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)).fst))
    (Kernel.prodMkRight (InitialAmplitudeEuclideanSpace n)
      (initializationSourceDirectTaylorH10StrictProjectedAmplitudePairConditionalKernel
        n r M tau).snd)
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
  exact initialization_sourceDirectTaylorH10StrictHighComplement_hasCondDistrib_given_environment_high
    hn M tau

/-- The frozen full direct-Taylor `H^10` source has the standard Gaussian
Markov tail on its native strict complement. -/
theorem directTaylorH10Full_strictComplement_markov_of_hs
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r) (tau rho : ℝ)
    (hM : 10 ≤ M) {radius : ℝ} (hradius : 0 < radius)
    (hhs : euclideanBasisHilbertSchmidtNorm
      ((sourceInitialAmplitudeDirectTaylorFullH10JetEuclideanContinuousLinearMap e M hM).comp
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
          (sourceDirectTaylorH10StrictHighComplementMatrix e M tau))) ≤ rho) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      {z | radius ≤ ‖sourceInitialAmplitudeDirectTaylorFullH10JetEuclideanContinuousLinearMap e M hM
        ((sourceDirectTaylorH10StrictHighComplementMatrix e M tau).toEuclideanLin
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z))‖} ≤
      (1 / 3 : ℝ) * rho ^ 2 / radius ^ 2 := by
  let T : InitialAmplitudeEuclideanSpace n →L[ℝ] InitialAmplitudeH10JetHilbertField r :=
    (sourceInitialAmplitudeDirectTaylorFullH10JetEuclideanContinuousLinearMap e M hM).comp
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        (sourceDirectTaylorH10StrictHighComplementMatrix e M tau))
  change (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      {z | radius ≤ ‖T (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖} ≤ _
  exact measureReal_norm_apply_initializationStandardizedOutputAmplitude_ge_le_markov_of_hs
    hn T rho hradius hhs

private theorem measurable_initializationStandardizedOutputAmplitudeEuclideanVector_h10_tail
    (n r : ℕ) :
    Measurable (initializationStandardizedOutputAmplitudeEuclideanVector n r) := by
  have hphysical : Measurable (initializationOutputAmplitudeVector n r) := by
    change Measurable (fun z : InitializationCoordinate n r → ℝ ↦
      fun k ↦ z (.outputAmplitude k))
    exact measurable_pi_lambda _ fun k ↦ measurable_pi_apply _
  have hstandardized : Measurable (initializationStandardizedOutputAmplitudeVector n r) :=
    (initialAmplitudeStandardizationContinuousLinearMap n).continuous.measurable.comp hphysical
  exact (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.continuous.measurable.comp
    hstandardized

set_option maxHeartbeats 1000000 in
/-- Every direct-Taylor `H^10` environment/high fiber inherits the frozen
Markov estimate. -/
theorem initialization_directTaylorH10StrictComplement_fiber_markov_tail_of_hs
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (high : InitialAmplitudeEuclideanSpace n) (tau rho : ℝ) (hM : 10 ≤ M)
    {radius : ℝ} (hradius : 0 < radius)
    (hhs : euclideanBasisHilbertSchmidtNorm
      ((sourceInitialAmplitudeDirectTaylorFullH10JetEuclideanContinuousLinearMap e M hM).comp
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
          (sourceDirectTaylorH10StrictHighComplementMatrix e M tau))) ≤ rho) :
    initializationDirectTaylorH10StrictEnvironmentHighComplementKernel n r M tau (e, high)
      {u | radius ≤
        ‖sourceInitialAmplitudeDirectTaylorFullH10JetEuclideanContinuousLinearMap e M hM u‖} ≤
      ENNReal.ofReal ((1 / 3 : ℝ) * rho ^ 2 / radius ^ 2) := by
  let xi : (InitializationCoordinate n r → ℝ) → InitialAmplitudeEuclideanSpace n :=
    initializationStandardizedOutputAmplitudeEuclideanVector n r
  let B : Set (InitialAmplitudeEuclideanSpace n) :=
    {u | radius ≤
      ‖sourceInitialAmplitudeDirectTaylorFullH10JetEuclideanContinuousLinearMap e M hM u‖}
  have hxi : Measurable xi :=
    measurable_initializationStandardizedOutputAmplitudeEuclideanVector_h10_tail n r
  have hB : MeasurableSet B :=
    measurableSet_le measurable_const
      (continuous_norm.comp
        (sourceInitialAmplitudeDirectTaylorFullH10JetEuclideanContinuousLinearMap e M hM).continuous).measurable
  have hpair : Measurable (sourceDirectTaylorH10StrictProjectedAmplitudePair e M tau) :=
    by
      unfold sourceDirectTaylorH10StrictProjectedAmplitudePair
      apply Measurable.prodMk
      · exact (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
          (sourceDirectTaylorH10StrictHighProjectionMatrix e M tau)).continuous.measurable
      · exact (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
          (sourceDirectTaylorH10StrictHighComplementMatrix e M tau)).continuous.measurable
  have hfiber :
      initializationDirectTaylorH10StrictEnvironmentHighComplementKernel n r M tau (e, high) B =
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          {z | radius ≤
            ‖sourceInitialAmplitudeDirectTaylorFullH10JetEuclideanContinuousLinearMap e M hM
            ((sourceDirectTaylorH10StrictHighComplementMatrix e M tau).toEuclideanLin
              (xi z))‖} := by
    rw [initializationDirectTaylorH10StrictEnvironmentHighComplementKernel,
      Kernel.prodMkRight_apply, Kernel.snd_apply,
      initializationSourceDirectTaylorH10StrictProjectedAmplitudePairConditionalKernel_apply]
    rw [Measure.map_apply measurable_snd hB,
      Measure.map_apply hpair (measurable_snd hB),
      Measure.map_apply hxi (hpair (measurable_snd hB))]
    rfl
  rw [hfiber, ← MeasureTheory.ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal
    (directTaylorH10Full_strictComplement_markov_of_hs hn e tau rho hM hradius hhs)

/-- The deterministic direct-plus-remainder Hilbert--Schmidt bound supplies
the corresponding rank-effective fiber Markov tail without an extra premise. -/
theorem initialization_directTaylorH10StrictComplement_fiber_markov_tail
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (high : InitialAmplitudeEuclideanSpace n) (tau : ℝ) (hM : 10 ≤ M)
    (htau : 0 ≤ tau) {radius : ℝ} (hradius : 0 < radius) :
    initializationDirectTaylorH10StrictEnvironmentHighComplementKernel n r M tau (e, high)
      {u | radius ≤ ‖sourceInitialAmplitudeDirectTaylorFullH10JetEuclideanContinuousLinearMap e M hM
        u‖} ≤
      ENNReal.ofReal ((1 / 3 : ℝ) *
        (tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) +
          sourceInitialAmplitudeDirectTaylorRemainderH10JetOperatorHSNorm e M hM) ^ 2 /
          radius ^ 2) := by
  apply initialization_directTaylorH10StrictComplement_fiber_markov_tail_of_hs
    hn e high tau
    (tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) +
      sourceInitialAmplitudeDirectTaylorRemainderH10JetOperatorHSNorm e M hM) hM hradius
  exact directTaylorH10Full_strictComplement_hs_le e tau hM htau

end

end MMNNTrain
