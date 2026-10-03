import MMNNTrain.Model.Operators.FiniteSourceRidgeQuadraticSpectral
import MMNNTrain.Initialization.Reference.InitializationActualStrictReferenceConditional

/-!
Fiberwise conditional tails for the strict-complement covariance-resolvent
energy.  This is kept separate from the deterministic finite-source spectral
file because the nested conditional-kernel transport is substantially more
expensive for elaboration than the underlying matrix argument.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

/-- The fixed strict-complement source map used by the fiber estimates. -/
noncomputable def initializationActualStrictComplementCovarianceSourceMap
    {n r M : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (T : InitialAmplitudeEuclideanSpace n →L[ℝ] H)
    (e : NonAmplitudeEnvironment n r) (tau : ℝ) :
    InitialAmplitudeEuclideanSpace n →L[ℝ] H :=
  T.comp (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
    (sourceActualCompressionStrictHighComplementMatrix (M := M) e tau))

/-- The spectral diagonalization attached to the fixed strict-complement
source map.  Naming it once keeps the theorem headers inexpensive to infer. -/
noncomputable def initializationActualStrictComplementSourceSpectralDiagonalization
    {n r M : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (T : InitialAmplitudeEuclideanSpace n →L[ℝ] H)
    (e : NonAmplitudeEnvironment n r) (tau : ℝ) {mu : ℝ} (hmu : 0 < mu)
    (hn : n ≠ 0) :
    HasSourceInitialHiddenQuadraticSpectralDiagonalization n r
      (finiteSourceCovarianceResolventQuadraticMatrix T
        (initializationActualStrictComplementCovarianceSourceMap (M := M) T e tau) mu hmu) :=
    finiteSourceCovarianceResolventQuadraticSpectralDiagonalization (r := r) T
    (initializationActualStrictComplementCovarianceSourceMap (M := M) T e tau) mu hmu hn

/-- The energy event on a fixed strict-complement source fiber. -/
def initializationActualStrictComplementFiberEnergyEvent
    {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (T : InitialAmplitudeEuclideanSpace n →L[ℝ] H)
    {mu : ℝ} (hmu : 0 < mu) (threshold : ℝ) :
    Set (InitialAmplitudeEuclideanSpace n) :=
  {u | threshold ≤ inner ℝ (finiteRankCovarianceResolvent T mu hmu (T u)) (T u)}

/-- The mass of the fixed strict-complement fiber energy event.  Naming this
quantity keeps the conditional-kernel expression out of theorem headers. -/
noncomputable def initializationActualStrictComplementFiberEnergyKernelMass
    {n r M : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (T : InitialAmplitudeEuclideanSpace n →L[ℝ] H)
    (e : NonAmplitudeEnvironment n r) (high : InitialAmplitudeEuclideanSpace n)
    (tau : ℝ) {mu : ℝ} (hmu : 0 < mu) (threshold : ℝ) : ℝ≥0∞ :=
  initializationActualStrictEnvironmentHighComplementKernel n r M tau (e, high)
    (initializationActualStrictComplementFiberEnergyEvent T hmu threshold)

/-- The standardized-amplitude event obtained after applying the fixed
strict-complement projection. -/
def initializationActualStrictComplementProjectedFiberEnergyEvent
    {n r M : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (T : InitialAmplitudeEuclideanSpace n →L[ℝ] H)
    (e : NonAmplitudeEnvironment n r) (tau : ℝ) {mu : ℝ}
    (hmu : 0 < mu) (threshold : ℝ) : Set (InitializationCoordinate n r → ℝ) :=
  {z | threshold ≤ inner ℝ
    (finiteRankCovarianceResolvent T mu hmu
      (T ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        (sourceActualCompressionStrictHighComplementMatrix (M := M) e tau))
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z))))
    (T ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
      (sourceActualCompressionStrictHighComplementMatrix (M := M) e tau))
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z)))}

/-- The probability mass of the projected strict-complement energy event. -/
noncomputable def initializationActualStrictComplementProjectedFiberEnergyMeasure
    {n r M : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (T : InitialAmplitudeEuclideanSpace n →L[ℝ] H)
    (e : NonAmplitudeEnvironment n r) (tau : ℝ) {mu : ℝ}
    (hmu : 0 < mu) (threshold : ℝ) : ℝ≥0∞ :=
  (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
    (initializationActualStrictComplementProjectedFiberEnergyEvent
      (M := M) T e tau hmu threshold)

/-- The Chernoff claim for a fixed strict-complement fiber. -/
def initializationActualStrictComplementSpectralChernoffCondition
    {n r M : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (T : InitialAmplitudeEuclideanSpace n →L[ℝ] H)
    (e : NonAmplitudeEnvironment n r) (tau : ℝ) {mu : ℝ}
    (hmu : 0 < mu) (hn : n ≠ 0) (c : ℝ) : Prop :=
  ∀ k, c *
    (initializationActualStrictComplementSourceSpectralDiagonalization
      (M := M) T e tau hmu hn).eigenvalue k * (1 / 3 : ℝ) < 1

def initializationActualStrictComplementFiberChernoffClaim
    {n r M : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (T : InitialAmplitudeEuclideanSpace n →L[ℝ] H)
    (e : NonAmplitudeEnvironment n r) (high : InitialAmplitudeEuclideanSpace n)
    (tau : ℝ) {mu : ℝ} (hmu : 0 < mu) (threshold c : ℝ) (hn : n ≠ 0) : Prop :=
  initializationActualStrictComplementFiberEnergyKernelMass (M := M) T e high tau hmu threshold ≤
    ENNReal.ofReal (Real.exp (-(c * threshold / 2)) *
      ∏ k, (Real.sqrt (1 - c *
        (initializationActualStrictComplementSourceSpectralDiagonalization
          (M := M) T e tau hmu hn).eigenvalue k * (1 / 3 : ℝ)))⁻¹)

/-! This transport is independent of the Hilbert-space energy expression. -/
set_option maxHeartbeats 500000 in
theorem initializationActualStrictComplementKernel_apply_preimage
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r)
    (high : InitialAmplitudeEuclideanSpace n) (tau : ℝ)
    (B : Set (InitialAmplitudeEuclideanSpace n)) (hB : MeasurableSet B) :
    initializationActualStrictEnvironmentHighComplementKernel n r M tau (e, high) B =
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | (sourceActualCompressionStrictHighComplementMatrix (M := M) e tau).toEuclideanLin
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ∈ B} := by
  have hxi : Measurable (initializationStandardizedOutputAmplitudeEuclideanVector n r) := by
    have hphysical : Measurable (initializationOutputAmplitudeVector n r) := by
      change Measurable (fun z : InitializationCoordinate n r → ℝ ↦
        fun k ↦ z (.outputAmplitude k))
      exact measurable_pi_lambda _ fun k ↦ measurable_pi_apply _
    have hstandardized : Measurable (initializationStandardizedOutputAmplitudeVector n r) :=
      (initialAmplitudeStandardizationContinuousLinearMap n).continuous.measurable.comp hphysical
    exact (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.continuous.measurable.comp
      hstandardized
  have hpair : Measurable (sourceActualCompressionStrictProjectedAmplitudePair e M tau) := by
    unfold sourceActualCompressionStrictProjectedAmplitudePair
    apply Measurable.prodMk
    · exact (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        (sourceActualCompressionStrictHighProjectionMatrix (M := M) e tau)).continuous.measurable
    · exact (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        (sourceActualCompressionStrictHighComplementMatrix (M := M) e tau)).continuous.measurable
  rw [initializationActualStrictEnvironmentHighComplementKernel,
    Kernel.prodMkRight_apply, Kernel.snd_apply,
    initializationSourceActualCompressionStrictProjectedAmplitudePairConditionalKernel_apply
      (n := n) (r := r) (M := M) (tau := tau) e]
  rw [Measure.map_apply measurable_snd hB,
    Measure.map_apply hpair (measurable_snd hB),
    Measure.map_apply hxi (hpair (measurable_snd hB))]
  rfl

set_option maxHeartbeats 500000 in
/-- The strict-complement energy fiber is the pushforward of the
standardized output-amplitude measure through the projected source map. -/
theorem initializationActualStrictComplementFiberEnergyKernel_fiber_eq_measureReal
    {n r M : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (T : InitialAmplitudeEuclideanSpace n →L[ℝ] H)
    (e : NonAmplitudeEnvironment n r) (high : InitialAmplitudeEuclideanSpace n) (tau : ℝ)
    {mu : ℝ} (hmu : 0 < mu) (threshold : ℝ) :
    initializationActualStrictEnvironmentHighComplementKernel n r M tau (e, high)
        (initializationActualStrictComplementFiberEnergyEvent T hmu threshold) =
    initializationActualStrictComplementProjectedFiberEnergyMeasure
        (M := M) T e tau hmu threshold := by
  change initializationActualStrictEnvironmentHighComplementKernel n r M tau (e, high)
      {u | threshold ≤ inner ℝ (finiteRankCovarianceResolvent T mu hmu (T u)) (T u)} =
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | threshold ≤ inner ℝ
        (finiteRankCovarianceResolvent T mu hmu
          (T ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
            (sourceActualCompressionStrictHighComplementMatrix (M := M) e tau))
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z))))
        (T ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
          (sourceActualCompressionStrictHighComplementMatrix (M := M) e tau))
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)))}
  have hB : MeasurableSet {u : InitialAmplitudeEuclideanSpace n |
      threshold ≤ inner ℝ (finiteRankCovarianceResolvent T mu hmu (T u)) (T u)} := by
    apply measurableSet_le measurable_const
    exact (((finiteRankCovarianceResolvent T mu hmu).continuous.comp T.continuous).inner
      T.continuous).measurable
  exact initializationActualStrictComplementKernel_apply_preimage e high tau _ hB

/-- Every frozen strict-complement fiber satisfies the concrete
covariance-resolvent energy Chernoff tail. -/
theorem initialization_actualStrictComplement_covarianceResolventEnergy_fiber_chernoff
    {n r M : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (T : InitialAmplitudeEuclideanSpace n →L[ℝ] H)
    (e : NonAmplitudeEnvironment n r) (high : InitialAmplitudeEuclideanSpace n) (tau : ℝ)
    {mu : ℝ} (hmu : 0 < mu) (threshold c : ℝ) (hn : n ≠ 0) (hc : 0 ≤ c)
    (hcv : initializationActualStrictComplementSpectralChernoffCondition
      (n := n) (r := r) (M := M) (H := H) (mu := mu) T e tau hmu hn c) :
    initializationActualStrictComplementFiberChernoffClaim
      (n := n) (r := r) (M := M) (H := H) (mu := mu)
      T e high tau hmu threshold c hn := by
  change initializationActualStrictComplementFiberEnergyKernelMass (M := M) T e high tau hmu threshold ≤ _
  let P := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
    (sourceActualCompressionStrictHighComplementMatrix (M := M) e tau)
  let S := initializationActualStrictComplementCovarianceSourceMap (M := M) T e tau
  have hcv' : ∀ k, c *
      (finiteSourceCovarianceResolventQuadraticSpectralDiagonalization (r := r) T S mu hmu hn).eigenvalue
        k * (1 / 3 : ℝ) < 1 := by
    simpa only [S, P, initializationActualStrictComplementCovarianceSourceMap,
      initializationActualStrictComplementSourceSpectralDiagonalization,
      initializationActualStrictComplementSpectralChernoffCondition] using hcv
  unfold initializationActualStrictComplementFiberEnergyKernelMass
  rw [initializationActualStrictComplementFiberEnergyKernel_fiber_eq_measureReal
    T e high tau hmu threshold]
  unfold initializationActualStrictComplementProjectedFiberEnergyMeasure
  rw [← MeasureTheory.ofReal_measureReal]
  apply ENNReal.ofReal_le_ofReal
  simpa only [S, P, initializationActualStrictComplementProjectedFiberEnergyEvent,
    initializationActualStrictComplementCovarianceSourceMap,
    initializationActualStrictComplementSourceSpectralDiagonalization,
    ContinuousLinearMap.comp_apply] using
    measureReal_finiteSourceCovarianceResolventEnergy_ge_chernoff
      T S hmu threshold c hn hc hcv'

/-- The literal strict-complement fiber has the width-independent trace
Chernoff bound once its projected source matrix has a scalar trace budget. -/
theorem initialization_actualStrictComplement_covarianceResolventEnergy_fiber_exp_trace
    {n r M : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (T : InitialAmplitudeEuclideanSpace n →L[ℝ] H)
    (e : NonAmplitudeEnvironment n r) (high : InitialAmplitudeEuclideanSpace n) (tau : ℝ)
    {mu : ℝ} (hmu : 0 < mu) (threshold c traceBound : ℝ)
    (hn : n ≠ 0) (hc : 0 ≤ c)
    (htraceBound :
      (finiteSourceCovarianceResolventQuadraticMatrix T
        (initializationActualStrictComplementCovarianceSourceMap (M := M) T e tau) mu hmu).trace ≤
        traceBound)
    (htraceHalf : c * traceBound / 3 ≤ 1 / 2) :
    initializationActualStrictComplementFiberEnergyKernelMass (M := M) T e high tau hmu threshold ≤
      ENNReal.ofReal (Real.exp (-(c * threshold / 2) + c * traceBound / 3)) := by
  change initializationActualStrictEnvironmentHighComplementKernel n r M tau (e, high)
    (initializationActualStrictComplementFiberEnergyEvent T hmu threshold) ≤ _
  let P := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
    (sourceActualCompressionStrictHighComplementMatrix (M := M) e tau)
  let S := initializationActualStrictComplementCovarianceSourceMap (M := M) T e tau
  let spectral := initializationActualStrictComplementSourceSpectralDiagonalization
    (M := M) T e tau hmu hn
  have htraceBound' :
      (finiteSourceCovarianceResolventQuadraticMatrix T S mu hmu).trace ≤ traceBound := by
    simpa only [S, P] using htraceBound
  have hdomain (k : Fin n) :
      0 ≤ c * spectral.eigenvalue k * (1 / 3 : ℝ) ∧
        c * spectral.eigenvalue k * (1 / 3 : ℝ) ≤ 1 / 2 := by
    simpa only [spectral, initializationActualStrictComplementSourceSpectralDiagonalization] using
      finiteSourceCovarianceResolventQuadraticSpectral_half_domain_of_traceBound
        T S mu hmu hn c traceBound hc htraceBound' htraceHalf k
  have hcv (k : Fin n) : c * spectral.eigenvalue k * (1 / 3 : ℝ) < 1 :=
    (hdomain k).2.trans_lt (by norm_num)
  have hsum : (∑ k, spectral.eigenvalue k) ≤ traceBound := by
    rw [show (∑ k, spectral.eigenvalue k) =
        (finiteSourceCovarianceResolventQuadraticMatrix T S mu hmu).trace by
          simpa only [spectral, initializationActualStrictComplementSourceSpectralDiagonalization] using
            finiteSourceCovarianceResolventQuadraticSpectral_eigenvalue_sum_eq_trace
              T S mu hmu hn]
    exact htraceBound'
  calc
    initializationActualStrictEnvironmentHighComplementKernel n r M tau (e, high)
        {u | threshold ≤ inner ℝ
          (finiteRankCovarianceResolvent T mu hmu (T u)) (T u)} ≤
        ENNReal.ofReal (Real.exp (-(c * threshold / 2)) *
          ∏ k, (Real.sqrt (1 - c * spectral.eigenvalue k * (1 / 3 : ℝ)))⁻¹) := by
            simpa only [S, P, spectral,
              initializationActualStrictComplementFiberChernoffClaim,
              initializationActualStrictComplementFiberEnergyKernelMass,
              initializationActualStrictComplementFiberEnergyEvent,
              initializationActualStrictComplementSourceSpectralDiagonalization,
              initializationActualStrictComplementCovarianceSourceMap] using
              initialization_actualStrictComplement_covarianceResolventEnergy_fiber_chernoff
                T e high tau hmu threshold c hn hc (by
                  simpa only [spectral, initializationActualStrictComplementSpectralChernoffCondition,
                    initializationActualStrictComplementSourceSpectralDiagonalization,
                    initializationActualStrictComplementCovarianceSourceMap]
                    using hcv)
    _ = ENNReal.ofReal
        (sourceInitialHiddenQuadraticSpectralChernoffTail spectral threshold c) := by
          rfl
    _ ≤ ENNReal.ofReal (Real.exp (-(c * threshold / 2) + c * traceBound / 3)) :=
      ENNReal.ofReal_le_ofReal
        (sourceInitialHiddenQuadraticSpectralChernoffTail_le_exp_trace_of_half_domain
          (finiteSourceCovarianceResolventQuadraticMatrix T S mu hmu)
          spectral threshold c traceBound hc hdomain hsum)

/-- Fiberwise Gaussian quadratic concentration with the spectral-radius and
trace budgets kept separate.  This is the form used when localization makes
the covariance operator norm small although its trace remains of order one. -/
theorem initialization_actualStrictComplement_covarianceResolventEnergy_fiber_exp_trace_of_eigenvalueBound
    {n r M : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (T : InitialAmplitudeEuclideanSpace n →L[ℝ] H)
    (e : NonAmplitudeEnvironment n r) (high : InitialAmplitudeEuclideanSpace n) (tau : ℝ)
    {mu : ℝ} (hmu : 0 < mu) (threshold c eigenvalueBound traceBound : ℝ)
    (hn : n ≠ 0) (hc : 0 ≤ c)
    (heigenvalue : ∀ k,
      (initializationActualStrictComplementSourceSpectralDiagonalization
        (M := M) T e tau hmu hn).eigenvalue k ≤ eigenvalueBound)
    (hhalf : c * eigenvalueBound / 3 ≤ 1 / 2)
    (htraceBound :
      (finiteSourceCovarianceResolventQuadraticMatrix T
        (initializationActualStrictComplementCovarianceSourceMap (M := M) T e tau) mu hmu).trace ≤
        traceBound) :
    initializationActualStrictComplementFiberEnergyKernelMass (M := M) T e high tau hmu threshold ≤
      ENNReal.ofReal (Real.exp (-(c * threshold / 2) + c * traceBound / 3)) := by
  let P := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
    (sourceActualCompressionStrictHighComplementMatrix (M := M) e tau)
  let S := initializationActualStrictComplementCovarianceSourceMap (M := M) T e tau
  unfold initializationActualStrictComplementFiberEnergyKernelMass
  rw [initializationActualStrictComplementFiberEnergyKernel_fiber_eq_measureReal
    T e high tau hmu threshold]
  unfold initializationActualStrictComplementProjectedFiberEnergyMeasure
  rw [← MeasureTheory.ofReal_measureReal]
  apply ENNReal.ofReal_le_ofReal
  simpa only [S, P, initializationActualStrictComplementProjectedFiberEnergyEvent,
    initializationActualStrictComplementCovarianceSourceMap,
    initializationActualStrictComplementSourceSpectralDiagonalization,
    ContinuousLinearMap.comp_apply] using
    measureReal_finiteSourceCovarianceResolventEnergy_ge_exp_trace_of_eigenvalueBound
      T S hmu threshold c eigenvalueBound traceBound hn hc heigenvalue hhalf htraceBound

/-- Fiberwise sharp eighth-domain concentration. -/
theorem initialization_actualStrictComplement_covarianceResolventEnergy_fiber_exp_trace_of_eigenvalueBound_eighth
    {n r M : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (T : InitialAmplitudeEuclideanSpace n →L[ℝ] H)
    (e : NonAmplitudeEnvironment n r) (high : InitialAmplitudeEuclideanSpace n) (tau : ℝ)
    {mu : ℝ} (hmu : 0 < mu) (threshold c eigenvalueBound traceBound : ℝ)
    (hn : n ≠ 0) (hc : 0 ≤ c)
    (heigenvalue : ∀ k,
      (initializationActualStrictComplementSourceSpectralDiagonalization
        (M := M) T e tau hmu hn).eigenvalue k ≤ eigenvalueBound)
    (heighth : c * eigenvalueBound / 3 ≤ 1 / 8)
    (htraceBound :
      (finiteSourceCovarianceResolventQuadraticMatrix T
        (initializationActualStrictComplementCovarianceSourceMap (M := M) T e tau) mu hmu).trace ≤
        traceBound) :
    initializationActualStrictComplementFiberEnergyKernelMass (M := M) T e high tau hmu threshold ≤
      ENNReal.ofReal
        (Real.exp (-(c * threshold / 2) + (4 / 21 : ℝ) * c * traceBound)) := by
  let P := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
    (sourceActualCompressionStrictHighComplementMatrix (M := M) e tau)
  let S := initializationActualStrictComplementCovarianceSourceMap (M := M) T e tau
  unfold initializationActualStrictComplementFiberEnergyKernelMass
  rw [initializationActualStrictComplementFiberEnergyKernel_fiber_eq_measureReal
    T e high tau hmu threshold]
  unfold initializationActualStrictComplementProjectedFiberEnergyMeasure
  rw [← MeasureTheory.ofReal_measureReal]
  apply ENNReal.ofReal_le_ofReal
  simpa only [S, P, initializationActualStrictComplementProjectedFiberEnergyEvent,
    initializationActualStrictComplementCovarianceSourceMap,
    initializationActualStrictComplementSourceSpectralDiagonalization,
    ContinuousLinearMap.comp_apply] using
    measureReal_finiteSourceCovarianceResolventEnergy_ge_exp_trace_of_eigenvalueBound_eighth
      T S hmu threshold c eigenvalueBound traceBound hn hc heigenvalue heighth htraceBound

end

end MMNNTrain
