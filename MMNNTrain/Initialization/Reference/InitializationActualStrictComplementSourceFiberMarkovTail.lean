import MMNNTrain.Initialization.Reference.InitializationActualStrictReferenceConditional
import MMNNTrain.Initialization.SourceOutput.InitializationSourceOutputSecondMoment
import MMNNTrain.Initialization.Reference.InitializationStrictComplementHilbertSchmidtReduction
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
Dimension-free Markov tails for the source field on the measurable strict
complement.

The strict-complement conditional kernel is a pushforward of the standardized
output-amplitude Gaussian.  Its second moment is therefore exactly one third
of the coordinate Hilbert--Schmidt mass of the deterministic source map.
Markov's inequality gives a fiberwise bound that does not pay for the ambient
input dimension.  This module intentionally makes no degree, rank, or
polylogarithmic calibration claim.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- The deterministic source map on the strict high-amplitude complement. -/
def initializationActualStrictComplementSourceMap
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (tau : ℝ) :
    InitialAmplitudeEuclideanSpace n →L[ℝ] InitialAmplitudeL2HilbertField r :=
  (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e).comp
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
      (sourceActualCompressionStrictHighComplementMatrix (M := M) e tau))

/-- The source tail set in one frozen strict-complement fiber. -/
def initializationActualStrictComplementSourceFiberTailEvent
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (radius : ℝ) :
    Set (InitialAmplitudeEuclideanSpace n) :=
  {u | radius ≤ ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e u‖}

/-- The strict-complement source tail on an exposed environment/high pair
and a complementary amplitude. -/
def initializationActualStrictComplementSourceTailPairEvent
    (n r : ℕ) (radius : ℝ) :
    Set ((NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) ×
      InitialAmplitudeEuclideanSpace n) :=
  {p | radius ≤ ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap p.1.1 p.2‖}

/-- The literal initialization event corresponding to the strict-complement
source tail. -/
def initializationActualStrictComplementSourceTailEvent
    (n r M : ℕ) (tau radius : ℝ) : Set (InitializationCoordinate n r → ℝ) :=
  {z | radius ≤ ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
    (nonAmplitudeEnvironmentTuple n r z)
    (initializationActualStrictComplement (n := n) (r := r) M tau z)‖}

/-- The literal tail is the preimage of its exposed high/complementary pair event. -/
theorem initializationActualStrictComplementSourceTailEvent_eq_preimage_pairEvent
    (n r M : ℕ) (tau radius : ℝ) :
    initializationActualStrictComplementSourceTailEvent n r M tau radius =
      (fun z ↦ (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z,
        initializationActualStrictComplement (n := n) (r := r) M tau z)) ⁻¹'
        initializationActualStrictComplementSourceTailPairEvent n r radius := rfl

/-- The product moment of two standardized output-amplitude coordinates,
repeated locally so the generic Hilbert--Schmidt second-moment computation can
be stated for an arbitrary deterministic continuous linear map. -/
private theorem initialization_standardizedOutputAmplitude_integral_mul_markov
    (n r : ℕ) (hn : n ≠ 0) (k l : Fin n) :
    ∫ z, initializationStandardizedOutputAmplitudeVector n r z k *
        initializationStandardizedOutputAmplitudeVector n r z l
      ∂(initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) =
      if k = l then (1 / 3 : ℝ) else 0 := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X : Fin n → (InitializationCoordinate n r → ℝ) → ℝ :=
    fun i z ↦ initializationStandardizedOutputAmplitudeVector n r z i
  have hX (i : Fin n) : MemLp (X i) 2 μ :=
    (initialization_standardizedOutputAmplitude_hasLaw n r hn i).hasGaussianLaw.memLp_two
  by_cases hkl : k = l
  · subst l
    rw [ite_eq_left rfl]
    have hsq : (fun z => initializationStandardizedOutputAmplitudeVector n r z k *
        initializationStandardizedOutputAmplitudeVector n r z k) =
        fun z => initializationStandardizedOutputAmplitudeVector n r z k ^ 2 := by
      funext z
      ring
    rw [hsq, ← variance_of_integral_eq_zero
      (initialization_standardizedOutputAmplitude_hasLaw n r hn k).aemeasurable]
    · rw [(initialization_standardizedOutputAmplitude_hasLaw n r hn k).variance_eq,
        variance_id_gaussianReal]
      norm_num
    · simpa only [X, μ] using initialization_standardizedOutputAmplitude_mean n r hn k
  · rw [ite_eq_right hkl]
    have hcov : cov[X k, X l; μ] = 0 :=
      (initialization_standardizedOutputAmplitude_iIndepFun n r).indepFun hkl |>.covariance_eq_zero
        (hX k) (hX l)
    rw [covariance_eq_sub (hX k) (hX l)] at hcov
    rw [initialization_standardizedOutputAmplitude_mean n r hn k,
      initialization_standardizedOutputAmplitude_mean n r hn l] at hcov
    simpa only [Pi.mul_apply, zero_mul, sub_zero, X, μ] using hcov

/-- The standardized finite Gaussian input has exactly one third times the
coordinate Hilbert--Schmidt energy after any deterministic Hilbert map. -/
theorem integral_norm_sq_apply_initializationStandardizedOutputAmplitude_eq
    {n r : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hn : n ≠ 0) (T : InitialAmplitudeEuclideanSpace n →L[ℝ] E) :
    ∫ z, ‖T (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ^ 2
      ∂(initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) =
      (1 / 3 : ℝ) * ∑ k : Fin n,
        ‖T (EuclideanSpace.basisFun (Fin n) ℝ k)‖ ^ 2 := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X : Fin n → (InitializationCoordinate n r → ℝ) → ℝ :=
    fun k z ↦ initializationStandardizedOutputAmplitudeVector n r z k
  let ξ : (InitializationCoordinate n r → ℝ) → InitialAmplitudeEuclideanSpace n :=
    initializationStandardizedOutputAmplitudeEuclideanVector n r
  let f : Fin n → E := fun k ↦ T (EuclideanSpace.basisFun (Fin n) ℝ k)
  have hX (k : Fin n) : MemLp (X k) 2 μ :=
    (initialization_standardizedOutputAmplitude_hasLaw n r hn k).hasGaussianLaw.memLp_two
  have hrepresentation (z : InitializationCoordinate n r → ℝ) :
      T (ξ z) = ∑ k : Fin n, X k z • f k := by
    rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (ξ z)]
    simp only [map_sum, map_smul, EuclideanSpace.basisFun_repr, X, ξ, f]
    change ∑ k : Fin n, initializationStandardizedOutputAmplitudeVector n r z k •
      T (EuclideanSpace.basisFun (Fin n) ℝ k) = _
    rfl
  have hnormsq (z : InitializationCoordinate n r → ℝ) :
      ‖T (ξ z)‖ ^ 2 = ∑ k : Fin n, ∑ l : Fin n,
        (X k z * X l z) * inner ℝ (f k) (f l) := by
    rw [hrepresentation, ← real_inner_self_eq_norm_sq]
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_trivial]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [real_inner_comm]
    ring
  calc
    ∫ z, ‖T (ξ z)‖ ^ 2 ∂μ =
        ∫ z, ∑ k : Fin n, ∑ l : Fin n,
          (X k z * X l z) * inner ℝ (f k) (f l) ∂μ := by
            apply integral_congr_ae
            filter_upwards with z
            exact hnormsq z
    _ = ∑ k : Fin n, ∑ l : Fin n,
        (∫ z, X k z * X l z ∂μ) * inner ℝ (f k) (f l) := by
          rw [integral_finsetSum Finset.univ]
          · apply Finset.sum_congr rfl
            intro k _
            rw [integral_finsetSum Finset.univ]
            · apply Finset.sum_congr rfl
              intro l _
              rw [integral_mul_const]
            · intro l _
              exact (hX k).integrable_mul (hX l) |>.mul_const _
          · intro k _
            exact integrable_finsetSum Finset.univ fun l _ ↦
              (hX k).integrable_mul (hX l) |>.mul_const _
    _ = ∑ k : Fin n, (1 / 3 : ℝ) * inner ℝ (f k) (f k) := by
          apply Finset.sum_congr rfl
          intro k _
          rw [Finset.sum_eq_single k]
          · rw [initialization_standardizedOutputAmplitude_integral_mul_markov n r hn k k]
            simp
          · intro l _ hne
            rw [initialization_standardizedOutputAmplitude_integral_mul_markov n r hn k l]
            simp [Ne.symm hne]
          · simp
    _ = (1 / 3 : ℝ) * ∑ k : Fin n, ‖f k‖ ^ 2 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          rw [real_inner_self_eq_norm_sq]
    _ = (1 / 3 : ℝ) * ∑ k : Fin n,
        ‖T (EuclideanSpace.basisFun (Fin n) ℝ k)‖ ^ 2 := by rfl

/-- Squared norm of every deterministic Hilbert image of the standardized
amplitude is integrable. -/
theorem integrable_norm_sq_apply_initializationStandardizedOutputAmplitude
    {n r : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hn : n ≠ 0) (T : InitialAmplitudeEuclideanSpace n →L[ℝ] E) :
    Integrable (fun z ↦
      ‖T (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ^ 2)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let ξ : (InitializationCoordinate n r → ℝ) → InitialAmplitudeEuclideanSpace n :=
    initializationStandardizedOutputAmplitudeEuclideanVector n r
  let X : Fin n → (InitializationCoordinate n r → ℝ) → ℝ :=
    fun k z ↦ initializationStandardizedOutputAmplitudeVector n r z k
  let f : Fin n → E := fun k ↦ T (EuclideanSpace.basisFun (Fin n) ℝ k)
  have hX (k : Fin n) : MemLp (X k) 2 μ :=
    (initialization_standardizedOutputAmplitude_hasLaw n r hn k).hasGaussianLaw.memLp_two
  have hrepresentation (z : InitializationCoordinate n r → ℝ) :
      T (ξ z) = ∑ k : Fin n, X k z • f k := by
    rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (ξ z)]
    simp only [map_sum, map_smul, EuclideanSpace.basisFun_repr, X, ξ, f]
    change ∑ k : Fin n, initializationStandardizedOutputAmplitudeVector n r z k •
      T (EuclideanSpace.basisFun (Fin n) ℝ k) = _
    rfl
  have hnormsq (z : InitializationCoordinate n r → ℝ) :
      ‖T (ξ z)‖ ^ 2 = ∑ k : Fin n, ∑ l : Fin n,
        (X k z * X l z) * inner ℝ (f k) (f l) := by
    rw [hrepresentation, ← real_inner_self_eq_norm_sq]
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_trivial]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [real_inner_comm]
    ring
  have hsum : Integrable (fun z ↦ ∑ k : Fin n, ∑ l : Fin n,
      (X k z * X l z) * inner ℝ (f k) (f l)) μ := by
    apply integrable_finsetSum Finset.univ
    intro k _
    apply integrable_finsetSum Finset.univ
    intro l _
    exact ((hX k).integrable_mul (hX l)).mul_const _
  convert hsum using 1
  funext z
  exact hnormsq z

/-- Markov's inequality applied to the exact coordinate Hilbert--Schmidt
second moment.  The result is dimension-free and applies to every fixed
deterministic continuous linear source map. -/
theorem measureReal_norm_apply_initializationStandardizedOutputAmplitude_ge_le_markov_of_hs
    {n r : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hn : n ≠ 0) (T : InitialAmplitudeEuclideanSpace n →L[ℝ] E) (rho : ℝ)
    {radius : ℝ} (hradius : 0 < radius)
    (hhs : euclideanBasisHilbertSchmidtNorm T ≤ rho) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      {z | radius ≤ ‖T (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖} ≤
      (1 / 3 : ℝ) * rho ^ 2 / radius ^ 2 := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let ξ : (InitializationCoordinate n r → ℝ) → InitialAmplitudeEuclideanSpace n :=
    initializationStandardizedOutputAmplitudeEuclideanVector n r
  let energy : (InitializationCoordinate n r → ℝ) → ℝ := fun z ↦ ‖T (ξ z)‖ ^ 2
  have hhs_nonneg : 0 ≤ euclideanBasisHilbertSchmidtNorm T := by
    unfold euclideanBasisHilbertSchmidtNorm
    exact norm_nonneg _
  have hrho : 0 ≤ rho := hhs_nonneg.trans hhs
  have henergy_nonneg : 0 ≤ᵐ[μ] energy :=
    Filter.Eventually.of_forall fun z ↦ sq_nonneg _
  have henergy_integrable : Integrable energy μ := by
    simpa only [energy, ξ, μ] using
      integrable_norm_sq_apply_initializationStandardizedOutputAmplitude hn T
  have hmoment : ∫ z, energy z ∂μ ≤ (1 / 3 : ℝ) * rho ^ 2 := by
    rw [integral_norm_sq_apply_initializationStandardizedOutputAmplitude_eq hn T,
      ← euclideanBasisHilbertSchmidtNorm_sq]
    exact mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ hhs_nonneg hrho).mpr hhs) (by norm_num)
  have hmarkov : radius ^ 2 * μ.real {z | radius ^ 2 ≤ energy z} ≤
      (1 / 3 : ℝ) * rho ^ 2 := by
    calc
      radius ^ 2 * μ.real {z | radius ^ 2 ≤ energy z} ≤ ∫ z, energy z ∂μ :=
        mul_meas_ge_le_integral_of_nonneg henergy_nonneg henergy_integrable (radius ^ 2)
      _ ≤ (1 / 3 : ℝ) * rho ^ 2 := hmoment
  have hsubset :
      {z | radius ≤ ‖T (ξ z)‖} ⊆ {z | radius ^ 2 ≤ energy z} := by
    intro z hz
    exact (sq_le_sq₀ hradius.le (norm_nonneg _)).mpr hz
  calc
    μ.real {z | radius ≤ ‖T (ξ z)‖} ≤ μ.real {z | radius ^ 2 ≤ energy z} :=
      measureReal_mono hsubset
    _ ≤ (1 / 3 : ℝ) * rho ^ 2 / radius ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hradius)]
      simpa [mul_comm] using hmarkov

/-- The frozen strict-complement source field satisfies the dimension-free
quadratic Markov bound supplied by its coordinate Hilbert--Schmidt mass. -/
theorem measureReal_norm_sourceInitialAmplitude_comp_strictHighComplement_ge_markov_of_hs
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r) (tau rho : ℝ)
    {radius : ℝ} (hradius : 0 < radius)
    (hhs : euclideanBasisHilbertSchmidtNorm
      ((sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e).comp
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
          (sourceActualCompressionStrictHighComplementMatrix (M := M) e tau))) ≤ rho) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      {z | radius ≤ ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
        ((sourceActualCompressionStrictHighComplementMatrix (M := M) e tau).toEuclideanLin
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z))‖} ≤
      (1 / 3 : ℝ) * rho ^ 2 / radius ^ 2 := by
  let T : InitialAmplitudeEuclideanSpace n →L[ℝ] InitialAmplitudeL2HilbertField r :=
    initializationActualStrictComplementSourceMap (M := M) e tau
  change (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      {z | radius ≤ ‖T (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖} ≤ _
  exact measureReal_norm_apply_initializationStandardizedOutputAmplitude_ge_le_markov_of_hs
    hn T rho hradius hhs

private theorem measurable_initializationStandardizedOutputAmplitudeEuclideanVector_strictMarkov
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

/-- Every actual strict environment/high-amplitude conditional fiber inherits
the frozen dimension-free Markov tail.  The bound does not depend on the
high-amplitude input because the fiber law is the explicit Gaussian pushforward. -/
theorem initialization_actualStrictComplementSource_fiber_markov_tail_of_hs
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (high : InitialAmplitudeEuclideanSpace n) (tau rho : ℝ)
    {radius : ℝ} (hradius : 0 < radius)
    (hhs : euclideanBasisHilbertSchmidtNorm
      (initializationActualStrictComplementSourceMap (M := M) e tau) ≤ rho) :
    initializationActualStrictEnvironmentHighComplementKernel n r M tau (e, high)
      (initializationActualStrictComplementSourceFiberTailEvent e radius) ≤
      ENNReal.ofReal ((1 / 3 : ℝ) * rho ^ 2 / radius ^ 2) := by
  let xi : (InitializationCoordinate n r → ℝ) → InitialAmplitudeEuclideanSpace n :=
    initializationStandardizedOutputAmplitudeEuclideanVector n r
  let B : Set (InitialAmplitudeEuclideanSpace n) :=
    initializationActualStrictComplementSourceFiberTailEvent e radius
  have hxi : Measurable xi :=
    measurable_initializationStandardizedOutputAmplitudeEuclideanVector_strictMarkov n r
  have hB : MeasurableSet B :=
    by
      dsimp only [B, initializationActualStrictComplementSourceFiberTailEvent]
      exact measurableSet_le measurable_const
        (continuous_norm.comp
          (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e).continuous).measurable
  have hpair : Measurable (sourceActualCompressionStrictProjectedAmplitudePair e M tau) := by
    unfold sourceActualCompressionStrictProjectedAmplitudePair
    apply Measurable.prodMk
    · exact (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        (sourceActualCompressionStrictHighProjectionMatrix (M := M) e tau)).continuous.measurable
    · exact (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        (sourceActualCompressionStrictHighComplementMatrix (M := M) e tau)).continuous.measurable
  have hfiber :
      initializationActualStrictEnvironmentHighComplementKernel n r M tau (e, high) B =
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          {z | radius ≤ ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
            ((sourceActualCompressionStrictHighComplementMatrix (M := M) e tau).toEuclideanLin
              (xi z))‖} := by
    rw [initializationActualStrictEnvironmentHighComplementKernel,
      Kernel.prodMkRight_apply, Kernel.snd_apply,
      initializationSourceActualCompressionStrictProjectedAmplitudePairConditionalKernel_apply
        n r M tau e]
    rw [Measure.map_apply measurable_snd hB,
      Measure.map_apply hpair (measurable_snd hB),
      Measure.map_apply hxi (hpair (measurable_snd hB))]
    rfl
  rw [hfiber, ← MeasureTheory.ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal
    (measureReal_norm_sourceInitialAmplitude_comp_strictHighComplement_ge_markov_of_hs
      hn e tau rho hradius (by
        simpa only [initializationActualStrictComplementSourceMap] using hhs))

end

end MMNNTrain
