import MMNNTrain.Scaffold.Probability.Conditioning.ConditionalKernelTailIntegrationOnEvent
import MMNNTrain.Scaffold.LinearAlgebra.FiniteFiveBoxPerturbation
import MMNNTrain.Scaffold.Probability.SmallBall.GaussianHilbertCovarianceFiveSmallBall
import MMNNTrain.Initialization.EntryKick.Fields.InitializationFirstKickScoreAmplitudePolynomialIntegrability
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorCandidateScoreFamilyComparison
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationNonAmplitudeAmplitudeReconstruction

/-!
Conditional finite-dimensional small balls for the literal quadratic hidden-kick score.

After the non-amplitude initialization environment is exposed, the five exact
hidden-kick scores are degree-two functions of the standardized Gaussian
amplitude.  They are not themselves Gaussian.  This module therefore records
the sharp usable interface: a rank-five Gaussian linearization, together with
a separately charged quadratic-remainder event.  A covariance lower bound
alone is insufficient for the literal quadratic field; the missing analytic
input is precisely a fifth-singular-value margin for a chosen linearization
and a tail bound for its quadratic remainder.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real

noncomputable section

/-- The literal five-score hidden-kick field, with the complementary
environment frozen and the standardized source amplitude supplied explicitly.
Its values are written in physical-amplitude normalization `n⁻¹ᐟ² ξ`. -/
def sourceInitialHiddenKickQuadraticScoreFamily {n r : ℕ} (target : ℝ → ℝ)
    (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r) (e : NonAmplitudeEnvironment n r)
    (xi : InitialAmplitudeEuclideanSpace n) : Fin 5 → ℝ :=
  fun j ↦ initialHiddenKickScore e target
    ((Real.sqrt (n : ℝ))⁻¹ • (EuclideanSpace.equiv (Fin n) ℝ xi)) (v j) (a j)

/-- The same literal score family in the Euclidean codomain used by the
finite-dimensional Gaussian small-ball library. -/
noncomputable def sourceInitialHiddenKickQuadraticScoreFamilyEuclidean {n r : ℕ}
    (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (e : NonAmplitudeEnvironment n r) (xi : InitialAmplitudeEuclideanSpace n) :
    EuclideanSpace ℝ (Fin 5) :=
  (EuclideanSpace.equiv (Fin 5) ℝ).symm
    (sourceInitialHiddenKickQuadraticScoreFamily target v a e xi)

/-- Coordinate form of the Euclidean source score. -/
theorem sourceInitialHiddenKickQuadraticScoreFamilyEuclidean_apply {n r : ℕ}
    (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (e : NonAmplitudeEnvironment n r) (xi : InitialAmplitudeEuclideanSpace n) (j : Fin 5) :
    sourceInitialHiddenKickQuadraticScoreFamilyEuclidean target v a e xi j =
      sourceInitialHiddenKickQuadraticScoreFamily target v a e xi j := by
  rfl

/-- The frozen source score retains its exact linear-plus-quadratic amplitude
polynomial.  Thus no conditional Gaussian claim is being made for this field. -/
theorem sourceInitialHiddenKickQuadraticScoreFamily_apply_eq_linear_add_quadratic_of_continuous
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (e : NonAmplitudeEnvironment n r) (xi : InitialAmplitudeEuclideanSpace n)
    (j : Fin 5) (htarget : Continuous target) (hv : ∀ q, Continuous (v q)) :
    sourceInitialHiddenKickQuadraticScoreFamily target v a e xi j =
      (∑ l, ((Real.sqrt (n : ℝ))⁻¹ * (EuclideanSpace.equiv (Fin n) ℝ xi) l) *
        initialHiddenKickScoreLinearCoefficient e target (v j) (a j) l) +
      ∑ k, ∑ l,
        ((Real.sqrt (n : ℝ))⁻¹ * (EuclideanSpace.equiv (Fin n) ℝ xi) k) *
          ((Real.sqrt (n : ℝ))⁻¹ * (EuclideanSpace.equiv (Fin n) ℝ xi) l) *
            initialHiddenKickScoreQuadraticCoefficient e (v j) (a j) k l := by
  simpa only [sourceInitialHiddenKickQuadraticScoreFamily, Pi.smul_apply, smul_eq_mul] using
    initialHiddenKickScore_eq_amplitude_linear_add_quadratic_of_continuous e target
      ((Real.sqrt (n : ℝ))⁻¹ • (EuclideanSpace.equiv (Fin n) ℝ xi)) (v j) (a j)
      htarget (hv j)

/-- At positive width, the source quadratic-score family is exactly the
literal initialized five-score family. -/
theorem sourceInitialHiddenKickQuadraticScoreFamily_initialized_eq_actual
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (hn : n ≠ 0) (z : InitializationCoordinate n r → ℝ) :
    sourceInitialHiddenKickQuadraticScoreFamily target v a
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z) =
      initializationActualHiddenKickScoreFamily n r 5 target v a z := by
  have hpos : 0 < (n : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hn
  have hsqrt : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hpos)
  have hscale : (Real.sqrt (n : ℝ))⁻¹ •
      (EuclideanSpace.equiv (Fin n) ℝ)
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) =
      initializationOutputAmplitudeVector n r z := by
    rw [initializationStandardizedOutputAmplitudeEuclideanVector,
      (EuclideanSpace.equiv (Fin n) ℝ).apply_symm_apply]
    simp [initializationStandardizedOutputAmplitudeVector,
      initialAmplitudeStandardizationContinuousLinearMap, smul_smul, hsqrt]
  funext j
  simp only [sourceInitialHiddenKickQuadraticScoreFamily,
    initializationActualHiddenKickScoreFamily]
  rw [hscale]

/-- The conditional kernel of the literal five-score quadratic field after
exposing the complete non-amplitude environment. -/
noncomputable def initializationSourceInitialHiddenKickQuadraticScoreFamilyConditionalKernel
    (n r : ℕ) (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r) :
    Kernel (NonAmplitudeEnvironment n r) (Fin 5 → ℝ) :=
  ((Kernel.id ×ₖ Kernel.const (NonAmplitudeEnvironment n r)
    ((initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
      (initializationStandardizedOutputAmplitudeEuclideanVector n r))).map
    (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      sourceInitialHiddenKickQuadraticScoreFamily target v a ex.1 ex.2))

private theorem measurable_initializationStandardizedOutputAmplitudeEuclideanVector_quadratic
    (n r : ℕ) :
    Measurable (initializationStandardizedOutputAmplitudeEuclideanVector n r) := by
  have hphysical : Measurable (initializationOutputAmplitudeVector n r) := by
    change Measurable (fun z : InitializationCoordinate n r → ℝ ↦ fun k ↦ z (.outputAmplitude k))
    exact measurable_pi_lambda _ fun k ↦ measurable_pi_apply _
  have hstandardized : Measurable (initializationStandardizedOutputAmplitudeVector n r) :=
    (initialAmplitudeStandardizationContinuousLinearMap n).continuous.measurable.comp hphysical
  exact (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.continuous.measurable.comp
    hstandardized

/-- A joint measurability proof for the literal source score identifies its
actual conditional distribution.  Measurability is retained as an explicit
analytic premise because its coefficients involve parameterized integrals. -/
theorem initialization_sourceInitialHiddenKickQuadraticScoreFamily_hasCondDistrib
    (n r : ℕ) (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (hscoreMeasurable : Measurable
      (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
        sourceInitialHiddenKickQuadraticScoreFamily target v a ex.1 ex.2)) :
    HasCondDistrib
      (fun z : InitializationCoordinate n r → ℝ ↦
        sourceInitialHiddenKickQuadraticScoreFamily target v a
          (nonAmplitudeEnvironmentTuple n r z)
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z))
      (nonAmplitudeEnvironmentTuple n r)
      (initializationSourceInitialHiddenKickQuadraticScoreFamilyConditionalKernel n r target v a)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  have henvironment : Measurable (nonAmplitudeEnvironmentTuple n r) := by
    unfold nonAmplitudeEnvironmentTuple
    exact measurable_pi_lambda _ fun j ↦ measurable_pi_apply (j : InitializationCoordinate n r)
  simpa only [initializationSourceInitialHiddenKickQuadraticScoreFamilyConditionalKernel] using
    IndepFun.hasCondDistrib_parametric_map
    (initialization_standardizedOutputAmplitudeEuclideanVector_indepFun_nonAmplitudeEnvironmentTuple
      n r)
      henvironment
      (measurable_initializationStandardizedOutputAmplitudeEuclideanVector_quadratic
        n r)
      (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
        sourceInitialHiddenKickQuadraticScoreFamily target v a ex.1 ex.2)
      hscoreMeasurable

/-- Every quadratic-score conditional fiber is the pushforward of the fixed
standardized-amplitude law by the corresponding frozen degree-two map. -/
theorem initializationSourceInitialHiddenKickQuadraticScoreFamilyConditionalKernel_apply
    (n r : ℕ) (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (hscoreMeasurable : Measurable
      (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
        sourceInitialHiddenKickQuadraticScoreFamily target v a ex.1 ex.2))
    (e : NonAmplitudeEnvironment n r) :
    initializationSourceInitialHiddenKickQuadraticScoreFamilyConditionalKernel n r target v a e =
      ((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
        (initializationStandardizedOutputAmplitudeEuclideanVector n r)).map
        (sourceInitialHiddenKickQuadraticScoreFamily target v a e) := by
  ext s hs
  rw [initializationSourceInitialHiddenKickQuadraticScoreFamilyConditionalKernel,
    Kernel.map_apply' _ hscoreMeasurable e hs,
    Kernel.id_prod_apply' _ e (hscoreMeasurable hs), Kernel.const_apply]
  have hfixed : Measurable (sourceInitialHiddenKickQuadraticScoreFamily target v a e) :=
    hscoreMeasurable.comp (measurable_const.prodMk measurable_id)
  rw [Measure.map_apply hfixed hs]
  congr 1

/-- A rank-five linearization certificate for the literal quadratic five-score
field on an exposed-environment event.  The `linear` component has the usual
Gaussian covariance, while `remainder` contains every genuinely quadratic
term.  Its smallness is charged through `good` instead of assumed away. -/
structure HasSourceInitialHiddenKickQuadraticFiveRankCertificateOn
    (n r : ℕ) (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (E : Set (NonAmplitudeEnvironment n r)) (sigma delta eta : ℝ) : Type where
  linear : NonAmplitudeEnvironment n r →
    InitialAmplitudeEuclideanSpace n →L[ℝ] EuclideanSpace ℝ (Fin 5)
  remainder : NonAmplitudeEnvironment n r →
    InitialAmplitudeEuclideanSpace n → EuclideanSpace ℝ (Fin 5)
  good : NonAmplitudeEnvironment n r → Set (InitialAmplitudeEuclideanSpace n)
  split : ∀ e ∈ E, ∀ xi,
    sourceInitialHiddenKickQuadraticScoreFamilyEuclidean target v a e xi =
      linear e xi + remainder e xi
  remainder_bound : ∀ e ∈ E, ∀ xi ∈ good e, ‖remainder e xi‖ ≤ delta
  good_compl_measure_le : ∀ e ∈ E,
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | initializationStandardizedOutputAmplitudeEuclideanVector n r z ∈ (good e)ᶜ} ≤
      ENNReal.ofReal eta
  fifth_singular : ∀ e ∈ E,
    sigma ≤ LinearMap.singularValues
      ((Real.sqrt (1 / 3 : ℝ) • linear e).toLinearMap) 4

private theorem covariance_scaled_sourceInitialHiddenKickQuadratic_linearization
    {n r : ℕ} (hn : n ≠ 0)
    (L : InitialAmplitudeEuclideanSpace n →L[ℝ] EuclideanSpace ℝ (Fin 5))
    (u w : EuclideanSpace ℝ (Fin 5)) :
    cov[fun z ↦ inner ℝ u
          (L (initializationStandardizedOutputAmplitudeEuclideanVector n r z)),
      fun z ↦ inner ℝ w
          (L (initializationStandardizedOutputAmplitudeEuclideanVector n r z));
      initializationProbabilitySpace n r] =
      inner ℝ u (((Real.sqrt (1 / 3 : ℝ) • L).toLinearMap ∘ₗ
        ((Real.sqrt (1 / 3 : ℝ) • L).toLinearMap).adjoint) w) := by
  rw [covariance_initializationStandardizedOutputAmplitudeEuclidean_inner_comp hn L]
  have hadjoint : ((Real.sqrt (1 / 3 : ℝ) • L).toLinearMap).adjoint =
      (Real.sqrt (1 / 3 : ℝ) • ContinuousLinearMap.adjoint L).toLinearMap := by
    rw [ContinuousLinearMap.adjoint_toLinearMap]
    simp
  rw [hadjoint]
  change (1 / 3 : ℝ) * inner ℝ u (L (ContinuousLinearMap.adjoint L w)) =
    inner ℝ u (Real.sqrt (1 / 3 : ℝ) •
      L (Real.sqrt (1 / 3 : ℝ) • ContinuousLinearMap.adjoint L w))
  rw [map_smul, smul_smul, real_inner_smul_right]
  rw [Real.mul_self_sqrt (by norm_num : 0 ≤ (1 / 3 : ℝ))]

/-- At one frozen environment, a rank-five Gaussian linearization plus a
controlled quadratic remainder gives the genuine fifth-power small-ball
bound for the Euclidean norm of the literal quadratic score. -/
theorem measure_sourceInitialHiddenKickQuadraticScoreFamilyEuclidean_norm_le_of_rank_certificate
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (E : Set (NonAmplitudeEnvironment n r)) (sigma delta eta : ℝ)
    (certificate : HasSourceInitialHiddenKickQuadraticFiveRankCertificateOn
      n r target v a E sigma delta eta)
    (hn : n ≠ 0) {e : NonAmplitudeEnvironment n r} (he : e ∈ E)
    {u : ℝ} (hsigma : 0 < sigma) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ‖sourceInitialHiddenKickQuadraticScoreFamilyEuclidean target v a e
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ≤ u} ≤
      ENNReal.ofReal eta +
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
          ENNReal.ofReal (2 * (u + delta))) ^ 5 := by
  let P : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let xi : (InitializationCoordinate n r → ℝ) → InitialAmplitudeEuclideanSpace n :=
    initializationStandardizedOutputAmplitudeEuclideanVector n r
  let L := certificate.linear e
  let R := certificate.remainder e
  let G : Set (InitializationCoordinate n r → ℝ) := {z | xi z ∈ certificate.good e}
  let X : (InitializationCoordinate n r → ℝ) → EuclideanSpace ℝ (Fin 5) := fun z ↦
    sourceInitialHiddenKickQuadraticScoreFamilyEuclidean target v a e (xi z)
  let Y : (InitializationCoordinate n r → ℝ) → EuclideanSpace ℝ (Fin 5) := fun z ↦ L (xi z)
  let C : ℝ≥0∞ :=
    (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
      ENNReal.ofReal (2 * (u + delta))) ^ 5
  have hGaussian : HasGaussianLaw Y P := by
    simpa only [Y, P, xi, L] using
      (initialization_standardizedOutputAmplitudeEuclideanVector_hasGaussianLaw n r).map_fun L
  have hlinearSmall : P {z | ‖Y z‖ ≤ u + delta} ≤ C := by
    simpa only [Y, P, L, C, zero_add] using
      measure_norm_const_add_le_of_hilbertGaussian_fifthMargin
        (0 : EuclideanSpace ℝ (Fin 5)) hGaussian
        ((Real.sqrt (1 / 3 : ℝ) • L).toLinearMap)
        (fun b c ↦ covariance_scaled_sourceInitialHiddenKickQuadratic_linearization hn L b c)
        hsigma (certificate.fifth_singular e he)
  have hsubset : {z | ‖X z‖ ≤ u} ⊆ Gᶜ ∪ {z | ‖Y z‖ ≤ u + delta} := by
    intro z hz
    by_cases hzG : z ∈ G
    · right
      have hsplit := certificate.split e he (xi z)
      have hremainder := certificate.remainder_bound e he (xi z) hzG
      change ‖L (xi z)‖ ≤ u + delta
      rw [show L (xi z) = X z - R (xi z) by
        rw [show X z = L (xi z) + R (xi z) by exact hsplit]
        simp]
      exact (norm_sub_le _ _).trans (add_le_add hz hremainder)
    · exact Or.inl hzG
  have htail : P Gᶜ ≤ ENNReal.ofReal eta := by
    change P {z | xi z ∉ certificate.good e} ≤ ENNReal.ofReal eta
    simpa only [P, xi, Set.mem_compl_iff] using certificate.good_compl_measure_le e he
  calc
    P {z | ‖X z‖ ≤ u} ≤ P (Gᶜ ∪ {z | ‖Y z‖ ≤ u + delta}) := measure_mono hsubset
    _ ≤ P Gᶜ + P {z | ‖Y z‖ ≤ u + delta} := measure_union_le _ _
    _ ≤ ENNReal.ofReal eta + C := add_le_add htail hlinearSmall
    _ = ENNReal.ofReal eta +
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
          ENNReal.ofReal (2 * (u + delta))) ^ 5 := by
      rfl

/-- A coordinatewise radius-`t` box in five dimensions lies in the Euclidean
ball of radius `√5 t`. -/
theorem norm_sourceInitialHiddenKickQuadraticScoreFamilyEuclidean_le_sqrt_five_mul_of_abs_le
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (e : NonAmplitudeEnvironment n r) (xi : InitialAmplitudeEuclideanSpace n)
    {t : ℝ} (ht : 0 ≤ t)
    (hbox : ∀ j, |sourceInitialHiddenKickQuadraticScoreFamily target v a e xi j| ≤ t) :
    ‖sourceInitialHiddenKickQuadraticScoreFamilyEuclidean target v a e xi‖ ≤
      Real.sqrt (5 : ℝ) * t := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) ht)).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    ∑ j, (sourceInitialHiddenKickQuadraticScoreFamilyEuclidean target v a e xi j) ^ 2 =
        ∑ j, (sourceInitialHiddenKickQuadraticScoreFamily target v a e xi j) ^ 2 := by
          apply Finset.sum_congr rfl
          intro j _
          rw [sourceInitialHiddenKickQuadraticScoreFamilyEuclidean_apply]
    _ ≤ ∑ _ : Fin 5, t ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      rw [← sq_abs]
      exact (sq_le_sq₀ (abs_nonneg _) ht).mpr (hbox j)
    _ = (Real.sqrt (5 : ℝ) * t) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : 0 ≤ (5 : ℝ))]
      norm_num

/-- The rank-five certificate yields a fifth-power small-ball bound for the
literal source score in the usual coordinatewise box. -/
theorem measure_sourceInitialHiddenKickQuadraticScoreFamily_finFive_abs_le_of_rank_certificate
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (E : Set (NonAmplitudeEnvironment n r)) (sigma delta eta : ℝ)
    (certificate : HasSourceInitialHiddenKickQuadraticFiveRankCertificateOn
      n r target v a E sigma delta eta)
    (hn : n ≠ 0) {e : NonAmplitudeEnvironment n r} (he : e ∈ E)
    {t : ℝ} (ht : 0 ≤ t) (hsigma : 0 < sigma) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (finiteFiveAbsBoxEvent
        (fun z ↦ sourceInitialHiddenKickQuadraticScoreFamily target v a e
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)) t) ≤
      ENNReal.ofReal eta +
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
          ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) * t + delta))) ^ 5 := by
  let P : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let xi : (InitializationCoordinate n r → ℝ) → InitialAmplitudeEuclideanSpace n :=
    initializationStandardizedOutputAmplitudeEuclideanVector n r
  have hboxNorm : finiteFiveAbsBoxEvent
      (fun z ↦ sourceInitialHiddenKickQuadraticScoreFamily target v a e (xi z)) t ⊆
      {z | ‖sourceInitialHiddenKickQuadraticScoreFamilyEuclidean target v a e (xi z)‖ ≤
        Real.sqrt (5 : ℝ) * t} := by
    intro z hz
    exact norm_sourceInitialHiddenKickQuadraticScoreFamilyEuclidean_le_sqrt_five_mul_of_abs_le
      target v a e (xi z) ht hz
  calc
    P (finiteFiveAbsBoxEvent
        (fun z ↦ sourceInitialHiddenKickQuadraticScoreFamily target v a e (xi z)) t) ≤
        P {z | ‖sourceInitialHiddenKickQuadraticScoreFamilyEuclidean target v a e (xi z)‖ ≤
          Real.sqrt (5 : ℝ) * t} := measure_mono hboxNorm
    _ ≤ ENNReal.ofReal eta +
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
          ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) * t + delta))) ^ 5 :=
      measure_sourceInitialHiddenKickQuadraticScoreFamilyEuclidean_norm_le_of_rank_certificate
        target v a E sigma delta eta certificate hn he hsigma

/-- The fiberwise rank certificate integrates to the literal initialized
five-score small-ball estimate, charging only the bad environment set and the
explicit quadratic-remainder tail. -/
theorem measure_initializationActualHiddenKickScoreFamily_finFive_abs_le_of_rank_certificate_on
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (E : Set (NonAmplitudeEnvironment n r)) (hE : MeasurableSet E)
    (sigma delta eta : ℝ)
    (certificate : HasSourceInitialHiddenKickQuadraticFiveRankCertificateOn
      n r target v a E sigma delta eta)
    (hscoreMeasurable : Measurable
      (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
        sourceInitialHiddenKickQuadraticScoreFamily target v a ex.1 ex.2))
    (hn : n ≠ 0) {t : ℝ} (ht : 0 ≤ t) (hsigma : 0 < sigma) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (finiteFiveAbsBoxEvent (initializationActualHiddenKickScoreFamily n r 5 target v a) t) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r) Eᶜ +
        (ENNReal.ofReal eta +
          (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
            ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) * t + delta))) ^ 5) := by
  let P : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := nonAmplitudeEnvironmentTuple n r
  let Y := fun z : InitializationCoordinate n r → ℝ ↦
    sourceInitialHiddenKickQuadraticScoreFamily target v a (X z)
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z)
  let kappa := initializationSourceInitialHiddenKickQuadraticScoreFamilyConditionalKernel n r
    target v a
  let B : Set (Fin 5 → ℝ) := finiteFiveAbsBoxEvent id t
  let c : ℝ≥0∞ := ENNReal.ofReal eta +
    (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
      ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) * t + delta))) ^ 5
  let _ : IsProbabilityMeasure P := by
    dsimp [P]
    infer_instance
  have hcond : HasCondDistrib Y X kappa P := by
    simpa only [Y, X, kappa, P] using
      initialization_sourceInitialHiddenKickQuadraticScoreFamily_hasCondDistrib
        n r target v a hscoreMeasurable
  let _ : IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationStandardizedOutputAmplitudeEuclideanVector n r)) := by
    apply Measure.isProbabilityMeasure_map
    have hxi := measurable_initializationStandardizedOutputAmplitudeEuclideanVector_quadratic n r
    exact hxi.aemeasurable
  let _ : IsMarkovKernel kappa := by
    dsimp only [kappa, initializationSourceInitialHiddenKickQuadraticScoreFamilyConditionalKernel]
    exact Kernel.IsMarkovKernel.map _ hscoreMeasurable
  let _ : IsSFiniteKernel kappa := by infer_instance
  have hB : MeasurableSet B := by
    change MeasurableSet {x : Fin 5 → ℝ | ∀ i, |x i| ≤ t}
    rw [show {x : Fin 5 → ℝ | ∀ i, |x i| ≤ t} =
        ⋂ i, {x : Fin 5 → ℝ | |x i| ≤ t} by
      ext x
      simp]
    apply MeasurableSet.iInter
    intro i
    exact measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply i))
      measurable_const
  have hkernel : ∀ e ∈ E, kappa e B ≤ c := by
    intro e he
    have hfixedMeasurable : Measurable
        (fun xi : InitialAmplitudeEuclideanSpace n ↦
          sourceInitialHiddenKickQuadraticScoreFamily target v a e xi) :=
      hscoreMeasurable.comp (measurable_const.prodMk measurable_id)
    change initializationSourceInitialHiddenKickQuadraticScoreFamilyConditionalKernel
      n r target v a e B ≤ c
    rw [initializationSourceInitialHiddenKickQuadraticScoreFamilyConditionalKernel_apply
        n r target v a hscoreMeasurable e,
      Measure.map_apply hfixedMeasurable hB,
      Measure.map_apply
        (measurable_initializationStandardizedOutputAmplitudeEuclideanVector_quadratic n r)
        (hfixedMeasurable hB)]
    change P (finiteFiveAbsBoxEvent
      (fun z ↦ sourceInitialHiddenKickQuadraticScoreFamily target v a e
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)) t) ≤ c
    exact measure_sourceInitialHiddenKickQuadraticScoreFamily_finFive_abs_le_of_rank_certificate
      target v a E sigma delta eta certificate hn he ht hsigma
  have hmeasure :=
    HasCondDistrib.measure_preimage_le_measure_map_compl_add_of_forall_on hcond hE hB hkernel
  change P (Y ⁻¹' B) ≤ P.map X Eᶜ + c at hmeasure
  have hY_actual : Y = initializationActualHiddenKickScoreFamily n r 5 target v a := by
    funext z
    exact sourceInitialHiddenKickQuadraticScoreFamily_initialized_eq_actual target v a hn z
  rw [hY_actual] at hmeasure
  change P (finiteFiveAbsBoxEvent (initializationActualHiddenKickScoreFamily n r 5 target v a) t) ≤
    P.map X Eᶜ + c at hmeasure
  simpa only [P, X, c] using hmeasure

end

end MMNNTrain
