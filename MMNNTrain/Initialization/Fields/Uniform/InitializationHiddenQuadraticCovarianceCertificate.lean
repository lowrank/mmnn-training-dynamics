import MMNNTrain.Scaffold.Probability.SmallBall.GaussianHilbertCovarianceFiveSmallBallEigenfamily
import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenQuadraticRemainderAmplitudeTail
import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenQuadraticQuantitativeRankMargin
import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenQuadraticRowGramCovariance

/-!
The covariance-eigenfamily version of the hidden quadratic-score certificate.

For the linear part of the literal five-score field, a lower covariance
eigenfamily is exactly what the Gaussian small-ball argument consumes.  This
avoids an otherwise redundant conversion through the fifth singular value.
The remaining determinant, trace, coefficient-envelope, and remainder-tail
estimates stay explicit: this file makes no analytic probability assertion
for any one of them.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real

noncomputable section

/-- A rank-five certificate stated directly in the covariance coordinates
used by the finite-dimensional Gaussian small-ball estimate. -/
structure HasSourceInitialHiddenKickQuadraticFiveCovarianceCertificateOn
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
  covariance_eigenfamily : ∀ e ∈ E,
    ∃ b : Fin 5 → EuclideanSpace ℝ (Fin 5), ∃ lambda : Fin 5 → ℝ,
      Orthonormal ℝ b ∧
        (∀ i,
          (((Real.sqrt (1 / 3 : ℝ) • linear e).toLinearMap) ∘ₗ
              ((Real.sqrt (1 / 3 : ℝ) • linear e).toLinearMap).adjoint) (b i) =
            lambda i • b i) ∧
        ∀ i, sigma ^ 2 ≤ lambda i

private theorem measurable_initializationStandardizedOutputAmplitudeEuclideanVector_for_covariance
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

/-- The standardized-amplitude covariance of a continuous linear map has the
normalization used by the covariance-eigenfamily certificate. -/
theorem covariance_scaled_sourceInitialHiddenKickQuadratic_linearization
    {n r : ℕ} (hn : n ≠ 0)
    (L : InitialAmplitudeEuclideanSpace n →L[ℝ] EuclideanSpace ℝ (Fin 5))
    (u w : EuclideanSpace ℝ (Fin 5)) :
    cov[fun z ↦ inner ℝ u
          (L (initializationStandardizedOutputAmplitudeEuclideanVector n r z)),
      fun z ↦ inner ℝ w
          (L (initializationStandardizedOutputAmplitudeEuclideanVector n r z));
      initializationProbabilitySpace n r] =
      inner ℝ u ((((Real.sqrt (1 / 3 : ℝ) • L).toLinearMap) ∘ₗ
        ((Real.sqrt (1 / 3 : ℝ) • L).toLinearMap).adjoint) w) := by
  rw [covariance_initializationStandardizedOutputAmplitudeEuclidean_inner_comp hn L]
  have hadjoint : (Real.sqrt (1 / 3 : ℝ) • L).toLinearMap.adjoint =
      (Real.sqrt (1 / 3 : ℝ) • ContinuousLinearMap.adjoint L).toLinearMap := by
    rw [ContinuousLinearMap.adjoint_toLinearMap]
    simp
  rw [hadjoint]
  change (1 / 3 : ℝ) * inner ℝ u (L (ContinuousLinearMap.adjoint L w)) =
    inner ℝ u (Real.sqrt (1 / 3 : ℝ) •
      L (Real.sqrt (1 / 3 : ℝ) • ContinuousLinearMap.adjoint L w))
  rw [map_smul, smul_smul, real_inner_smul_right]
  rw [Real.mul_self_sqrt (by norm_num : 0 ≤ (1 / 3 : ℝ))]

/-- A lower covariance eigenfamily and a charged remainder event give the
literal Euclidean hidden-score small-ball bound. -/
theorem
    measure_sourceInitialHiddenKickQuadraticScoreFamilyEuclidean_norm_le_of_covarianceCertificate
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (E : Set (NonAmplitudeEnvironment n r)) (sigma delta eta : ℝ)
    (certificate : HasSourceInitialHiddenKickQuadraticFiveCovarianceCertificateOn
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
  obtain ⟨b, lambda, hb, heigen, hlower⟩ := certificate.covariance_eigenfamily e he
  have hlinearSmall : P {z | ‖Y z‖ ≤ u + delta} ≤ C := by
    simpa only [Y, P, L, C, zero_add] using
      measure_norm_const_add_le_of_hilbertGaussian_eigenfamily
        (0 : EuclideanSpace ℝ (Fin 5)) hGaussian
        (((Real.sqrt (1 / 3 : ℝ) • L).toLinearMap) ∘ₗ
          ((Real.sqrt (1 / 3 : ℝ) • L).toLinearMap).adjoint)
        (fun x y ↦ covariance_scaled_sourceInitialHiddenKickQuadratic_linearization hn L x y)
        b hb lambda heigen hsigma hlower
  have hsubset : {z | ‖X z‖ ≤ u} ⊆ Gᶜ ∪ {z | ‖Y z‖ ≤ u + delta} := by
    intro z hz
    by_cases hzG : z ∈ G
    · right
      have hsplit := certificate.split e he (xi z)
      have hremainder := certificate.remainder_bound e he (xi z) hzG
      change ‖Y z‖ ≤ u + delta
      rw [show Y z = X z - R (xi z) by
        rw [show X z = L (xi z) + R (xi z) by exact hsplit]
        simp [Y, L]]
      exact (norm_sub_le _ _).trans (add_le_add hz hremainder)
    · exact Or.inl hzG
  have htail : P Gᶜ ≤ ENNReal.ofReal eta := by
    rw [show Gᶜ = {z | xi z ∈ (certificate.good e)ᶜ} by
      ext z
      simp [G]]
    simpa only [P, xi] using
      certificate.good_compl_measure_le e he
  calc
    P {z | ‖X z‖ ≤ u} ≤ P (Gᶜ ∪ {z | ‖Y z‖ ≤ u + delta}) := measure_mono hsubset
    _ ≤ P Gᶜ + P {z | ‖Y z‖ ≤ u + delta} := measure_union_le _ _
    _ ≤ ENNReal.ofReal eta + C := add_le_add htail hlinearSmall
    _ = ENNReal.ofReal eta +
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
          ENNReal.ofReal (2 * (u + delta))) ^ 5 := by
      rfl

/-- The covariance certificate has the same coordinatewise five-box
consequence as the singular-value certificate. -/
theorem measure_sourceInitialHiddenKickQuadraticScoreFamily_finFive_abs_le_of_covarianceCertificate
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (E : Set (NonAmplitudeEnvironment n r)) (sigma delta eta : ℝ)
    (certificate : HasSourceInitialHiddenKickQuadraticFiveCovarianceCertificateOn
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
      measure_sourceInitialHiddenKickQuadraticScoreFamilyEuclidean_norm_le_of_covarianceCertificate
        target v a E sigma delta eta certificate hn he hsigma

/-- The fiberwise covariance certificate integrates to the actual initialized
five-score small-box estimate, with only the environment complement and the
charged remainder tail outside the fifth-power Gaussian term. -/
theorem measure_initializationActualHiddenKickScoreFamily_finFive_abs_le_of_covarianceCertificate_on
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (E : Set (NonAmplitudeEnvironment n r)) (hE : MeasurableSet E)
    (sigma delta eta : ℝ)
    (certificate : HasSourceInitialHiddenKickQuadraticFiveCovarianceCertificateOn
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
  let _ : IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationStandardizedOutputAmplitudeEuclideanVector n r)) := by
    apply Measure.isProbabilityMeasure_map
    exact (measurable_initializationStandardizedOutputAmplitudeEuclideanVector_for_covariance
      n r).aemeasurable
  have hcond : HasCondDistrib Y X kappa P := by
    simpa only [Y, X, kappa, P] using
      initialization_sourceInitialHiddenKickQuadraticScoreFamily_hasCondDistrib
        n r target v a hscoreMeasurable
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
        (measurable_initializationStandardizedOutputAmplitudeEuclideanVector_for_covariance n r)
        (hfixedMeasurable hB)]
    change P (finiteFiveAbsBoxEvent
      (fun z ↦ sourceInitialHiddenKickQuadraticScoreFamily target v a e
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)) t) ≤ c
    exact
      measure_sourceInitialHiddenKickQuadraticScoreFamily_finFive_abs_le_of_covarianceCertificate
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

/-- Determinant and trace bounds for the literal row Gram instantiate the
covariance certificate directly, eliminating the separate fifth-singular
margin hypothesis. -/
noncomputable def hasSourceInitialHiddenKickQuadraticFiveCovarianceCertificateOn_of_literalLinearization
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (E : Set (NonAmplitudeEnvironment n r)) (sigma delta eta d T : ℝ)
    (htarget : Continuous target) (hv : ∀ j, Continuous (v j))
    (good : NonAmplitudeEnvironment n r → Set (InitialAmplitudeEuclideanSpace n))
    (hremainder_bound : ∀ e ∈ E, ∀ xi ∈ good e,
      ‖sourceInitialHiddenKickQuadraticLiteralRemainder target v a e xi‖ ≤ delta)
    (hgood_compl_measure_le : ∀ e ∈ E,
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | initializationStandardizedOutputAmplitudeEuclideanVector n r z ∈ (good e)ᶜ} ≤
          ENNReal.ofReal eta)
    (hdet : ∀ e ∈ E,
      d ≤ (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target v a e).det)
    (htrace : ∀ e ∈ E,
      (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target v a e).trace ≤ T)
    (hT : 0 < T) (hsigma : sigma ^ 2 ≤ (1 / 3 : ℝ) * (d / T ^ 4)) :
    HasSourceInitialHiddenKickQuadraticFiveCovarianceCertificateOn n r target v a E sigma delta
      eta := by
  refine
    { linear := sourceInitialHiddenKickQuadraticLiteralLinearization target v a
      remainder := sourceInitialHiddenKickQuadraticLiteralRemainder target v a
      good := good
      split := ?_
      remainder_bound := hremainder_bound
      good_compl_measure_le := hgood_compl_measure_le
      covariance_eigenfamily := ?_ }
  · intro e he xi
    exact sourceInitialHiddenKickQuadraticScoreFamilyEuclidean_eq_literalLinearization_add
      target v a e xi htarget hv
  · intro e he
    obtain ⟨b, lambda, hb, heigen, hlower⟩ :=
      exists_scaledLiteralLinearization_covarianceEigenfamily_of_det_lower_trace_upper
        target v a e (hdet e he) (htrace e he) hT
    exact ⟨b, lambda, hb, heigen, fun i ↦ hsigma.trans (hlower i)⟩

/-- The amplitude-box remainder tail combines with literal determinant and
trace lower/upper bounds to give a fully explicit covariance certificate.
Its remainder radius is intentionally the coarse box radius; the sharper
Gaussian-chaos tail is a separate future replacement. -/
noncomputable def hasSourceInitialHiddenKickQuadraticFiveCovarianceCertificateOn_of_amplitudeBox
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (E : Set (NonAmplitudeEnvironment n r)) (sigma B K d T : ℝ)
    (hn : n ≠ 0) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (htarget : Continuous target) (hv : ∀ j, Continuous (v j))
    (hcoeff : ∀ e ∈ E, ∀ j k l,
      |initialHiddenKickScoreQuadraticCoefficient e (v j) (a j) k l| ≤ K)
    (hdet : ∀ e ∈ E,
      d ≤ (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target v a e).det)
    (htrace : ∀ e ∈ E,
      (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target v a e).trace ≤ T)
    (hT : 0 < T) (hsigma : sigma ^ 2 ≤ (1 / 3 : ℝ) * (d / T ^ 4)) :
    HasSourceInitialHiddenKickQuadraticFiveCovarianceCertificateOn n r target v a E sigma
      (sourceInitialHiddenKickQuadraticAmplitudeBoxRemainderBound n B K)
      (sourceInitialHiddenKickQuadraticAmplitudeBoxTailBudget n B) := by
  apply hasSourceInitialHiddenKickQuadraticFiveCovarianceCertificateOn_of_literalLinearization
    target v a E sigma
    (sourceInitialHiddenKickQuadraticAmplitudeBoxRemainderBound n B K)
    (sourceInitialHiddenKickQuadraticAmplitudeBoxTailBudget n B) d T htarget hv
    (fun _ ↦ sourceInitialHiddenKickQuadraticAmplitudeBox n B)
  · intro e he xi hxi
    exact norm_sourceInitialHiddenKickQuadraticLiteralRemainder_le_of_coefficient_envelope
      target v a e xi hB hK hxi (hcoeff e he)
  · intro e he
    exact initializationStandardizedOutputAmplitude_quadraticAmplitudeBox_compl_measure_le n r hn hB
  · exact hdet
  · exact htrace
  · exact hT
  · exact hsigma

/-- A selected environment event inside the measurable determinant-and-entry
margin event supplies the covariance part of the certificate without a
separate trace hypothesis. -/
noncomputable def hasSourceInitialHiddenKickQuadraticFiveCovarianceCertificateOn_of_quantitativeMargin
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (E : Set (NonAmplitudeEnvironment n r)) (sigma delta eta d B : ℝ)
    (htarget : Continuous target) (hv : ∀ j, Continuous (v j))
    (good : NonAmplitudeEnvironment n r → Set (InitialAmplitudeEuclideanSpace n))
    (hremainder_bound : ∀ e ∈ E, ∀ xi ∈ good e,
      ‖sourceInitialHiddenKickQuadraticLiteralRemainder target v a e xi‖ ≤ delta)
    (hgood_compl_measure_le : ∀ e ∈ E,
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | initializationStandardizedOutputAmplitudeEuclideanVector n r z ∈ (good e)ᶜ} ≤
          ENNReal.ofReal eta)
    (hE : E ⊆ sourceInitialHiddenKickQuadraticLiteralLinearizationQuantitativeMarginEvent
      target v a d B)
    (hT : 0 < 5 * (n : ℝ) * B ^ 2)
    (hsigma : sigma ^ 2 ≤ (1 / 3 : ℝ) * (d / (5 * (n : ℝ) * B ^ 2) ^ 4)) :
    HasSourceInitialHiddenKickQuadraticFiveCovarianceCertificateOn n r target v a E sigma delta
      eta := by
  apply hasSourceInitialHiddenKickQuadraticFiveCovarianceCertificateOn_of_literalLinearization
    target v a E sigma delta eta d (5 * (n : ℝ) * B ^ 2) htarget hv good
    hremainder_bound hgood_compl_measure_le
  · intro e he
    rcases (mem_sourceInitialHiddenKickQuadraticLiteralLinearizationQuantitativeMarginEvent_iff
      target v a d B e).mp (hE he) with ⟨hdet, _⟩
    exact hdet
  · intro e he
    exact sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram_trace_le_of_entry_envelope
      target v a e
      ((mem_sourceInitialHiddenKickQuadraticLiteralLinearizationQuantitativeMarginEvent_iff
        target v a d B e).mp (hE he)).2
  · exact hT
  · exact hsigma

/-- The standardized-amplitude box now gives a concrete covariance
certificate as soon as the selected environment is contained in the
quantitative determinant-and-linear-coefficient event.  The two coefficient
envelopes are intentionally separate: `B` controls the linear row Gram,
while `K` controls the quadratic remainder. -/
noncomputable def
    hasSourceInitialHiddenKickQuadraticFiveCovarianceCertificateOn_of_amplitudeBox_on_margin
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (E : Set (NonAmplitudeEnvironment n r)) (sigma A B K d : ℝ)
    (hn : n ≠ 0) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (htarget : Continuous target) (hv : ∀ j, Continuous (v j))
    (hquadratic : ∀ e ∈ E, ∀ j k l,
      |initialHiddenKickScoreQuadraticCoefficient e (v j) (a j) k l| ≤ K)
    (hE : E ⊆ sourceInitialHiddenKickQuadraticLiteralLinearizationQuantitativeMarginEvent
      target v a d B)
    (hT : 0 < 5 * (n : ℝ) * B ^ 2)
    (hsigma : sigma ^ 2 ≤ (1 / 3 : ℝ) * (d / (5 * (n : ℝ) * B ^ 2) ^ 4)) :
    HasSourceInitialHiddenKickQuadraticFiveCovarianceCertificateOn n r target v a E sigma
      (sourceInitialHiddenKickQuadraticAmplitudeBoxRemainderBound n A K)
      (sourceInitialHiddenKickQuadraticAmplitudeBoxTailBudget n A) := by
  apply hasSourceInitialHiddenKickQuadraticFiveCovarianceCertificateOn_of_quantitativeMargin
    target v a E sigma
    (sourceInitialHiddenKickQuadraticAmplitudeBoxRemainderBound n A K)
    (sourceInitialHiddenKickQuadraticAmplitudeBoxTailBudget n A) d B htarget hv
    (fun _ ↦ sourceInitialHiddenKickQuadraticAmplitudeBox n A)
  · intro e he xi hxi
    exact norm_sourceInitialHiddenKickQuadraticLiteralRemainder_le_of_coefficient_envelope
      target v a e xi hA hK hxi (hquadratic e he)
  · intro e he
    exact initializationStandardizedOutputAmplitude_quadraticAmplitudeBox_compl_measure_le n r hn hA
  · exact hE
  · exact hT
  · exact hsigma

end

end MMNNTrain
