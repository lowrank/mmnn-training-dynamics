import MMNNTrain.Initialization.Reference.InitializationTargetProjectionDirectTaylorHigh
import MMNNTrain.Scaffold.Probability.SmallBall.GaussianFiniteFamilyHilbertSmallBall

/-!
The finite-dimensional Gaussian interface for the projected direct-Taylor
high sector.  The approximation has finite rank, so its range can be given
its induced Borel structure even though the ambient `Lp` space is not used as
a measurable Gaussian codomain.  This file makes that reduction exact; a
uniform fifth singular-value margin remains an analytic hypothesis.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

namespace RealTrigPolynomial

/-- Restrict the projected direct-Taylor high approximation to its finite-dimensional
range.  This is the measurable Gaussian codomain used below. -/
noncomputable def sourceInitialAmplitudeOffTargetOutputDirectTaylorHighRangeApproximation
    (target : RealTrigPolynomial) {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (M : ℕ) (tau : ℝ) :
    InitialAmplitudeEuclideanSpace n →L[ℝ]
      (target.sourceInitialAmplitudeOffTargetOutputDirectTaylorHighApproximation e M tau).range :=
  (target.sourceInitialAmplitudeOffTargetOutputDirectTaylorHighApproximation e M tau).rangeRestrict

/-- Coercing the range-valued high approximation recovers the ambient projected
direct-Taylor approximation exactly. -/
theorem coe_sourceInitialAmplitudeOffTargetOutputDirectTaylorHighRangeApproximation_apply
    (target : RealTrigPolynomial) {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (M : ℕ) (tau : ℝ) (xi : InitialAmplitudeEuclideanSpace n) :
    (target.sourceInitialAmplitudeOffTargetOutputDirectTaylorHighRangeApproximation e M tau xi :
      Lp ℝ 2 normalizedIntervalMeasure) =
      target.sourceInitialAmplitudeOffTargetOutputDirectTaylorHighApproximation e M tau xi := rfl

/-- The range-valued and ambient high approximations have identical norms. -/
theorem norm_sourceInitialAmplitudeOffTargetOutputDirectTaylorHighRangeApproximation_apply
    (target : RealTrigPolynomial) {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (M : ℕ) (tau : ℝ) (xi : InitialAmplitudeEuclideanSpace n) :
    ‖target.sourceInitialAmplitudeOffTargetOutputDirectTaylorHighRangeApproximation
        e M tau xi‖ =
      ‖target.sourceInitialAmplitudeOffTargetOutputDirectTaylorHighApproximation e M tau xi‖ := rfl

/-- With the non-amplitude environment frozen, the finite-rank projected high
approximation is Gaussian in its own range.  No measurable structure on ambient
`Lp` is postulated. -/
theorem hasGaussianLaw_sourceInitialAmplitudeOffTargetOutputDirectTaylorHighRangeApproximation
    (target : RealTrigPolynomial) {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (M : ℕ) (tau : ℝ) :
    let T := target.sourceInitialAmplitudeOffTargetOutputDirectTaylorHighApproximation e M tau
    letI : MeasurableSpace T.range := borel T.range
    letI : BorelSpace T.range := ⟨rfl⟩
    HasGaussianLaw
      (fun z => target.sourceInitialAmplitudeOffTargetOutputDirectTaylorHighRangeApproximation
        e M tau (initializationStandardizedOutputAmplitudeEuclideanVector n r z))
      (initializationProbabilitySpace n r) := by
  let T := target.sourceInitialAmplitudeOffTargetOutputDirectTaylorHighApproximation e M tau
  let _ : MeasurableSpace T.range := borel T.range
  let _ : BorelSpace T.range := ⟨rfl⟩
  exact (initialization_standardizedOutputAmplitudeEuclideanVector_hasGaussianLaw n r).map_fun
    (target.sourceInitialAmplitudeOffTargetOutputDirectTaylorHighRangeApproximation e M tau)

/-- The covariance of the range-valued projected high approximation is one third
of its deterministic Gram operator. -/
theorem covariance_sourceInitialAmplitudeOffTargetOutputDirectTaylorHighRangeApproximation
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0)
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (tau : ℝ)
    (a b :
      (target.sourceInitialAmplitudeOffTargetOutputDirectTaylorHighApproximation e M tau).range) :
    let T := target.sourceInitialAmplitudeOffTargetOutputDirectTaylorHighApproximation e M tau
    letI : MeasurableSpace T.range := borel T.range
    letI : BorelSpace T.range := ⟨rfl⟩
    cov[fun z => inner ℝ a
          (target.sourceInitialAmplitudeOffTargetOutputDirectTaylorHighRangeApproximation
            e M tau (initializationStandardizedOutputAmplitudeEuclideanVector n r z)),
      fun z => inner ℝ b
          (target.sourceInitialAmplitudeOffTargetOutputDirectTaylorHighRangeApproximation
            e M tau (initializationStandardizedOutputAmplitudeEuclideanVector n r z));
      initializationProbabilitySpace n r] =
      (1 / 3 : ℝ) * inner ℝ a
        (target.sourceInitialAmplitudeOffTargetOutputDirectTaylorHighRangeApproximation e M tau
          (ContinuousLinearMap.adjoint
            (target.sourceInitialAmplitudeOffTargetOutputDirectTaylorHighRangeApproximation
              e M tau) b)) := by
  let T := target.sourceInitialAmplitudeOffTargetOutputDirectTaylorHighApproximation e M tau
  let _ : MeasurableSpace T.range := borel T.range
  let _ : BorelSpace T.range := ⟨rfl⟩
  exact covariance_initializationStandardizedOutputAmplitudeEuclidean_inner_comp hn
    (target.sourceInitialAmplitudeOffTargetOutputDirectTaylorHighRangeApproximation e M tau) a b

/-- After rescaling by `√(1 / 3)`, the range-valued projected high approximation
has covariance literally equal to `H H†`. -/
theorem covariance_sourceInitialAmplitudeOffTargetOutputDirectTaylorHighRangeApproximation_eq_gram
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0)
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (tau : ℝ)
    (a b :
      (target.sourceInitialAmplitudeOffTargetOutputDirectTaylorHighApproximation e M tau).range) :
    let T := target.sourceInitialAmplitudeOffTargetOutputDirectTaylorHighApproximation e M tau
    letI : MeasurableSpace T.range := borel T.range
    letI : BorelSpace T.range := ⟨rfl⟩
    let H : InitialAmplitudeEuclideanSpace n →ₗ[ℝ] T.range :=
      (Real.sqrt (1 / 3 : ℝ) •
        target.sourceInitialAmplitudeOffTargetOutputDirectTaylorHighRangeApproximation
          e M tau).toLinearMap
    cov[fun z => inner ℝ a
          (target.sourceInitialAmplitudeOffTargetOutputDirectTaylorHighRangeApproximation
            e M tau (initializationStandardizedOutputAmplitudeEuclideanVector n r z)),
      fun z => inner ℝ b
          (target.sourceInitialAmplitudeOffTargetOutputDirectTaylorHighRangeApproximation
            e M tau (initializationStandardizedOutputAmplitudeEuclideanVector n r z));
      initializationProbabilitySpace n r] =
      inner ℝ a ((H ∘ₗ H.adjoint) b) := by
  let T := target.sourceInitialAmplitudeOffTargetOutputDirectTaylorHighApproximation e M tau
  let _ : MeasurableSpace T.range := borel T.range
  let _ : BorelSpace T.range := ⟨rfl⟩
  let L := target.sourceInitialAmplitudeOffTargetOutputDirectTaylorHighRangeApproximation e M tau
  change cov[fun z => inner ℝ a
          (L (initializationStandardizedOutputAmplitudeEuclideanVector n r z)),
      fun z => inner ℝ b
          (L (initializationStandardizedOutputAmplitudeEuclideanVector n r z));
      initializationProbabilitySpace n r] =
      inner ℝ a
        (((Real.sqrt (1 / 3 : ℝ) • L).toLinearMap ∘ₗ
          (Real.sqrt (1 / 3 : ℝ) • L).toLinearMap.adjoint) b)
  rw [covariance_initializationStandardizedOutputAmplitudeEuclidean_inner_comp hn L]
  have hadjoint : (Real.sqrt (1 / 3 : ℝ) • L).toLinearMap.adjoint =
      (Real.sqrt (1 / 3 : ℝ) • ContinuousLinearMap.adjoint L).toLinearMap := by
    rw [ContinuousLinearMap.adjoint_toLinearMap]
    simp
  rw [hadjoint]
  change (1 / 3 : ℝ) * inner ℝ a (L (ContinuousLinearMap.adjoint L b)) =
    inner ℝ a
      (Real.sqrt (1 / 3 : ℝ) •
        L (Real.sqrt (1 / 3 : ℝ) • ContinuousLinearMap.adjoint L b))
  rw [map_smul, smul_smul, real_inner_smul_right]
  rw [Real.mul_self_sqrt (by norm_num : 0 ≤ (1 / 3 : ℝ))]

/-- A fifth singular-value margin for the finite-dimensional range of the
projected direct-Taylor high approximation gives a fifth-power small-ball
bound for that approximation.  The margin is deliberately left as the sole
analytic input. -/
theorem measure_sourceInitialAmplitudeOffTargetOutputDirectTaylorHighRangeApproximation_norm_le
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0)
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (tau : ℝ)
    {sigma u : ℝ} (hsigma : 0 < sigma)
    (hsingular : sigma ≤ LinearMap.singularValues
      ((Real.sqrt (1 / 3 : ℝ) •
        target.sourceInitialAmplitudeOffTargetOutputDirectTaylorHighRangeApproximation
          e M tau).toLinearMap) 4) :
    let T := target.sourceInitialAmplitudeOffTargetOutputDirectTaylorHighApproximation e M tau
    letI : MeasurableSpace T.range := borel T.range
    letI : BorelSpace T.range := ⟨rfl⟩
    (initializationProbabilitySpace n r)
      {z | ‖target.sourceInitialAmplitudeOffTargetOutputDirectTaylorHighRangeApproximation
        e M tau (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ≤ u} ≤
      (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5 := by
  let T := target.sourceInitialAmplitudeOffTargetOutputDirectTaylorHighApproximation e M tau
  let _ : MeasurableSpace T.range := borel T.range
  let _ : BorelSpace T.range := ⟨rfl⟩
  simpa using measure_exists_norm_le_of_finite_hilbertGaussian_fifthMargin
    (ι := Fin 1)
    (Y := fun (_ : Fin 1) z =>
      target.sourceInitialAmplitudeOffTargetOutputDirectTaylorHighRangeApproximation
        e M tau (initializationStandardizedOutputAmplitudeEuclideanVector n r z))
    (H := fun _ => (Real.sqrt (1 / 3 : ℝ) •
      target.sourceInitialAmplitudeOffTargetOutputDirectTaylorHighRangeApproximation
        e M tau).toLinearMap)
    (hGaussian := fun _ =>
      hasGaussianLaw_sourceInitialAmplitudeOffTargetOutputDirectTaylorHighRangeApproximation
        target e M tau)
    (hcovariance := fun _ a b =>
      covariance_sourceInitialAmplitudeOffTargetOutputDirectTaylorHighRangeApproximation_eq_gram
        target hn e M tau a b)
    hsigma (fun _ => hsingular)

/-- The preceding range-valued estimate is exactly the small-ball estimate for
the ambient projected direct-Taylor high approximation. -/
theorem measure_sourceInitialAmplitudeOffTargetOutputDirectTaylorHighApproximation_norm_le
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0)
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (tau : ℝ)
    {sigma u : ℝ} (hsigma : 0 < sigma)
    (hsingular : sigma ≤ LinearMap.singularValues
      ((Real.sqrt (1 / 3 : ℝ) •
        target.sourceInitialAmplitudeOffTargetOutputDirectTaylorHighRangeApproximation
          e M tau).toLinearMap) 4) :
    (initializationProbabilitySpace n r)
      {z | ‖target.sourceInitialAmplitudeOffTargetOutputDirectTaylorHighApproximation e M tau
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ≤ u} ≤
      (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5 := by
  let T := target.sourceInitialAmplitudeOffTargetOutputDirectTaylorHighApproximation e M tau
  let _ : MeasurableSpace T.range := borel T.range
  let _ : BorelSpace T.range := ⟨rfl⟩
  simpa only [← target.norm_sourceInitialAmplitudeOffTargetOutputDirectTaylorHighRangeApproximation_apply]
    using target.measure_sourceInitialAmplitudeOffTargetOutputDirectTaylorHighRangeApproximation_norm_le
      hn e M tau hsigma hsingular

end RealTrigPolynomial

end

end MMNNTrain
