import MMNNTrain.InitializationFirstKickOuterFeatureMovement
import MMNNTrain.InitializationFirstKickScoreComplementDifference
import MMNNTrain.InitializationPostKickStrictReferenceCandidateZeroStep
import MMNNTrain.OuterCovariancePerturbation

/-!
Transport of the strict frozen-high target margin through the first kick.

The zero-step candidate Gram is the ordinary initialized target Gram.  This
file gives the economical deterministic continuation: a source-field bound for
the exposed high amplitude controls the frozen-high hidden displacement, hence
the candidate covariance perturbation.  A lower determinant bound for the
zero-step initialized Gram therefore gives a lower covariance form after the
nonzero first kick.  No new determinant tail conditioned on the high field is
introduced.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- The exact point-score vanishes at zero physical amplitude. -/
theorem initialHiddenKickPointScore_zero
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (fixed : FixedParameters n r) (x : ℝ) (i : Fin r) (htarget : Continuous target) :
    initialHiddenKickPointScore e target (0 : Fin n → ℝ) fixed x i = 0 := by
  rw [initialHiddenKickPointScore_eq_amplitude_linear_add_quadratic_of_continuous
    e target 0 fixed x i htarget]
  simp

/-- A source `L²` radius of the exposed strict-high amplitude controls the
literal frozen-high hidden-coordinate movement at the manuscript first-kick
rate.  This is the zero-complement specialization of the existing exact
four-term score difference, so it needs no coordinatewise amplitude cap. -/
theorem abs_hiddenCoordinate_etaKick_postFirstKickStrictFrozenHigh_sub_initial_le_of_sourceL2
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0)
    (e : NonAmplitudeEnvironment n r) (high : InitialAmplitudeEuclideanSpace n)
    (expansion x : ℝ) (i : Fin r) (D H : ℝ)
    (hD : ‖initialResidualOffsetL2 e target.eval target.continuous_eval‖ ≤ D)
    (hH : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e high‖ ≤ H) :
    |hiddenCoordinate
        (decodeInitialization (initializationPostFirstKickStrictFrozenHighSample e high)).1
        (initializationPostFirstKickStrictFrozenHighParameters target (etaKick n r expansion)
          e high) i x -
      hiddenCoordinate
        (decodeInitialization (initializationPostFirstKickStrictFrozenHighSample e high)).1
        (decodeInitialization (initializationPostFirstKickStrictFrozenHighSample e high)).2 i x| ≤
      Real.sqrt (r : ℝ) * |expansion| * (2 * H * (D + H)) := by
  let frozen := initializationPostFirstKickStrictFrozenHighSample e high
  have henv : nonAmplitudeEnvironmentTuple n r frozen = e := by
    dsimp only [frozen]
    exact nonAmplitudeEnvironmentTuple_postFirstKickStrictFrozenHighSample e high
  have hsource :
      ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
          ((EuclideanSpace.equiv (Fin n) ℝ).symm
            (Real.sqrt (n : ℝ) • initializationOutputAmplitudeVector n r frozen))‖ ≤ H := by
    change ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
        (initializationStandardizedOutputAmplitudeEuclideanVector n r frozen)‖ ≤ H
    rw [initializationStandardizedOutputAmplitudeEuclideanVector_postFirstKickStrictFrozenHighSample
      hn e high]
    exact hH
  have hzeroSource :
      ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
          ((EuclideanSpace.equiv (Fin n) ℝ).symm
            (Real.sqrt (n : ℝ) • (0 : Fin n → ℝ)))‖ ≤ 0 := by
    simp
  have hscoreDifference := abs_initialHiddenKickPointScore_add_sub_le_of_sourceL2_bounds
    hn e target.eval (decodeInitialization frozen).1 x i
    (0 : Fin n → ℝ) (initializationOutputAmplitudeVector n r frozen) D 0 H
    target.continuous_eval hD hzeroSource hsource
  have hscoreZero := initialHiddenKickPointScore_zero e target.eval
    (decodeInitialization frozen).1 x i target.continuous_eval
  have hscore :
      |initialHiddenKickPointScore e target.eval
          (initializationOutputAmplitudeVector n r frozen) (decodeInitialization frozen).1 x i| ≤
        2 * H * (D + H) := by
    simpa only [zero_add, hscoreZero, sub_zero, mul_zero, add_zero] using hscoreDifference
  have hinitial : initialHiddenCoordinateFromEnvironment e i x =
      hiddenCoordinate (decodeInitialization frozen).1 (decodeInitialization frozen).2 i x := by
    rw [← henv]
    exact initialHiddenCoordinateFromEnvironment_nonAmplitudeEnvironmentTuple frozen i x
  have hstep := initialHiddenCoordinate_populationGradientStep_etaKick_sub_eq_score
    frozen target.continuous_eval hn expansion x i
  rw [henv] at hstep
  change |hiddenCoordinate (decodeInitialization frozen).1
      (simultaneousStep (decodeInitialization frozen).2
        (populationGradient (decodeInitialization frozen).1 (decodeInitialization frozen).2
          target.eval) (etaKick n r expansion)) i x -
    hiddenCoordinate (decodeInitialization frozen).1 (decodeInitialization frozen).2 i x| ≤ _
  rw [← hinitial, hstep, abs_mul, abs_mul, abs_neg,
    abs_of_nonneg (Real.sqrt_nonneg (r : ℝ))]
  exact mul_le_mul_of_nonneg_left hscore
    (mul_nonneg (Real.sqrt_nonneg (r : ℝ)) (abs_nonneg expansion))

/-- A zero-step initialized target-Gram determinant bound transports to the
frozen-high candidate covariance after any first-kick parameter movement with
a uniform hidden-coordinate radius.  This avoids proving a new determinant
bound for the perturbed candidate matrix itself. -/
theorem initializationPostFirstKickStrictFrozenHighCovariance_lower_on_target_of_zeroStep_det
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0) (eta : ℝ)
    (e : NonAmplitudeEnvironment n r) (high : InitialAmplitudeEuclideanSpace n)
    {d E L : ℝ} (hd : 0 ≤ d)
    (hdet : d ≤
      (target.initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix n r
        (nonAmplitudeEnvironmentLift n r e)).det)
    (hE : 0 ≤ E)
    (hL : 0 ≤ L)
    (hrow : ∀ k : Fin n, ∑ i, |(decodeInitialization
      (initializationPostFirstKickStrictFrozenHighSample e high)).1.outerWeight k i| ≤ L)
    (hmovement : ∀ i x,
      |hiddenCoordinate
          (decodeInitialization (initializationPostFirstKickStrictFrozenHighSample e high)).1
          (initializationPostFirstKickStrictFrozenHighParameters target eta e high) i x -
        hiddenCoordinate
          (decodeInitialization (initializationPostFirstKickStrictFrozenHighSample e high)).1
          (decodeInitialization
            (initializationPostFirstKickStrictFrozenHighSample e high)).2 i x| ≤ E)
    (f : Lp ℝ 2 normalizedIntervalMeasure) (hf : f ∈ target.targetL2Subspace) :
    (d / ((1 + target.centeredTargetL2Energy) * max 1 target.centeredTargetL2Energy) - 2 * (L * E)) *
        ‖f‖ ^ 2 ≤
      inner ℝ
        (initializationPostFirstKickStrictFrozenHighOutputFeatureCovariance target eta e high f)
        f := by
  let frozen := initializationPostFirstKickStrictFrozenHighSample e high
  have hdetZero : d ≤
      (target.initializationPostFirstKickStrictReferenceCandidateTargetGram 0 e high).det := by
    rw [target.initializationPostFirstKickStrictReferenceCandidateTargetGram_zero_eq_actualGram
      hn e high]
    exact hdet
  have hzeroLower :=
    target.initializationPostFirstKickStrictFrozenHighCovariance_lower_on_target_of_candidate_det
      hn 0 e high hd hdetZero f hf
  have hfeature (k : Fin n) :
      ‖outerFeatureL2 (decodeInitialization frozen).1 (decodeInitialization frozen).2 k -
        outerFeatureL2 (decodeInitialization frozen).1
          (initializationPostFirstKickStrictFrozenHighParameters target eta e high) k‖ ≤ L * E := by
    rw [norm_sub_rev]
    exact (norm_sub_outerFeatureL2_le_of_uniform_hiddenCoordinate_parameter_difference
      (decodeInitialization frozen).1 (decodeInitialization frozen).2
      (initializationPostFirstKickStrictFrozenHighParameters target eta e high) k E hE
      (by simpa only [frozen] using hmovement)).trans
      (mul_le_mul_of_nonneg_right (hrow k) hE)
  have hperturb :
      ‖initializationPostFirstKickStrictFrozenHighOutputFeatureCovariance target 0 e high -
          initializationPostFirstKickStrictFrozenHighOutputFeatureCovariance target eta e high‖ ≤
        2 * (L * E) := by
    have hnonamplitude : nonAmplitudeEnvironmentTuple n r frozen = e := by
      dsimp only [frozen]
      exact nonAmplitudeEnvironmentTuple_postFirstKickStrictFrozenHighSample e high
    rw [initializationPostFirstKickStrictFrozenHighOutputFeatureCovariance_zero_eq_source
      target hn e high, ← hnonamplitude]
    rw [sourceInitialAmplitudeOutputL2HilbertEuclideanCovariance_eq_normalizedOutputFeatureCovariance_of_initialization
      hn frozen]
    apply opNorm_normalizedOutputFeatureCovariance_sub_le hn
      (decodeInitialization frozen).1 (decodeInitialization frozen).2
      (initializationPostFirstKickStrictFrozenHighParameters target eta e high) (L * E)
      (mul_nonneg hL hE)
    exact hfeature
  exact quadratic_lower_at_vector_sub_opNorm
    (initializationPostFirstKickStrictFrozenHighOutputFeatureCovariance target 0 e high)
    (initializationPostFirstKickStrictFrozenHighOutputFeatureCovariance target eta e high)
    (d / ((1 + target.centeredTargetL2Energy) * max 1 target.centeredTargetL2Energy))
    (2 * (L * E)) f hzeroLower hperturb

/-- The source-radius version of the zero-step-to-first-kick target-margin
transport.  Its only probabilistic input is a tail for the displayed high
source norm, which is already part of the strict high/complement ledger. -/
theorem initializationPostFirstKickStrictFrozenHighCovariance_lower_on_target_of_zeroStep_det_and_sourceL2
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0)
    (e : NonAmplitudeEnvironment n r) (high : InitialAmplitudeEuclideanSpace n)
    (expansion D H L : ℝ) {d : ℝ} (hd : 0 ≤ d)
    (hdet : d ≤
      (target.initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix n r
        (nonAmplitudeEnvironmentLift n r e)).det)
    (hD : ‖initialResidualOffsetL2 e target.eval target.continuous_eval‖ ≤ D)
    (hH : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e high‖ ≤ H)
    (hL : 0 ≤ L)
    (hrow : ∀ k : Fin n, ∑ i, |(decodeInitialization
      (initializationPostFirstKickStrictFrozenHighSample e high)).1.outerWeight k i| ≤ L)
    (f : Lp ℝ 2 normalizedIntervalMeasure) (hf : f ∈ target.targetL2Subspace) :
    (d / ((1 + target.centeredTargetL2Energy) * max 1 target.centeredTargetL2Energy) -
        2 * (L * (Real.sqrt (r : ℝ) * |expansion| * (2 * H * (D + H))))) * ‖f‖ ^ 2 ≤
      inner ℝ
        (initializationPostFirstKickStrictFrozenHighOutputFeatureCovariance target
          (etaKick n r expansion) e high f) f := by
  apply target.initializationPostFirstKickStrictFrozenHighCovariance_lower_on_target_of_zeroStep_det
    hn (etaKick n r expansion) e high hd hdet
  · have hDnonneg : 0 ≤ D := (norm_nonneg _).trans hD
    have hHnonneg : 0 ≤ H := (norm_nonneg _).trans hH
    exact mul_nonneg
      (mul_nonneg (Real.sqrt_nonneg (r : ℝ)) (abs_nonneg expansion))
      (mul_nonneg (mul_nonneg (by norm_num) hHnonneg)
        (add_nonneg hDnonneg hHnonneg))
  · exact hL
  · exact hrow
  · intro i x
    exact abs_hiddenCoordinate_etaKick_postFirstKickStrictFrozenHigh_sub_initial_le_of_sourceL2
      target hn e high expansion x i D H hD hH
  · exact hf

end RealTrigPolynomial

end

end MMNNTrain
