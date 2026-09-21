import MMNNTrain.InitializationActualTargetGramCovariance
import MMNNTrain.InitializationPostKickStrictReferenceCandidateTargetGram

/-!
The zero-learning-rate anchor for the strict frozen-high candidate target Gram.

The strict-reference candidate exposes a high amplitude before taking the
first population step.  At learning rate zero that exposure cannot change the
output-feature columns: output amplitudes do not occur in those columns.  This
file identifies the candidate's finite target Gram with the existing literal
initialized target Gram.  Consequently its lower-tail analysis starts from
the already available initialized Gram concentration, rather than from a new
high-conditioned determinant problem.  A nonzero first-kick perturbation is
still needed before this anchor can be used in the strict-reference margin.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- Every entry of the candidate target Gram is the corresponding bilinear
form of its literal frozen-high covariance.  The diagonal special case was
already used for the trace bound; the off-diagonal form is what identifies the
whole Gram at the zero-step anchor. -/
theorem initializationPostFirstKickStrictReferenceCandidateTargetGram_apply_eq_covariance
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0) (eta : ℝ)
    (e : NonAmplitudeEnvironment n r) (high : InitialAmplitudeEuclideanSpace n)
    (i j : Fin 2) :
    target.initializationPostFirstKickStrictReferenceCandidateTargetGram eta e high i j =
      inner ℝ
        (initializationPostFirstKickStrictFrozenHighOutputFeatureCovariance target eta e high
          (target.centeredTargetL2Basis i))
        (target.centeredTargetL2Basis j) := by
  change inner ℝ
      (ContinuousLinearMap.adjoint
        (initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e high)
        (target.centeredTargetL2Basis i))
      (ContinuousLinearMap.adjoint
        (initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e high)
        (target.centeredTargetL2Basis j)) = _
  rw [ContinuousLinearMap.adjoint_inner_right]
  rw [← finiteSourceFeatureCovariance_postFirstKickStrictReferenceCandidate target hn]
  rfl

/-- With zero learning rate, the frozen-high covariance is exactly the
initialized output-source covariance of the exposed non-amplitude environment.
The exposed high amplitude disappears because the output-feature covariance is
amplitude-invariant before the step. -/
theorem initializationPostFirstKickStrictFrozenHighOutputFeatureCovariance_zero_eq_source
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0)
    (e : NonAmplitudeEnvironment n r) (high : InitialAmplitudeEuclideanSpace n) :
    initializationPostFirstKickStrictFrozenHighOutputFeatureCovariance target 0 e high =
      sourceInitialAmplitudeOutputL2HilbertEuclideanCovariance e := by
  let frozen := initializationPostFirstKickStrictFrozenHighSample e high
  have hstepzero (parameters gradient : TrainableParameters n r) :
      simultaneousStep parameters gradient 0 = parameters := by
    cases parameters
    simp only [simultaneousStep, zero_mul, sub_zero]
  have hzero :
      initializationPostFirstKickStrictFrozenHighOutputFeatureCovariance target 0 e high =
        normalizedOutputFeatureCovariance (decodeInitialization frozen).1
          (decodeInitialization frozen).2 := by
    change normalizedOutputFeatureCovariance (decodeInitialization frozen).1
        (simultaneousStep (decodeInitialization frozen).2
          (populationGradient (decodeInitialization frozen).1
            (decodeInitialization frozen).2 target.eval) 0) = _
    rw [hstepzero]
  have hnonamplitude : nonAmplitudeEnvironmentTuple n r frozen = e := by
    dsimp only [frozen]
    exact nonAmplitudeEnvironmentTuple_postFirstKickStrictFrozenHighSample e high
  calc
    initializationPostFirstKickStrictFrozenHighOutputFeatureCovariance target 0 e high =
        normalizedOutputFeatureCovariance (decodeInitialization frozen).1
          (decodeInitialization frozen).2 := hzero
    _ = normalizedOutputFeatureCovariance
        (decodeInitialization (nonAmplitudeEnvironmentLift n r
          (nonAmplitudeEnvironmentTuple n r frozen))).1
        (decodeInitialization (nonAmplitudeEnvironmentLift n r
          (nonAmplitudeEnvironmentTuple n r frozen))).2 :=
      (normalizedOutputFeatureCovariance_eq_nonAmplitudeEnvironmentLift frozen).symm
    _ = normalizedOutputFeatureCovariance
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 := by
      rw [hnonamplitude]
    _ = sourceInitialAmplitudeOutputL2HilbertEuclideanCovariance e :=
      (sourceInitialAmplitudeOutputL2HilbertEuclideanCovariance_eq_normalizedOutputFeatureCovariance
        hn e).symm

/-- At zero learning rate, the strict frozen-high candidate two-target Gram
is exactly the literal initialized target Gram at the canonical zero-amplitude
representative of the same environment.  In particular this matrix is wholly
independent of the exposed strict-high amplitude. -/
theorem initializationPostFirstKickStrictReferenceCandidateTargetGram_zero_eq_actualGram
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0)
    (e : NonAmplitudeEnvironment n r) (high : InitialAmplitudeEuclideanSpace n) :
    target.initializationPostFirstKickStrictReferenceCandidateTargetGram 0 e high =
      target.initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix n r
        (nonAmplitudeEnvironmentLift n r e) := by
  ext i j
  calc
    target.initializationPostFirstKickStrictReferenceCandidateTargetGram 0 e high i j =
        inner ℝ
          (initializationPostFirstKickStrictFrozenHighOutputFeatureCovariance target 0 e high
            (target.centeredTargetL2Basis i))
          (target.centeredTargetL2Basis j) :=
      target.initializationPostFirstKickStrictReferenceCandidateTargetGram_apply_eq_covariance
        hn 0 e high i j
    _ = inner ℝ
        (sourceInitialAmplitudeOutputL2HilbertEuclideanCovariance e
          (target.centeredTargetL2Basis i))
        (target.centeredTargetL2Basis j) := by
      rw [target.initializationPostFirstKickStrictFrozenHighOutputFeatureCovariance_zero_eq_source
        hn e high]
    _ = target.initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix n r
        (nonAmplitudeEnvironmentLift n r e) i j :=
      by
        have hactual := target.actualTargetGram_apply_eq_sourceOutputCovariance
          (z := nonAmplitudeEnvironmentLift n r e) i j
        simpa only [nonAmplitudeEnvironmentTuple_nonAmplitudeEnvironmentLift] using hactual.symm

end RealTrigPolynomial

end

end MMNNTrain
