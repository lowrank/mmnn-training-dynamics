import MMNNTrain.InitializationPostKickStrictReferenceCandidateTargetGram
import MMNNTrain.InitializationActualStrictReferenceConditional
import MMNNTrain.InitializationFrozenHighScalarContinuity

/-!
Measurability of the literal frozen-high target determinant.

The target-margin certificate is a finite `2 x 2` Gram.  The candidate map
has already been lifted continuously into normalized `L²` for every fixed
source vector.  In finite Euclidean source dimension this is enough to make
its adjoint target coordinates, the Gram, and its determinant continuous in
the exposed environment/high pair.  No determinant lower-tail estimate is
asserted here.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

private theorem continuous_initializationPostFirstKickStrictReferenceCandidate_adjoint_coordinate
    (target : RealTrigPolynomial) {n r : ℕ} (eta : ℝ)
    (f : Lp ℝ 2 normalizedIntervalMeasure) (k : Fin n) :
    Continuous (fun eh : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      ContinuousLinearMap.adjoint
        (initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta eh.1 eh.2)
        f k) := by
  have hcoordinate :
      (fun eh : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
        ContinuousLinearMap.adjoint
          (initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta eh.1 eh.2)
          f k) =
        fun eh ↦ inner ℝ
          (initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta eh.1 eh.2
            (EuclideanSpace.basisFun (Fin n) ℝ k)) f := by
    funext eh
    calc
      ContinuousLinearMap.adjoint
          (initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta eh.1 eh.2)
          f k =
          inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ k)
            (ContinuousLinearMap.adjoint
              (initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta eh.1 eh.2)
              f) := by
            rw [EuclideanSpace.basisFun_inner]
      _ = inner ℝ
          (initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta eh.1 eh.2
            (EuclideanSpace.basisFun (Fin n) ℝ k)) f := by
            rw [ContinuousLinearMap.adjoint_inner_right]
  rw [hcoordinate]
  exact
    (continuous_initializationPostFirstKickStrictReferenceCandidateFeatureMap_apply target eta
      (EuclideanSpace.basisFun (Fin n) ℝ k)).inner continuous_const

/-- The complete two-by-two frozen-high candidate target Gram is continuous
in the full exposed environment/high pair. -/
theorem continuous_initializationPostFirstKickStrictReferenceCandidateTargetGram
    (target : RealTrigPolynomial) {n r : ℕ} (eta : ℝ) :
    Continuous (fun eh : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      target.initializationPostFirstKickStrictReferenceCandidateTargetGram eta eh.1 eh.2) := by
  apply continuous_matrix
  intro i j
  change Continuous (fun eh : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
    inner ℝ
      (ContinuousLinearMap.adjoint
        (initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta eh.1 eh.2)
        (target.centeredTargetL2Basis i))
      (ContinuousLinearMap.adjoint
        (initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta eh.1 eh.2)
        (target.centeredTargetL2Basis j)))
  simp only [PiLp.inner_apply, Real.inner_apply]
  exact continuous_finsetSum Finset.univ fun k _ ↦
    (continuous_initializationPostFirstKickStrictReferenceCandidate_adjoint_coordinate
      target eta (target.centeredTargetL2Basis i) k).mul
      (continuous_initializationPostFirstKickStrictReferenceCandidate_adjoint_coordinate
        target eta (target.centeredTargetL2Basis j) k)

/-- The frozen-high candidate target determinant is continuous, hence Borel,
in the exposed environment/high pair. -/
theorem continuous_initializationPostFirstKickStrictReferenceCandidateTargetGram_det
    (target : RealTrigPolynomial) {n r : ℕ} (eta : ℝ) :
    Continuous (fun eh : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      (target.initializationPostFirstKickStrictReferenceCandidateTargetGram eta eh.1 eh.2).det) :=
  (target.continuous_initializationPostFirstKickStrictReferenceCandidateTargetGram eta).matrix_det

/-- Exposed environment/high pairs whose literal frozen-high target Gram has
determinant at least `d`. -/
def candidateTargetGramDetLowerEvent
    (target : RealTrigPolynomial) {n r : ℕ} (eta d : ℝ) :
    Set (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) :=
  {eh | d ≤
    (target.initializationPostFirstKickStrictReferenceCandidateTargetGram eta eh.1 eh.2).det}

/-- The finite frozen-high target determinant lower event is measurable. -/
theorem measurableSet_candidateTargetGramDetLowerEvent
    (target : RealTrigPolynomial) {n r : ℕ} (eta d : ℝ) :
    MeasurableSet
      (target.candidateTargetGramDetLowerEvent (n := n) (r := r) eta d) := by
  change MeasurableSet ((fun eh : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
    (target.initializationPostFirstKickStrictReferenceCandidateTargetGram eta eh.1 eh.2).det) ⁻¹'
      Ici d)
  exact measurableSet_Ici.preimage
    (target.continuous_initializationPostFirstKickStrictReferenceCandidateTargetGram_det eta).measurable

/-- The initialized lift of the frozen-high target determinant lower event. -/
def candidateTargetGramDetLowerInitializationEvent
    (target : RealTrigPolynomial) {n r : ℕ} (M : ℕ) (tau eta d : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau) ⁻¹'
    target.candidateTargetGramDetLowerEvent (n := n) (r := r) eta d

/-- The literal initialized frozen-high target determinant event is Borel. -/
theorem measurableSet_candidateTargetGramDetLowerInitializationEvent
    (target : RealTrigPolynomial) {n r : ℕ} (M : ℕ) (tau eta d : ℝ) :
    MeasurableSet
      (target.candidateTargetGramDetLowerInitializationEvent (n := n) (r := r) M tau eta d) := by
  unfold candidateTargetGramDetLowerInitializationEvent
  apply MeasurableSet.preimage
  · exact
      target.measurableSet_candidateTargetGramDetLowerEvent eta d
  · exact measurable_initializationActualStrictEnvironmentHigh n r M tau

end RealTrigPolynomial

end

end MMNNTrain
