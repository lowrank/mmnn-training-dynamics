import MMNNTrain.InitializationOuterFeatureMatrixFiberDirectTaylorDeterminantReferenceBridge
import MMNNTrain.InitializationOuterFeatureMatrixFiberDirectTaylorTruncatedReferenceTail

/-!
Deterministic-reference closure for the direct-Taylor raw determinant route.

The random-center determinant bridge and the explicit truncated-mean reference
tail are already available separately.  This module composes them so callers
no longer supply the truncated-mean event as an independent probability
premise.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- The compactified Gaussian-chord charge in the direct-Taylor reference tail. -/
def directTaylorChordReferenceFailure
    (n r N : ℕ) (profileEpsilon deviation tau : ℝ) : ℝ :=
  ∑ x ∈ compactifiedChordSourceGrid N, ∑ y : compactifiedChordSourceGrid N,
    initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCharge
        n r x y profileEpsilon deviation +
      2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2))

/-- The common-environment Gaussian failure charge used twice in the splice. -/
def directTaylorEnvironmentGaussianFailure (n r : ℕ) (H : ℝ) : ℝ :=
  2 * Real.exp (-H ^ 2 / (2 * (trainableVariance n : ℝ))) +
    ((∑ _i : Fin r, 2 * Real.exp (-H ^ 2 / (2 * (trainableVariance n : ℝ)))) : ℝ) +
    ((∑ _i : Fin r, ∑ _j : Fin n,
      2 * Real.exp (-H ^ 2 / (2 * (trainableVariance n : ℝ)))) : ℝ)

/-- The explicit charge after replacing the truncated-mean reference event by
the common-environment and compactified Gaussian-chord tails. -/
def directTaylorTruncatedReferenceDeterminantFailure
    (target : RealTrigPolynomial) (n r M N : ℕ)
    (profileEpsilon deviation tau W H epsilon : ℝ) : ℝ :=
  ((directTaylorEnvironmentGaussianFailure n r H : ℝ) +
    (8 * outerFeatureMatrixFiberDirectTaylorOuterWeightEnvelopeTailCharge n r W
      (directTaylorEnvironmentSummandCap n r W H M
        target.centeredTargetL2BasisNormCap) epsilon : ℝ)) +
    ((directTaylorEnvironmentGaussianFailure n r H : ℝ) +
      (directTaylorChordReferenceFailure n r N profileEpsilon deviation tau : ℝ))

/-- The mapped raw determinant tail with the explicit truncated-mean radius;
the only charges are the common-environment, outer-weight, and chord tails. -/
theorem measureReal_map_directTaylorCompressionTargetGramDetLowerEvent_compl_le_truncatedReferenceRadius
    {n r M N : ℕ} (target : RealTrigPolynomial) (k : Fin n)
    (hn : n ≠ 0) (hr : 0 < r) (hN : 0 < N)
    (profileEpsilon deviation tau W H epsilon : ℝ)
    (hprofileEpsilon : 0 ≤ profileEpsilon) (hdeviation : 0 ≤ deviation)
    (htau : 0 ≤ tau) (hW : 0 ≤ W) (hH : 0 ≤ H) (hepsilon : 0 ≤ epsilon)
    (hdeviation_lt_reference : ∀ x ∈ compactifiedChordSourceGrid N,
      ∀ y ∈ compactifiedChordSourceGrid N,
        deviation < initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y)
    {d : ℝ}
    (hdet : d ≤
      (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r).det) :
    let reference :=
      initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r
    ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (nonAmplitudeEnvironmentTuple n r)).real
      (target.directTaylorCompressionTargetGramDetLowerEvent M
        (d - (|reference 0 0| * (epsilon +
            initializationDirectTaylorTruncatedMeanReferenceRadius
              (n := n) (r := r) (N := N) target M W H deviation tau) +
          |reference 1 1| * (epsilon +
            initializationDirectTaylorTruncatedMeanReferenceRadius
              (n := n) (r := r) (N := N) target M W H deviation tau) +
          (epsilon + initializationDirectTaylorTruncatedMeanReferenceRadius
              (n := n) (r := r) (N := N) target M W H deviation tau) *
            (epsilon + initializationDirectTaylorTruncatedMeanReferenceRadius
              (n := n) (r := r) (N := N) target M W H deviation tau) +
          |reference 0 1| * (epsilon +
            initializationDirectTaylorTruncatedMeanReferenceRadius
              (n := n) (r := r) (N := N) target M W H deviation tau) +
          |reference 1 0| * (epsilon +
            initializationDirectTaylorTruncatedMeanReferenceRadius
              (n := n) (r := r) (N := N) target M W H deviation tau) +
          (epsilon + initializationDirectTaylorTruncatedMeanReferenceRadius
              (n := n) (r := r) (N := N) target M W H deviation tau) *
            (epsilon + initializationDirectTaylorTruncatedMeanReferenceRadius
              (n := n) (r := r) (N := N) target M W H deviation tau))))ᶜ ≤
      target.directTaylorTruncatedReferenceDeterminantFailure n r M N
        profileEpsilon deviation tau W H epsilon := by
  dsimp only
  let eta : ℝ := initializationDirectTaylorTruncatedMeanReferenceRadius
    (n := n) (r := r) (N := N) target M W H deviation tau
  have hraw := target.measureReal_map_directTaylorCompressionTargetGramDetLowerEvent_compl_le_referenceTail
    (n := n) (r := r) M W H epsilon eta
      (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r)
      hW hH hepsilon hdet
  have hmean := measureReal_initializationDirectTaylorTruncatedMeanReferenceTail_le
    (M := M) target k hn hr hN profileEpsilon deviation tau W H hprofileEpsilon hdeviation htau hW hH
      hdeviation_lt_reference
  dsimp only [eta] at hraw hmean ⊢
  calc
    _ ≤
        ((directTaylorEnvironmentGaussianFailure n r H : ℝ) +
          (8 * outerFeatureMatrixFiberDirectTaylorOuterWeightEnvelopeTailCharge n r W
            (directTaylorEnvironmentSummandCap n r W H M
              target.centeredTargetL2BasisNormCap) epsilon : ℝ)) +
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real
          (initializationDirectTaylorCompressionTargetGramTruncatedMeanReferenceTailEvent
            target n r M W
              (initializationDirectTaylorTruncatedMeanReferenceRadius
                (n := n) (r := r) (N := N) target M W H deviation tau)
              (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
                target n r)) := hraw
    _ ≤
        ((directTaylorEnvironmentGaussianFailure n r H : ℝ) +
          (8 * outerFeatureMatrixFiberDirectTaylorOuterWeightEnvelopeTailCharge n r W
            (directTaylorEnvironmentSummandCap n r W H M
              target.centeredTargetL2BasisNormCap) epsilon : ℝ)) +
        ((directTaylorEnvironmentGaussianFailure n r H : ℝ) +
          (directTaylorChordReferenceFailure n r N profileEpsilon deviation tau : ℝ)) := by
      gcongr
      simpa [directTaylorEnvironmentGaussianFailure, directTaylorChordReferenceFailure] using hmean
    _ = target.directTaylorTruncatedReferenceDeterminantFailure n r M N
        profileEpsilon deviation tau W H epsilon := by
      rfl

end RealTrigPolynomial

end

end MMNNTrain
