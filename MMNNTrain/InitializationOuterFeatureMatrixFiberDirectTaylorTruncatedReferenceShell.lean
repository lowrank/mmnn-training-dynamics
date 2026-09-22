import MMNNTrain.InitializationOuterFeatureMatrixFiberDirectTaylorDeterministicReferenceTail
import MMNNTrain.InitializationDirectTaylorRawJointProbability

/-!
The deterministic-reference direct-Taylor determinant tail plugged into the
projected-high residual shell ledger.  The shell parameters are kept separate
from the compactified chord parameters, and the Taylor degree is fixed to the
same explicit degree used by the shell event.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- The determinant threshold obtained after inserting the explicit
truncated-mean radius into the four-entry stability bound. -/
def directTaylorTruncatedReferenceDeterminantThreshold
    (target : RealTrigPolynomial) (n r M N : ℕ) (d profileEpsilon deviation referenceTau W H epsilon : ℝ) : ℝ :=
  let reference := initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r
  let eta := initializationDirectTaylorTruncatedMeanReferenceRadius
    (n := n) (r := r) (N := N) target M W H deviation referenceTau
  d - (|reference 0 0| * (epsilon + eta) + |reference 1 1| * (epsilon + eta) +
    (epsilon + eta) * (epsilon + eta) + |reference 0 1| * (epsilon + eta) +
    |reference 1 0| * (epsilon + eta) + (epsilon + eta) * (epsilon + eta))

/-- A deterministic truncated-mean reference tail gives the raw determinant
event jointly with any lower bound for the projected-high residual shell. -/
theorem fullEntryDirectTaylorHighShell_inter_rawTargetGramDet_measure_lower_of_truncatedReferenceTail
    {n r N : ℕ} (target : RealTrigPolynomial) (k : Fin n)
    (hn : n ≠ 0) (hr : 0 < r) (hN : 0 < N)
    (profileEpsilon deviation referenceTau W H epsilon : ℝ)
    (hprofileEpsilon : 0 ≤ profileEpsilon) (hdeviation : 0 ≤ deviation)
    (hreferenceTau : 0 ≤ referenceTau) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hepsilon : 0 ≤ epsilon)
    (hdeviation_lt_reference : ∀ x ∈ compactifiedChordSourceGrid N,
      ∀ y ∈ compactifiedChordSourceGrid N,
        deviation < initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y)
    {d shellLower : ℝ}
    (hdet : d ≤
      (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r).det)
    (B A shellDelta sourceTau highRadius amplitudeRadius residualFloor : ℝ)
    (hshell : shellLower ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (fullEntryDirectTaylorHighResidualShellEvent target B A W H shellDelta sourceTau
          highRadius amplitudeRadius residualFloor)) :
    shellLower - target.directTaylorTruncatedReferenceDeterminantFailure n r
        (fullEntryDirectTaylorExplicitTailLogDegree n r W H shellDelta) N
        profileEpsilon deviation referenceTau W H epsilon ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (fullEntryDirectTaylorHighResidualShellEvent target B A W H shellDelta sourceTau
          highRadius amplitudeRadius residualFloor ∩
          target.initializationDirectTaylorCompressionTargetGramDetLowerEvent
            (fullEntryDirectTaylorExplicitTailLogDegree n r W H shellDelta)
            (directTaylorTruncatedReferenceDeterminantThreshold target n r
              (fullEntryDirectTaylorExplicitTailLogDegree n r W H shellDelta) N d
              profileEpsilon deviation referenceTau W H epsilon)) := by
  let M : ℕ := fullEntryDirectTaylorExplicitTailLogDegree n r W H shellDelta
  have hdetTail :
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r)).real
        (target.directTaylorCompressionTargetGramDetLowerEvent M
          (directTaylorTruncatedReferenceDeterminantThreshold target n r M N d
            profileEpsilon deviation referenceTau W H epsilon))ᶜ ≤
        target.directTaylorTruncatedReferenceDeterminantFailure n r M N
          profileEpsilon deviation referenceTau W H epsilon := by
    simpa [M, directTaylorTruncatedReferenceDeterminantThreshold] using
      target.measureReal_map_directTaylorCompressionTargetGramDetLowerEvent_compl_le_truncatedReferenceRadius
        (n := n) (r := r) (M := M) (N := N) k hn hr hN
        profileEpsilon deviation referenceTau W H epsilon hprofileEpsilon hdeviation
        hreferenceTau hW hH hepsilon hdeviation_lt_reference hdet
  have hbase := target.fullEntryDirectTaylorHighShell_inter_rawTargetGramDet_measure_lower
    B A W H shellDelta sourceTau highRadius amplitudeRadius residualFloor
    (directTaylorTruncatedReferenceDeterminantThreshold target n r M N d
      profileEpsilon deviation referenceTau W H epsilon)
    (target.directTaylorTruncatedReferenceDeterminantFailure n r M N
      profileEpsilon deviation referenceTau W H epsilon) hshell hdetTail
  simpa [M] using hbase

end RealTrigPolynomial

end

end MMNNTrain
