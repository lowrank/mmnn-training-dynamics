import MMNNTrain.InitializationGeneralDeltaStrictComplementGlobalTail
import MMNNTrain.InitializationComplexDiskLatticeFullHiddenOuterFeaturePolynomialWidthFailureBudgetLogDegree

/-!
Polynomial-width specialization of the global strict-complement source tail.

The existing inverse-polynomial mesh failure budget can now be attached to the
actual global source-tail transport.  No claim is made that its remaining
Hilbert--Schmidt scale is polylogarithmic.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- At every nonzero width, the existing inverse-polynomial calibrated mesh
event gives the literal global strict-complement source tail with failure
charge `2 n⁻q` and the unchanged Markov term. -/
theorem polynomialWidth_logDegree_strictComplement_globalMarkovTail
    (n r q : ℕ) (hn : n ≠ 0) (hr : r ≠ 0) {D tolerance tau : ℝ}
    (hD : 0 < D) (htolerance : 0 < tolerance) (htau : 0 ≤ tau)
    {radius : ℝ} (hradius : 0 < radius) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationActualStrictComplementSourceTailEvent n r
        (generalDeltaStrictTailDegree n r
          (initializationComplexDiskLatticeFullHiddenOuterFeaturePolynomialWidthFailureBudget n q)
          D tolerance)
        tau radius) ≤
      ENNReal.ofReal
        (2 * initializationComplexDiskLatticeFullHiddenOuterFeaturePolynomialWidthFailureBudget
          n q) +
        ENNReal.ofReal
          ((1 / 3 : ℝ) *
            (tolerance + tau * Real.sqrt (((r + 1) *
              (generalDeltaStrictTailDegree n r
                (initializationComplexDiskLatticeFullHiddenOuterFeaturePolynomialWidthFailureBudget
                  n q)
                D tolerance + 1) : ℕ) : ℝ)) ^ 2 / radius ^ 2) := by
  exact generalDelta_logDegree_strictComplement_globalMarkovTail n r hn hr
    (initializationComplexDiskLatticeFullHiddenOuterFeaturePolynomialWidthFailureBudget_pos n q hn)
    (initializationComplexDiskLatticeFullHiddenOuterFeaturePolynomialWidthFailureBudget_le_one
      n q hn)
    hD htolerance htau hradius

end

end MMNNTrain
