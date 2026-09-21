import MMNNTrain.InitializationPostKickStrictActualCovarianceTransport
import MMNNTrain.InitializationPostKickStrictReferenceGoodEvent
import MMNNTrain.MeasureRealIntersectionTailLowerBound

/-!
The shared first-kick event for the strict-reference shell and the initialized
target-Gram determinant.  Its lower probability is a direct two-event union
bound, so no independence is introduced.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- The literal common event carrying both the strict source shell and the
initialized target-Gram determinant lower bound. -/
def initializationPostKickStrictReferenceDeterminantGoodEvent
    (target : RealTrigPolynomial) (n r M : ℕ)
    (B A W H tau fullRadius complementRadius d : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  initializationPostKickStrictReferenceGoodEvent n r M B A W H tau fullRadius complementRadius ∩
    initializationOuterFeatureMatrixFiberTargetBasisTestReferenceDetLowerEvent target n r d

/-- The common strict shell and target-Gram event give a literal lower form
for the actual first-kick covariance on the target subspace. -/
theorem initializationPostKickCovariance_lower_on_target_of_referenceDetGoodEvent
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0)
    (B A W H tau expansion fullRadius complementRadius : ℝ) {d : ℝ} (hd : 0 ≤ d)
    (hW : 0 ≤ W)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostKickStrictReferenceDeterminantGoodEvent target n r M
      B A W H tau fullRadius complementRadius d)
    (hhighFull : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2‖ ≤
        fullRadius + complementRadius)
    (f : Lp ℝ 2 normalizedIntervalMeasure) (hf : f ∈ target.targetL2Subspace) :
    (d / ((1 + target.centeredTargetL2Energy) * max 1 target.centeredTargetL2Energy) -
        2 * ((r : ℝ) * W * (Real.sqrt (r : ℝ) * |expansion| *
          (2 * (fullRadius + complementRadius) *
            (B + target.coefficientSum + (fullRadius + complementRadius))))) -
        2 * ((r : ℝ) * W * (Real.sqrt (r : ℝ) * |expansion| *
          (2 * complementRadius *
            (B + target.coefficientSum + 2 * (fullRadius + complementRadius) +
              complementRadius))))) * ‖f‖ ^ 2 ≤
      inner ℝ (initializationPostFirstKickOutputFeatureCovariance target
        (etaKick n r expansion) z f) f := by
  rcases hz with ⟨hshell, hdet⟩
  rcases mem_initializationPostKickStrictReferenceGoodEvent
    B A W H tau fullRadius complementRadius hshell with ⟨hentry, hfull, hcomplement⟩
  apply target.initializationPostKickCovariance_lower_on_target_of_referenceDet_event_and_sourceL2 (M := M)
    hn tau expansion z (B + target.coefficientSum) (fullRadius + complementRadius)
    complementRadius ((r : ℝ) * W) hd hdet
  · exact target.norm_initialResidualOffsetL2_le_fullEntry B A W H z hentry
  · exact hhighFull
  · change ¬ complementRadius ≤ ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationActualStrictComplement (n := n) (r := r) M tau z)‖ at hcomplement
    exact (lt_of_not_ge hcomplement).le
  · exact mul_nonneg (Nat.cast_nonneg r) hW
  · intro k
    calc
      (∑ i, |(decodeInitialization z).1.outerWeight k i|) ≤ ∑ _i : Fin r, W := by
        apply Finset.sum_le_sum
        intro i _
        exact fullEntryEvent_decoded_outerWeight_bounds B A W H z hentry k i
      _ = (r : ℝ) * W := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · exact hf

/-- Any lower bound for the strict source shell and upper bound for the
initialized determinant failure combine into the common-event lower bound. -/
theorem measureReal_initializationPostKickStrictReferenceDeterminantGoodEvent_lower
    {n r M : ℕ} (target : RealTrigPolynomial)
    (B A W H tau fullRadius complementRadius d : ℝ)
    {shellFailure determinantFailure : ℝ}
    (hshell : 1 - shellFailure ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostKickStrictReferenceGoodEvent n r M B A W H tau
          fullRadius complementRadius))
    (hdet : (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      (initializationOuterFeatureMatrixFiberTargetBasisTestReferenceDetLowerEvent
        target n r d)ᶜ ≤ determinantFailure) :
    1 - (shellFailure + determinantFailure) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostKickStrictReferenceDeterminantGoodEvent target n r M
          B A W H tau fullRadius complementRadius d) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let shell := initializationPostKickStrictReferenceGoodEvent n r M B A W H tau
    fullRadius complementRadius
  let det := initializationOuterFeatureMatrixFiberTargetBasisTestReferenceDetLowerEvent target n r d
  have hinter : (1 - shellFailure) - determinantFailure ≤ μ.real (shell ∩ det) := by
    simpa only [compl_compl] using
      (measureReal_inter_compl_lower_of_measure_le μ shell detᶜ
        (by simpa only [μ, shell] using hshell) (by simpa only [μ, det] using hdet))
  calc
    1 - (shellFailure + determinantFailure) = (1 - shellFailure) - determinantFailure := by
      ring
    _ ≤ μ.real (shell ∩ det) := hinter
    _ = (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostKickStrictReferenceDeterminantGoodEvent target n r M
          B A W H tau fullRadius complementRadius d) := by
      rfl

end RealTrigPolynomial

end

end MMNNTrain
