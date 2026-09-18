import MMNNTrain.InitializationDirectTaylorH10ActualCovarianceTransport
import MMNNTrain.InitializationDirectTaylorH10StrictHighSourceTail
import MMNNTrain.MeasureRealIntersectionTailLowerBound

/-!
The common direct-Taylor event that carries every deterministic input for the
actual first-kick target-covariance margin.  Its probability ledger is a plain
finite union bound and does not use independence.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- Full entry, direct-Taylor source radii, and the initialized target-Gram
determinant lower bound in one literal first-kick event. -/
def initializationDirectTaylorH10ActualCovarianceGoodEvent
    (target : RealTrigPolynomial) (n r M : ℕ)
    (B A W H tau highRadius complementRadius d : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  ((fullEntryEvent n r B A W H ∩
      (initializationDirectTaylorH10StrictHighSourceTailEvent n r M tau highRadius)ᶜ) ∩
    (initializationDirectTaylorH10StrictComplementSourceTailEvent n r M tau complementRadius)ᶜ) ∩
      initializationOuterFeatureMatrixFiberTargetBasisTestReferenceDetLowerEvent target n r d

/-- Membership exposes exactly the four deterministic first-kick premises. -/
theorem mem_initializationDirectTaylorH10ActualCovarianceGoodEvent
    {n r M : ℕ} (target : RealTrigPolynomial) (B A W H tau highRadius complementRadius d : ℝ)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationDirectTaylorH10ActualCovarianceGoodEvent target n r M
      B A W H tau highRadius complementRadius d) :
    z ∈ fullEntryEvent n r B A W H ∧
      z ∉ initializationDirectTaylorH10StrictHighSourceTailEvent n r M tau highRadius ∧
        z ∉ initializationDirectTaylorH10StrictComplementSourceTailEvent
          n r M tau complementRadius ∧
          z ∈ initializationOuterFeatureMatrixFiberTargetBasisTestReferenceDetLowerEvent
            target n r d :=
  ⟨hz.1.1.1, hz.1.1.2, hz.1.2, hz.2⟩

/-- The direct-Taylor common event gives the literal target-subspace lower
form for the actual first-kick covariance. -/
theorem initializationPostKickCovariance_lower_on_target_of_directTaylorH10GoodEvent
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0)
    (B A W H tau expansion highRadius complementRadius : ℝ) {d : ℝ} (hd : 0 ≤ d)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationDirectTaylorH10ActualCovarianceGoodEvent target n r M
      B A W H tau highRadius complementRadius d)
    (f : Lp ℝ 2 normalizedIntervalMeasure) (hf : f ∈ target.targetL2Subspace) :
    (d / ((1 + target.centeredTargetL2Energy) * max 1 target.centeredTargetL2Energy) -
        2 * (Real.sqrt (r : ℝ) * |expansion| *
          (2 * highRadius * (B + target.coefficientSum + highRadius))) -
        2 * ((r : ℝ) * W * (Real.sqrt (r : ℝ) * |expansion| *
          (2 * complementRadius *
            (B + target.coefficientSum + 2 * highRadius + complementRadius)))) * ‖f‖ ^ 2 ≤
      inner ℝ (initializationPostFirstKickOutputFeatureCovariance target
        (etaKick n r expansion) z f) f := by
  rcases mem_initializationDirectTaylorH10ActualCovarianceGoodEvent
    target B A W H tau highRadius complementRadius d hz with
    ⟨hentry, hhigh, hcomplement, hdet⟩
  apply initializationPostKickCovariance_lower_on_target_of_referenceDet_event_and_directTaylorH10
    target hn tau expansion z (B + target.coefficientSum) highRadius complementRadius ((r : ℝ) * W)
      hd hdet
  · exact target.norm_initialResidualOffsetL2_le_fullEntry B A W H z hentry
  · change ¬ highRadius ≤ ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationDirectTaylorH10StrictEnvironmentHigh n r M tau z).2‖ at hhigh
    exact (lt_of_not_ge hhigh).le
  · change ¬ complementRadius ≤ ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationDirectTaylorH10StrictComplement n r M tau z)‖ at hcomplement
    exact (lt_of_not_ge hcomplement).le
  · exact mul_nonneg (Nat.cast_nonneg r) (by positivity)
  · intro k
    calc
      (∑ i, |(decodeInitialization z).1.outerWeight k i|) ≤ ∑ _i : Fin r, W := by
        apply Finset.sum_le_sum
        intro i _
        exact fullEntryEvent_decoded_outerWeight_bounds B A W H z hentry k i
      _ = (r : ℝ) * W := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · exact hf

/-- Four failure charges give the lower probability of the direct-Taylor
common event; the proof is only repeated intersection-with-a-complement. -/
theorem measureReal_initializationDirectTaylorH10ActualCovarianceGoodEvent_lower
    {n r M : ℕ} (target : RealTrigPolynomial)
    (B A W H tau highRadius complementRadius d : ℝ)
    {entryFailure highFailure complementFailure determinantFailure : ℝ}
    (hentry : 1 - entryFailure ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (fullEntryEvent n r B A W H))
    (hhigh : (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      (initializationDirectTaylorH10StrictHighSourceTailEvent n r M tau highRadius) ≤ highFailure)
    (hcomplement :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationDirectTaylorH10StrictComplementSourceTailEvent n r M tau complementRadius) ≤
          complementFailure)
    (hdet : (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      (initializationOuterFeatureMatrixFiberTargetBasisTestReferenceDetLowerEvent
        target n r d)ᶜ ≤ determinantFailure) :
    1 - (entryFailure + highFailure + complementFailure + determinantFailure) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationDirectTaylorH10ActualCovarianceGoodEvent target n r M
          B A W H tau highRadius complementRadius d) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let entry := fullEntryEvent n r B A W H
  let high := initializationDirectTaylorH10StrictHighSourceTailEvent n r M tau highRadius
  let complement :=
    initializationDirectTaylorH10StrictComplementSourceTailEvent n r M tau complementRadius
  let det := initializationOuterFeatureMatrixFiberTargetBasisTestReferenceDetLowerEvent target n r d
  have hfirst : 1 - (entryFailure + highFailure) ≤ μ.real (entry ∩ highᶜ) := by
    exact measureReal_inter_compl_lower_of_measure_le μ entry high
      (by simpa only [μ, entry] using hentry) (by simpa only [μ, high] using hhigh)
  have hsecond : 1 - (entryFailure + highFailure + complementFailure) ≤
      μ.real ((entry ∩ highᶜ) ∩ complementᶜ) := by
    have h := measureReal_inter_compl_lower_of_measure_le μ (entry ∩ highᶜ) complement
      hfirst (by simpa only [μ, complement] using hcomplement)
    calc
      1 - (entryFailure + highFailure + complementFailure) =
          (1 - (entryFailure + highFailure)) - complementFailure := by ring
      _ ≤ μ.real ((entry ∩ highᶜ) ∩ complementᶜ) := h
  have hthird :
      (1 - (entryFailure + highFailure + complementFailure)) - determinantFailure ≤
        μ.real (((entry ∩ highᶜ) ∩ complementᶜ) ∩ det) := by
    simpa only [compl_compl] using
      (measureReal_inter_compl_lower_of_measure_le μ ((entry ∩ highᶜ) ∩ complementᶜ) detᶜ
        hsecond (by simpa only [μ, det] using hdet))
  calc
    1 - (entryFailure + highFailure + complementFailure + determinantFailure) =
        (1 - (entryFailure + highFailure + complementFailure)) - determinantFailure := by ring
    _ ≤ μ.real (((entry ∩ highᶜ) ∩ complementᶜ) ∩ det) := hthird
    _ = (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationDirectTaylorH10ActualCovarianceGoodEvent target n r M
          B A W H tau highRadius complementRadius d) := by rfl

end RealTrigPolynomial

end

end MMNNTrain
