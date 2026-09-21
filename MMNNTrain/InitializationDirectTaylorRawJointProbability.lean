import MMNNTrain.InitializationDirectTaylorTargetGramMeasurability
import MMNNTrain.InitializationTargetProjectionDirectTaylorHighShellProbability
import MMNNTrain.MeasureRealIntersectionTailLowerBound
import MMNNTrain.InitializationDirectTaylorCommonEntryEvent
import MMNNTrain.InitializationDirectTaylorH10ActualCovarianceGoodEvent
import MMNNTrain.InitializationOuterFeatureMatrixFiberDirectTaylorRandomMeanReferenceBridge

/-!
The projected-high residual shell and the raw direct-Taylor determinant event
share an exact finite union-bound probability ledger.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- An entry-side lower bound and one analytic bad-event bound combine through
literal containment.  The two event charges stay explicit for later
inverse-logarithmic calibration. -/
theorem measureReal_directTaylorEntry_inter_analytic_lower_of_containment
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (entry analytic target : Set Ω) {entryFailure analyticFailure : ℝ}
    (hentry : 1 - entryFailure ≤ μ.real entry)
    (hanalytic : μ.real analytic ≤ analyticFailure)
    (hcontain : entry ∩ analyticᶜ ⊆ target) :
    1 - (entryFailure + analyticFailure) ≤ μ.real target := by
  have hinter := measureReal_inter_compl_lower_of_measure_le μ entry analytic hentry hanalytic
  calc
    1 - (entryFailure + analyticFailure) = (1 - entryFailure) - analyticFailure := by ring
    _ ≤ μ.real (entry ∩ analyticᶜ) := hinter
    _ ≤ μ.real target := measureReal_mono hcontain (measure_ne_top _ _)

/-- The common direct-Taylor entry event and the complements of the source,
determinant, and truncated-reference failures lie in the corresponding
actual-covariance event together with the deterministic-reference good event.
-/
theorem initializationDirectTaylorCommonEntry_inter_covarianceReferenceGood_subset
    (target : RealTrigPolynomial) {n r M : ℕ}
    (B A W H tau highRadius complementRadius d : ℝ)
    (reference : Matrix (Fin 2) (Fin 2) ℝ) (epsilon : ℝ) :
    initializationDirectTaylorCommonEntryEvent n r B A W H ∩
        (initializationDirectTaylorH10StrictHighSourceTailEvent n r M tau highRadius ∪
          (initializationDirectTaylorH10StrictComplementSourceTailEvent n r M tau
              complementRadius ∪
            (initializationOuterFeatureMatrixFiberTargetBasisTestReferenceDetLowerEvent
                target n r d)ᶜ ∪
              initializationDirectTaylorCompressionTargetGramTruncatedMeanReferenceTailEvent
                target n r M W epsilon reference))ᶜ ⊆
      initializationDirectTaylorH10ActualCovarianceGoodEvent target n r M B A W H tau
          highRadius complementRadius d ∩
        (initializationDirectTaylorCompressionTargetGramTruncatedMeanReferenceTailEvent
          target n r M W epsilon reference)ᶜ := by
  rintro z ⟨hzentry, hzbad⟩
  change z ∈ fullEntryEvent n r B A W H ∩
      (outerFeatureMatrixEnvironmentTuple n r) ⁻¹'
        outerFeatureMatrixFiberDirectTaylorEnvironmentGoodEvent n r H at hzentry
  rcases hzentry with ⟨hfull, henv⟩
  have hhigh : z ∉ initializationDirectTaylorH10StrictHighSourceTailEvent n r M tau highRadius := by
    intro h
    exact hzbad (Or.inl h)
  have hcomplement :
      z ∉ initializationDirectTaylorH10StrictComplementSourceTailEvent n r M tau
        complementRadius := by
    intro h
    exact hzbad (Or.inr (Or.inl (Or.inl h)))
  have hdet : z ∈ initializationOuterFeatureMatrixFiberTargetBasisTestReferenceDetLowerEvent
      target n r d := by
    by_contra h
    exact hzbad (Or.inr (Or.inl (Or.inr h)))
  have hreference : z ∉
      initializationDirectTaylorCompressionTargetGramTruncatedMeanReferenceTailEvent
        target n r M W epsilon reference := by
    intro h
    exact hzbad (Or.inr (Or.inr h))
  refine ⟨?_, hreference⟩
  change z ∈ ((fullEntryEvent n r B A W H ∩
      (initializationDirectTaylorH10StrictHighSourceTailEvent n r M tau highRadius)ᶜ) ∩
    (initializationDirectTaylorH10StrictComplementSourceTailEvent n r M tau
      complementRadius)ᶜ) ∩
      initializationOuterFeatureMatrixFiberTargetBasisTestReferenceDetLowerEvent target n r d
  exact ⟨⟨⟨hfull, hhigh⟩, hcomplement⟩, hdet⟩

/-- Probability form of the preceding literal containment, leaving the single
analytic union charge available for subsequent logarithmic calibration. -/
theorem measureReal_initializationDirectTaylorCommonEntry_inter_covarianceReferenceGood_lower
    (target : RealTrigPolynomial) {n r M : ℕ}
    (B A W H tau highRadius complementRadius d : ℝ)
    (reference : Matrix (Fin 2) (Fin 2) ℝ) (epsilon entryFailure analyticFailure : ℝ)
    (hentry : 1 - entryFailure ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationDirectTaylorCommonEntryEvent n r B A W H))
    (hanalytic :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationDirectTaylorH10StrictHighSourceTailEvent n r M tau highRadius ∪
          (initializationDirectTaylorH10StrictComplementSourceTailEvent n r M tau
              complementRadius ∪
            (initializationOuterFeatureMatrixFiberTargetBasisTestReferenceDetLowerEvent
                target n r d)ᶜ ∪
              initializationDirectTaylorCompressionTargetGramTruncatedMeanReferenceTailEvent
                target n r M W epsilon reference)) ≤ analyticFailure) :
    1 - (entryFailure + analyticFailure) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationDirectTaylorH10ActualCovarianceGoodEvent target n r M B A W H tau
            highRadius complementRadius d ∩
          (initializationDirectTaylorCompressionTargetGramTruncatedMeanReferenceTailEvent
            target n r M W epsilon reference)ᶜ) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let entry := initializationDirectTaylorCommonEntryEvent n r B A W H
  let analytic :=
    initializationDirectTaylorH10StrictHighSourceTailEvent n r M tau highRadius ∪
      (initializationDirectTaylorH10StrictComplementSourceTailEvent n r M tau
          complementRadius ∪
        (initializationOuterFeatureMatrixFiberTargetBasisTestReferenceDetLowerEvent
            target n r d)ᶜ ∪
          initializationDirectTaylorCompressionTargetGramTruncatedMeanReferenceTailEvent
            target n r M W epsilon reference)
  let good := initializationDirectTaylorH10ActualCovarianceGoodEvent target n r M B A W H tau
      highRadius complementRadius d ∩
    (initializationDirectTaylorCompressionTargetGramTruncatedMeanReferenceTailEvent
      target n r M W epsilon reference)ᶜ
  apply measureReal_directTaylorEntry_inter_analytic_lower_of_containment μ entry analytic good
  · simpa only [μ, entry] using hentry
  · simpa only [μ, analytic] using hanalytic
  · simpa only [entry, analytic, good] using
      initializationDirectTaylorCommonEntry_inter_covarianceReferenceGood_subset target
        B A W H tau highRadius complementRadius d reference epsilon

/-- A projected-high shell lower bound and a raw determinant environment tail
give a lower bound for their joint good event. -/
theorem fullEntryDirectTaylorHighShell_inter_rawTargetGramDet_measure_lower
    (target : RealTrigPolynomial) {n r : ℕ}
    (B A W H delta tau highRadius amplitudeRadius residualFloor d gramTail : ℝ)
    {shellLower : ℝ}
    (hshell : shellLower ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (fullEntryDirectTaylorHighResidualShellEvent target B A W H delta tau
          highRadius amplitudeRadius residualFloor))
    (hdetTail :
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r)
        (target.directTaylorCompressionTargetGramDetLowerEvent (n := n) (r := r)
          (fullEntryDirectTaylorExplicitTailLogDegree n r W H delta) d)ᶜ).toReal ≤
        gramTail) :
    shellLower - gramTail ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (fullEntryDirectTaylorHighResidualShellEvent target B A W H delta tau
          highRadius amplitudeRadius residualFloor ∩
          target.initializationDirectTaylorCompressionTargetGramDetLowerEvent (n := n) (r := r)
            (fullEntryDirectTaylorExplicitTailLogDegree n r W H delta) d) := by
  let mu : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := nonAmplitudeEnvironmentTuple n r
  let E := target.directTaylorCompressionTargetGramDetLowerEvent (n := n) (r := r)
    (fullEntryDirectTaylorExplicitTailLogDegree n r W H delta) d
  have hX : Measurable X := by
    unfold X nonAmplitudeEnvironmentTuple
    exact measurable_pi_lambda _ fun j ↦ measurable_pi_apply (j : InitializationCoordinate n r)
  have htail : mu.real (X ⁻¹' E)ᶜ ≤ gramTail := by
    change (mu ((X ⁻¹' E)ᶜ)).toReal ≤ gramTail
    rw [← Set.preimage_compl,
      ← Measure.map_apply hX (by simpa only [E] using
        (measurableSet_directTaylorCompressionTargetGramDetLowerEvent target
          (fullEntryDirectTaylorExplicitTailLogDegree n r W H delta) d).compl)]
    simpa only [mu, X, E] using hdetTail
  have hinter := measureReal_inter_compl_lower_of_measure_le mu
    (fullEntryDirectTaylorHighResidualShellEvent target B A W H delta tau
      highRadius amplitudeRadius residualFloor)
    (X ⁻¹' E)ᶜ
    (by simpa only [mu] using hshell) htail
  simpa only [mu, X, E, initializationDirectTaylorCompressionTargetGramDetLowerEvent, compl_compl]
    using hinter

/-- The concrete trigonometric lower-residual ledger, the amplitude-energy
tail, and a raw target-Gram tail give their exact joint probability. -/
theorem fullEntryDirectTaylorHighShell_inter_rawTargetGramDet_measure_lower_of_trigonometricFive
    (target : RealTrigPolynomial) {n r : ℕ}
    (B A W H rowDetThreshold delta tau amplitudeCap residualFloor sigma d gramTail : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hn : n ≠ 0) (hdelta : 0 < delta) (htau : 0 < tau)
    (hsigma : 0 < sigma) (hsigma_lower : sigma ^ 2 ≤ rowDetThreshold / 1875)
    (hamplitudeCap : 0 ≤ amplitudeCap)
    (hdetTail :
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r)
        (target.directTaylorCompressionTargetGramDetLowerEvent (n := n) (r := r)
          (fullEntryDirectTaylorExplicitTailLogDegree n r W H delta) d)ᶜ).toReal ≤
        gramTail) :
    1 - (fullEntryGaussianFailureBudget n r B A W H +
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r)
        (sourceTrigonometricFiveOutputAnalysisRowGramDetEvent (n := n) (r := r)
          rowDetThreshold)ᶜ +
        (ENNReal.ofReal ((Real.sqrt (2 * Real.pi) * sigma)⁻¹) *
          ENNReal.ofReal (2 * residualFloor)) ^ 5).toReal +
      ∑ _k : Fin n, 2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ))) + gramTail) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (fullEntryDirectTaylorHighResidualShellEvent target B A W H delta tau
          ((1 + delta + tau) * (Real.sqrt (n : ℝ) * amplitudeCap))
          (Real.sqrt (n : ℝ) * amplitudeCap) residualFloor ∩
          target.initializationDirectTaylorCompressionTargetGramDetLowerEvent (n := n) (r := r)
            (fullEntryDirectTaylorExplicitTailLogDegree n r W H delta) d) := by
  let rowFailure : ℝ :=
    (fullEntryGaussianFailureBudget n r B A W H +
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r)
        (sourceTrigonometricFiveOutputAnalysisRowGramDetEvent (n := n) (r := r)
          rowDetThreshold)ᶜ +
        (ENNReal.ofReal ((Real.sqrt (2 * Real.pi) * sigma)⁻¹) *
          ENNReal.ofReal (2 * residualFloor)) ^ 5).toReal)
  let amplitudeTail : ℝ :=
    ∑ _k : Fin n, 2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ)))
  have hshell : 1 - (rowFailure + amplitudeTail) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (fullEntryDirectTaylorHighResidualShellEvent target B A W H delta tau
          ((1 + delta + tau) * (Real.sqrt (n : ℝ) * amplitudeCap))
          (Real.sqrt (n : ℝ) * amplitudeCap) residualFloor) := by
    simpa only [rowFailure, amplitudeTail] using
      target.fullEntryDirectTaylorHighShell_prob_lower_of_trigonometricFiveRowGram
        B A W H rowDetThreshold delta tau amplitudeCap residualFloor sigma
        hB hA hW hH hn hdelta htau hsigma hsigma_lower hamplitudeCap
  calc
    1 - (rowFailure + amplitudeTail + gramTail) =
        (1 - (rowFailure + amplitudeTail)) - gramTail := by ring
    _ ≤ (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          (fullEntryDirectTaylorHighResidualShellEvent target B A W H delta tau
            ((1 + delta + tau) * (Real.sqrt (n : ℝ) * amplitudeCap))
            (Real.sqrt (n : ℝ) * amplitudeCap) residualFloor ∩
            target.initializationDirectTaylorCompressionTargetGramDetLowerEvent (n := n) (r := r)
              (fullEntryDirectTaylorExplicitTailLogDegree n r W H delta) d) :=
      target.fullEntryDirectTaylorHighShell_inter_rawTargetGramDet_measure_lower
        B A W H delta tau
        ((1 + delta + tau) * (Real.sqrt (n : ℝ) * amplitudeCap))
        (Real.sqrt (n : ℝ) * amplitudeCap) residualFloor d gramTail hshell hdetTail
    _ = _ := by rfl

end RealTrigPolynomial

end

end MMNNTrain
