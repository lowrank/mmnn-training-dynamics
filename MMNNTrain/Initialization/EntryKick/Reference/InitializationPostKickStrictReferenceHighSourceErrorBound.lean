import MMNNTrain.Initialization.EntryKick.Reference.InitializationPostKickStrictReferenceLedgerFullEntryBounds

/-!
# Strict-reference error with a rank-sized high-source radius

The finite-rank high-source tail is sharper than the full-source tail.  This
adapter uses that event directly in the actual/reference field comparison.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- On full entry and the separate strict-high and complement source events,
the actual/reference field error depends on the rank-sized high-source radius,
not the full-source radius. -/
theorem norm_initializationPostFirstKickStrictComplementFieldError_le_of_highSourceTails
    {n r M : ℕ} {target : RealTrigPolynomial} {tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)}
    {dimensionBound covarianceError : ℝ}
    (expansion : ℝ)
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target (etaKick n r expansion) M tau mu hmu shell dimensionBound covarianceError)
    (hreference : condition.referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target
        (etaKick n r expansion))
    (hn : n ≠ 0) (B A W H highRadius complementRadius : ℝ)
    (hA : 0 ≤ A) (hW : 0 ≤ W) (z : InitializationCoordinate n r → ℝ)
    (hentry : z ∈ fullEntryEvent n r B A W H)
    (hhighTail : z ∉ initializationActualStrictHighSourceTailEvent n r M tau highRadius)
    (hcomplementTail : z ∉
      initializationActualStrictComplementSourceTailEvent n r M tau complementRadius) :
    ‖initializationPostFirstKickStrictComplementFieldError condition z‖ ≤
      ((n : ℝ) * A) * ((r : ℝ) * W *
        (Real.sqrt (r : ℝ) * |expansion| *
          (2 * complementRadius *
            (B + target.coefficientSum + 2 * highRadius + complementRadius)))) := by
  have hD : ‖initialResidualOffsetL2 (nonAmplitudeEnvironmentTuple n r z)
      target.eval target.continuous_eval‖ ≤ B + target.coefficientSum :=
    target.norm_initialResidualOffsetL2_le_fullEntry B A W H z hentry
  have hH : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2‖ ≤
      highRadius := by
    have htail := hhighTail
    change ¬ highRadius ≤
      ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2‖ at htail
    exact (lt_of_not_ge htail).le
  have hE : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationActualStrictComplement (n := n) (r := r) M tau z)‖ ≤
      complementRadius := by
    have htail := hcomplementTail
    change ¬ complementRadius ≤
      ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationActualStrictComplement (n := n) (r := r) M tau z)‖ at htail
    exact (lt_of_not_ge htail).le
  have hxi : ‖initializationStandardizedOutputAmplitudeEuclideanVector n r z‖ ≤
      (n : ℝ) * A :=
    norm_initializationStandardizedOutputAmplitudeEuclideanVector_le z hA
      (fun k ↦ (fullEntryEvent_decoded_outputBlock_bounds B A W H z hentry).2 k)
  have hamplitude : ‖initializationActualStrictComplement (n := n) (r := r) M tau z‖ ≤
      (n : ℝ) * A := by
    change ‖(sourceActualCompressionStrictHighComplementMatrix (M := M)
      (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ≤
      (n : ℝ) * A
    exact (norm_sourceActualCompressionStrictHighComplement_apply_le
      (nonAmplitudeEnvironmentTuple n r z) tau
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z)).trans hxi
  have hL : 0 ≤ (r : ℝ) * W := mul_nonneg (Nat.cast_nonneg _) hW
  have hrow : ∀ k : Fin n,
      ∑ i, |(decodeInitialization z).1.outerWeight k i| ≤ (r : ℝ) * W := by
    intro k
    calc
      (∑ i, |(decodeInitialization z).1.outerWeight k i|) ≤
          ∑ _i : Fin r, W := by
        apply Finset.sum_le_sum
        intro i _
        exact fullEntryEvent_decoded_outerWeight_bounds B A W H z hentry k i
      _ = (r : ℝ) * W := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have herr := norm_initializationPostFirstKickStrictComplementFieldError_le_of_candidate
    expansion condition hreference hn z (B + target.coefficientSum)
    highRadius complementRadius ((r : ℝ) * W) hD hH hE hL hrow
  have hfactor : 0 ≤ (r : ℝ) * W *
      (Real.sqrt (r : ℝ) * |expansion| *
        (2 * complementRadius *
          (B + target.coefficientSum + 2 * highRadius + complementRadius))) := by
    have hD0 : 0 ≤ B + target.coefficientSum := (norm_nonneg _).trans hD
    have hH0 : 0 ≤ highRadius := (norm_nonneg _).trans hH
    have hE0 : 0 ≤ complementRadius := (norm_nonneg _).trans hE
    positivity
  exact herr.trans (mul_le_mul_of_nonneg_right hamplitude hfactor)

/-- The rank-sized comparison-error tail pays for full entry, the strict-high
source event, and the strict-complement source event.  In particular, it does
not pay a separate full-source Gaussian charge. -/
theorem measure_initializationPostFirstKickStrictComplementFieldError_badEvent_le_of_highSourceTails
    {n r M : ℕ} {target : RealTrigPolynomial} {tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)}
    {dimensionBound covarianceError : ℝ}
    (expansion : ℝ)
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target (etaKick n r expansion) M tau mu hmu shell dimensionBound covarianceError)
    (hreference : condition.referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target
        (etaKick n r expansion))
    (hn : n ≠ 0) (B A W H highRadius complementRadius : ℝ)
    (hA : 0 ≤ A) (hW : 0 ≤ W) :
    let errorBound := ((n : ℝ) * A) * ((r : ℝ) * W *
      (Real.sqrt (r : ℝ) * |expansion| *
        (2 * complementRadius *
          (B + target.coefficientSum + 2 * highRadius + complementRadius))))
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | errorBound <
          ‖initializationPostFirstKickStrictComplementFieldError condition z‖} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (fullEntryEvent n r B A W H)ᶜ +
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationActualStrictHighSourceTailEvent n r M tau highRadius) +
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationActualStrictComplementSourceTailEvent n r M tau complementRadius) := by
  dsimp only
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let bad : Set (InitializationCoordinate n r → ℝ) :=
    {z | ((n : ℝ) * A) * ((r : ℝ) * W *
      (Real.sqrt (r : ℝ) * |expansion| *
        (2 * complementRadius *
          (B + target.coefficientSum + 2 * highRadius + complementRadius)))) <
      ‖initializationPostFirstKickStrictComplementFieldError condition z‖}
  let entryBad := (fullEntryEvent n r B A W H)ᶜ
  let highBad := initializationActualStrictHighSourceTailEvent n r M tau highRadius
  let complementBad := initializationActualStrictComplementSourceTailEvent
    n r M tau complementRadius
  have hsubset : bad ⊆ (entryBad ∪ highBad) ∪ complementBad := by
    intro z hz
    by_contra hnot
    have hnot' : (z ∉ entryBad ∧ z ∉ highBad) ∧ z ∉ complementBad := by
      simpa only [Set.mem_union, not_or] using hnot
    have hbound :=
      norm_initializationPostFirstKickStrictComplementFieldError_le_of_highSourceTails
        expansion condition hreference hn B A W H highRadius complementRadius hA hW z
        (by simpa only [entryBad, Set.mem_compl_iff, not_not] using hnot'.1.1)
        hnot'.1.2 hnot'.2
    exact (not_lt_of_ge hbound) hz
  calc
    μ bad ≤ μ ((entryBad ∪ highBad) ∪ complementBad) := measure_mono hsubset
    _ ≤ μ (entryBad ∪ highBad) + μ complementBad := measure_union_le _ _
    _ ≤ (μ entryBad + μ highBad) + μ complementBad := by
      gcongr
      exact measure_union_le _ _

#print axioms norm_initializationPostFirstKickStrictComplementFieldError_le_of_highSourceTails
#print axioms measure_initializationPostFirstKickStrictComplementFieldError_badEvent_le_of_highSourceTails

end

end MMNNTrain
