import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickSharpEntryEnergyGoodEvent
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickFrozenHighCandidateFieldTail
import MMNNTrain.Initialization.EntryKick.Reference.InitializationPostKickStrictReferenceCandidateProjectedEnergyGlobalTail

/-!
# Conditional-Gaussian sharp entry-field tail

The initialized post-kick field is split into its exposed strict-high part,
the independent frozen-reference complement, and the actual/reference error.
The reference complement receives the trace/operator Gaussian quadratic tail;
the other two components retain their existing separately charged events.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The literal initialized post-kick field is bounded by the strict-high
field, frozen-reference complement, and actual/reference comparison error. -/
theorem norm_initializationPostFirstKickOutputInitialAmplitudeField_le_strictReference_components
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)}
    {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (z : InitializationCoordinate n r → ℝ) :
    ‖initializationPostFirstKickOutputInitialAmplitudeField target eta z‖ ≤
      ‖initializationPostFirstKickOutputStrictHighField target (M := M) eta tau z‖ +
        ‖initializationPostFirstKickStrictReferenceComplementField condition z‖ +
          ‖initializationPostFirstKickStrictComplementFieldError condition z‖ := by
  rw [initializationPostFirstKickOutputInitialAmplitudeField_eq_strictSourceSplit
    target eta tau z]
  have hactual :
      initializationPostFirstKickOutputStrictComplementField target (M := M) eta tau z =
        initializationPostFirstKickStrictReferenceComplementField condition z +
          initializationPostFirstKickStrictComplementFieldError condition z := by
    unfold initializationPostFirstKickStrictComplementFieldError
    abel
  rw [hactual]
  calc
    ‖initializationPostFirstKickOutputStrictHighField target (M := M) eta tau z +
        (initializationPostFirstKickStrictReferenceComplementField condition z +
          initializationPostFirstKickStrictComplementFieldError condition z)‖ ≤
      ‖initializationPostFirstKickOutputStrictHighField target (M := M) eta tau z‖ +
        ‖initializationPostFirstKickStrictReferenceComplementField condition z +
          initializationPostFirstKickStrictComplementFieldError condition z‖ := norm_add_le _ _
    _ ≤ ‖initializationPostFirstKickOutputStrictHighField target (M := M) eta tau z‖ +
        (‖initializationPostFirstKickStrictReferenceComplementField condition z‖ +
          ‖initializationPostFirstKickStrictComplementFieldError condition z‖) := by
      exact add_le_add
        (le_refl
          ‖initializationPostFirstKickOutputStrictHighField target (M := M) eta tau z‖)
        (norm_add_le
          (initializationPostFirstKickStrictReferenceComplementField condition z)
          (initializationPostFirstKickStrictComplementFieldError condition z))
    _ = _ := by ring

/-- When the installed reference is the literal frozen-high candidate, the
sharp initialized-field failure is contained in the union of the strict-high,
comparison-error, and independent candidate-field failures. -/
theorem initializationPostFirstKickOutputInitialAmplitudeFieldTailEvent_subset_components
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)}
    {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (hreference : condition.referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta)
    (highRadius errorRadius referenceRadius : ℝ)
    (hbudget : highRadius + referenceRadius + errorRadius ≤ 3 / 4) :
    initializationPostFirstKickOutputInitialAmplitudeFieldTailEvent
        target n r eta (3 / 4) ⊆
      {z | highRadius <
        ‖initializationPostFirstKickOutputStrictHighField target (M := M) eta tau z‖} ∪
      {z | errorRadius <
        ‖initializationPostFirstKickStrictComplementFieldError condition z‖} ∪
      initializationPostFirstKickStrictReferenceCandidateComplementNormTailEvent
        target n r M eta tau referenceRadius := by
  intro z hz
  by_contra hnot
  have hhigh :
      ‖initializationPostFirstKickOutputStrictHighField target (M := M) eta tau z‖ ≤
        highRadius := by
    by_contra h
    apply hnot
    exact Or.inl (Or.inl (lt_of_not_ge h))
  have herror :
      ‖initializationPostFirstKickStrictComplementFieldError condition z‖ ≤ errorRadius := by
    by_contra h
    apply hnot
    exact Or.inl (Or.inr (lt_of_not_ge h))
  have hcandidate :
      ‖initializationPostFirstKickStrictReferenceComplementField condition z‖ ≤
        referenceRadius := by
    have hcandidateNot : z ∉
        initializationPostFirstKickStrictReferenceCandidateComplementNormTailEvent
          target n r M eta tau referenceRadius := by
      intro hmem
      apply hnot
      exact Or.inr hmem
    have href :
        initializationPostFirstKickStrictReferenceComplementField condition z =
          initializationStrictHighReferenceComplementField
            (fun e high ↦
              initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e high)
            (nonAmplitudeEnvironmentTuple n r z) M tau
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z) := by
      unfold initializationPostFirstKickStrictReferenceComplementField
      rw [hreference]
    rw [href]
    exact le_of_not_ge hcandidateNot
  have hfield :=
    norm_initializationPostFirstKickOutputInitialAmplitudeField_le_strictReference_components
      condition z
  have hfieldLe :
      ‖initializationPostFirstKickOutputInitialAmplitudeField target eta z‖ ≤ 3 / 4 := by
    linarith
  exact (not_le_of_gt hz) hfieldLe

/-- The sharp initialized-field probability ledger with the independent
reference component charged by the covariance-localized Gaussian tail. -/
theorem measure_initializationPostFirstKickOutputInitialAmplitudeFieldTailEvent_le_components
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)}
    {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (hreference : condition.referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta)
    (hn : n ≠ 0)
    (highRadius errorRadius referenceRadius threshold c covarianceBound : ℝ)
    (hreferenceRadius : 0 ≤ referenceRadius) (hc : 0 ≤ c)
    (hcomponentBudget : highRadius + referenceRadius + errorRadius ≤ 3 / 4)
    (hcovariance : ∀ (e : NonAmplitudeEnvironment n r)
      (high : InitialAmplitudeEuclideanSpace n),
      ‖finiteSourceFeatureCovariance
        (initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e high)‖ ≤
          covarianceBound)
    (hhalf : c * (covarianceBound / mu) / 3 ≤ 1 / 2)
    (hnormBudget : (covarianceBound + mu) * threshold ≤ referenceRadius ^ 2)
    (highFailure errorFailure : ℝ≥0∞)
    (hhighTail :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | highRadius <
          ‖initializationPostFirstKickOutputStrictHighField target (M := M) eta tau z‖} ≤
        highFailure)
    (herrorTail :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | errorRadius <
          ‖initializationPostFirstKickStrictComplementFieldError condition z‖} ≤
        errorFailure) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationPostFirstKickOutputInitialAmplitudeFieldTailEvent
        target n r eta (3 / 4)) ≤
      highFailure + errorFailure +
        ENNReal.ofReal (Real.exp (-(c * threshold / 2) + c * mu⁻¹ / 3)) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let highEvent := {z : InitializationCoordinate n r → ℝ | highRadius <
    ‖initializationPostFirstKickOutputStrictHighField target (M := M) eta tau z‖}
  let errorEvent := {z : InitializationCoordinate n r → ℝ | errorRadius <
    ‖initializationPostFirstKickStrictComplementFieldError condition z‖}
  let referenceEvent :=
    initializationPostFirstKickStrictReferenceCandidateComplementNormTailEvent
      target n r M eta tau referenceRadius
  have hsubset :=
    initializationPostFirstKickOutputInitialAmplitudeFieldTailEvent_subset_components
      condition hreference highRadius errorRadius referenceRadius hcomponentBudget
  have hreferenceTail : μ referenceEvent ≤
      ENNReal.ofReal (Real.exp (-(c * threshold / 2) + c * mu⁻¹ / 3)) := by
    exact measure_initializationPostFirstKickStrictReferenceCandidateComplementNormTailEvent_le
      target hn eta tau hmu threshold referenceRadius c covarianceBound
        hreferenceRadius hc hcovariance hhalf hnormBudget
  calc
    μ (initializationPostFirstKickOutputInitialAmplitudeFieldTailEvent
        target n r eta (3 / 4)) ≤ μ (highEvent ∪ errorEvent ∪ referenceEvent) :=
      measure_mono hsubset
    _ ≤ μ highEvent + μ errorEvent + μ referenceEvent := by
      calc
        μ (highEvent ∪ errorEvent ∪ referenceEvent) ≤ μ (highEvent ∪ errorEvent) + μ referenceEvent :=
          measure_union_le _ _
        _ ≤ (μ highEvent + μ errorEvent) + μ referenceEvent := by
          gcongr
          exact measure_union_le _ _
    _ ≤ highFailure + errorFailure +
        ENNReal.ofReal (Real.exp (-(c * threshold / 2) + c * mu⁻¹ / 3)) := by
      exact add_le_add (add_le_add hhighTail herrorTail) hreferenceTail

/-- The manuscript-localized sharp field ledger.  The covariance estimate is
needed only on the exposed environment/high event `A`; correspondingly this
theorem charges the intersection of the initialized-field failure with that
event.  No probability for `Aᶜ` is silently introduced. -/
theorem
    measure_initializationPostFirstKickOutputInitialAmplitudeFieldTailEvent_inter_environmentHigh_le_components
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)}
    {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (hreference : condition.referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta)
    (hn : n ≠ 0)
    (highRadius errorRadius referenceRadius threshold c covarianceBound : ℝ)
    (hreferenceRadius : 0 ≤ referenceRadius) (hc : 0 ≤ c)
    (hcomponentBudget : highRadius + referenceRadius + errorRadius ≤ 3 / 4)
    (A : Set (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n))
    (hA : MeasurableSet A)
    (hcovariance : ∀ (e : NonAmplitudeEnvironment n r)
      (high : InitialAmplitudeEuclideanSpace n), (e, high) ∈ A →
      ‖finiteSourceFeatureCovariance
        (initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e high)‖ ≤
          covarianceBound)
    (hhalf : c * (covarianceBound / mu) / 3 ≤ 1 / 8)
    (hnormBudget : (covarianceBound + mu) * threshold ≤ referenceRadius ^ 2)
    (highFailure errorFailure : ℝ≥0∞)
    (hhighTail :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        ({z | highRadius <
          ‖initializationPostFirstKickOutputStrictHighField target (M := M) eta tau z‖} ∩
          {z | initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z ∈ A}) ≤
        highFailure)
    (herrorTail :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        ({z | errorRadius <
          ‖initializationPostFirstKickStrictComplementFieldError condition z‖} ∩
          {z | initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z ∈ A}) ≤
        errorFailure) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationPostFirstKickOutputInitialAmplitudeFieldTailEvent
          target n r eta (3 / 4) ∩
        {z | initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z ∈ A}) ≤
      highFailure + errorFailure + ENNReal.ofReal
        (Real.exp (-(c * threshold / 2) + (4 / 21 : ℝ) * c * mu⁻¹)) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let environmentEvent :=
    {z : InitializationCoordinate n r → ℝ |
      initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z ∈ A}
  let highEvent := {z : InitializationCoordinate n r → ℝ | highRadius <
    ‖initializationPostFirstKickOutputStrictHighField target (M := M) eta tau z‖}
  let errorEvent := {z : InitializationCoordinate n r → ℝ | errorRadius <
    ‖initializationPostFirstKickStrictComplementFieldError condition z‖}
  let referenceEvent :=
    initializationPostFirstKickStrictReferenceCandidateComplementNormTailEvent
      target n r M eta tau referenceRadius
  have hfieldSubset :=
    initializationPostFirstKickOutputInitialAmplitudeFieldTailEvent_subset_components
      condition hreference highRadius errorRadius referenceRadius hcomponentBudget
  have hsubset :
      initializationPostFirstKickOutputInitialAmplitudeFieldTailEvent
          target n r eta (3 / 4) ∩ environmentEvent ⊆
        (highEvent ∩ environmentEvent) ∪ (errorEvent ∩ environmentEvent) ∪
          (referenceEvent ∩ environmentEvent) := by
    intro z hz
    rcases hfieldSubset hz.1 with (hhigh | herror) | hreference
    · exact Or.inl (Or.inl ⟨hhigh, hz.2⟩)
    · exact Or.inl (Or.inr ⟨herror, hz.2⟩)
    · exact Or.inr ⟨hreference, hz.2⟩
  have hreferenceTail : μ (referenceEvent ∩ environmentEvent) ≤
      ENNReal.ofReal
        (Real.exp (-(c * threshold / 2) + (4 / 21 : ℝ) * c * mu⁻¹)) := by
    exact
      measure_initializationPostFirstKickStrictReferenceCandidateComplementNormTailEvent_inter_environmentHigh_le
        target hn eta tau hmu threshold referenceRadius c covarianceBound
          hreferenceRadius hc A hA hcovariance hhalf hnormBudget
  calc
    μ (initializationPostFirstKickOutputInitialAmplitudeFieldTailEvent
        target n r eta (3 / 4) ∩ environmentEvent) ≤
        μ ((highEvent ∩ environmentEvent) ∪ (errorEvent ∩ environmentEvent) ∪
          (referenceEvent ∩ environmentEvent)) := measure_mono hsubset
    _ ≤ μ (highEvent ∩ environmentEvent) + μ (errorEvent ∩ environmentEvent) +
        μ (referenceEvent ∩ environmentEvent) := by
      calc
        μ ((highEvent ∩ environmentEvent) ∪ (errorEvent ∩ environmentEvent) ∪
            (referenceEvent ∩ environmentEvent)) ≤
            μ ((highEvent ∩ environmentEvent) ∪ (errorEvent ∩ environmentEvent)) +
              μ (referenceEvent ∩ environmentEvent) := measure_union_le _ _
        _ ≤ (μ (highEvent ∩ environmentEvent) + μ (errorEvent ∩ environmentEvent)) +
              μ (referenceEvent ∩ environmentEvent) := by
          gcongr
          exact measure_union_le _ _
    _ ≤ highFailure + errorFailure + ENNReal.ofReal
        (Real.exp (-(c * threshold / 2) + (4 / 21 : ℝ) * c * mu⁻¹)) := by
      exact add_le_add (add_le_add hhighTail herrorTail) hreferenceTail

/-- Combine the reusable frozen-high candidate tail with the joint
strict-reference block-error charge in the sharp initialized-field ledger.
The same block-error event controls both the high-field transfer and the
complement error, so it is charged once. The covariance tail remains
localized to the exposed environment/high event. -/
theorem
    measure_postKickSharpFieldTail_on_environmentHigh_of_candidate_and_jointBlockError
    {n r M : ℕ} {target : RealTrigPolynomial} {expansion mu : ℝ}
    {hmu : 0 < mu} {shell : Set (InitializationCoordinate n r → ℝ)}
    {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition target
      (etaKick n r expansion) M (renewalScalePositiveStrictCutoff n r M)
      mu hmu shell dimensionBound covarianceError)
    (hreference : condition.referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target
        (etaKick n r expansion))
    (hn : n ≠ 0)
    (candidateRadius errorCap referenceRadius threshold c covarianceBound : ℝ)
    (hreferenceRadius : 0 ≤ referenceRadius) (hc : 0 ≤ c)
    (hcomponentBudget :
      (candidateRadius + errorCap) + referenceRadius + errorCap ≤ 3 / 4)
    (environmentShell : Set (NonAmplitudeEnvironment n r))
    (A : Set (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n))
    (hA : MeasurableSet A)
    (hA_environment : ∀ z, initializationActualStrictEnvironmentHigh
      (n := n) (r := r) M (renewalScalePositiveStrictCutoff n r M) z ∈ A →
        nonAmplitudeEnvironmentTuple n r z ∈ environmentShell)
    (hA_shell : ∀ z, initializationActualStrictEnvironmentHigh
      (n := n) (r := r) M (renewalScalePositiveStrictCutoff n r M) z ∈ A →
        z ∈ shell)
    (hcovariance : ∀ (e : NonAmplitudeEnvironment n r)
      (high : InitialAmplitudeEuclideanSpace n), (e, high) ∈ A →
      ‖finiteSourceFeatureCovariance
        (initializationPostFirstKickStrictReferenceCandidateFeatureMap target
          (etaKick n r expansion) e high)‖ ≤ covarianceBound)
    (hhalf : c * (covarianceBound / mu) / 3 ≤ 1 / 8)
    (hnormBudget : (covarianceBound + mu) * threshold ≤ referenceRadius ^ 2)
    (candidateFailure blockFailure : ℝ≥0∞)
    (hCandidate :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | nonAmplitudeEnvironmentTuple n r z ∈ environmentShell ∧
          candidateRadius < ‖initializationPostKickFrozenHighCandidateField
            target (n := n) (r := r) (M := M) (etaKick n r expansion)
            (renewalScalePositiveStrictCutoff n r M) z‖} ≤ candidateFailure)
    (hBlockError :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (({z | errorCap < ‖initializationPostFirstKickStrictHighBlockMapError
            (n := n) (r := r) (M := M) target expansion
            (renewalScalePositiveStrictCutoff n r M) z‖} ∪
          {z | errorCap < ‖initializationPostFirstKickStrictComplementFieldError
            condition z‖}) ∩ shell) ≤ blockFailure) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationPostFirstKickOutputInitialAmplitudeFieldTailEvent
          target n r (etaKick n r expansion) (3 / 4) ∩
        {z | initializationActualStrictEnvironmentHigh
          (n := n) (r := r) M (renewalScalePositiveStrictCutoff n r M) z ∈ A}) ≤
      candidateFailure +
        (blockFailure + ENNReal.ofReal
          (Real.exp (-(c * threshold / 2) + (4 / 21 : ℝ) * c * mu⁻¹)) ) := by
  let eta := etaKick n r expansion
  let tau := renewalScalePositiveStrictCutoff n r M
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let environmentEvent := {z : InitializationCoordinate n r → ℝ |
    initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z ∈ A}
  let candidateBad := {z : InitializationCoordinate n r → ℝ |
    nonAmplitudeEnvironmentTuple n r z ∈ environmentShell ∧
      candidateRadius < ‖initializationPostKickFrozenHighCandidateField
        target (n := n) (r := r) (M := M) eta tau z‖}
  let highMapBad := {z : InitializationCoordinate n r → ℝ |
    errorCap < ‖initializationPostFirstKickStrictHighBlockMapError
      (n := n) (r := r) (M := M) target expansion tau z‖}
  let complementErrorBad := {z : InitializationCoordinate n r → ℝ |
    errorCap < ‖initializationPostFirstKickStrictComplementFieldError condition z‖}
  let blockBad := (highMapBad ∪ complementErrorBad) ∩ shell
  let referenceEvent :=
    initializationPostFirstKickStrictReferenceCandidateComplementNormTailEvent
      target n r M eta tau referenceRadius
  have hCandidateBound : μ candidateBad ≤ candidateFailure := by
    simpa only [μ, candidateBad, eta, tau] using hCandidate
  have hBlockBound : μ blockBad ≤ blockFailure := by
    simpa only [μ, blockBad, highMapBad, complementErrorBad, tau] using hBlockError
  have hreferenceTail : μ (referenceEvent ∩ environmentEvent) ≤
      ENNReal.ofReal
        (Real.exp (-(c * threshold / 2) + (4 / 21 : ℝ) * c * mu⁻¹)) := by
    exact
      measure_initializationPostFirstKickStrictReferenceCandidateComplementNormTailEvent_inter_environmentHigh_le
        target hn eta tau hmu threshold referenceRadius c covarianceBound
          hreferenceRadius hc A hA hcovariance hhalf hnormBudget
  have hfieldComponents :=
    initializationPostFirstKickOutputInitialAmplitudeFieldTailEvent_subset_components
      condition hreference (candidateRadius + errorCap) errorCap referenceRadius
        hcomponentBudget
  have hdecomp : ∀ z, initializationPostFirstKickOutputStrictHighField target
      (M := M) eta tau z =
      initializationPostKickFrozenHighCandidateField
        target (n := n) (r := r) (M := M) eta tau z +
      initializationPostFirstKickStrictHighBlockMapError
        (n := n) (r := r) (M := M) target expansion tau z := by
    intro z
    simp only [initializationPostFirstKickOutputStrictHighField,
      initializationPostKickFrozenHighCandidateField,
      initializationPostFirstKickStrictHighBlockMapError,
      initializationActualStrictEnvironmentHigh,
      sourceActualCompressionStrictProjectedAmplitudePair_eq_toEuclideanLin,
      sub_apply, eta]
    abel_nf
  have hsubset :
      (initializationPostFirstKickOutputInitialAmplitudeFieldTailEvent
          target n r eta (3 / 4) ∩ environmentEvent) ⊆
        candidateBad ∪ (blockBad ∪ (referenceEvent ∩ environmentEvent)) := by
    intro z hz
    have hzShell : z ∈ shell := hA_shell z hz.2
    have hzEnvironment : nonAmplitudeEnvironmentTuple n r z ∈ environmentShell :=
      hA_environment z hz.2
    rcases hfieldComponents hz.1 with (hhigh | herror) | hreferenceEvent
    · by_cases hcandidate : candidateRadius <
          ‖initializationPostKickFrozenHighCandidateField
            target (n := n) (r := r) (M := M) eta tau z‖
      · exact Or.inl ⟨hzEnvironment, hcandidate⟩
      · by_cases hmap : errorCap <
            ‖initializationPostFirstKickStrictHighBlockMapError
              (n := n) (r := r) (M := M) target expansion tau z‖
        · exact Or.inr (Or.inl ⟨Or.inl hmap, hzShell⟩)
        · have hcandidateBound :
              ‖initializationPostKickFrozenHighCandidateField
                target (n := n) (r := r) (M := M) eta tau z‖ ≤ candidateRadius :=
            le_of_not_gt hcandidate
          have hmapBound :
              ‖initializationPostFirstKickStrictHighBlockMapError
                (n := n) (r := r) (M := M) target expansion tau z‖ ≤ errorCap :=
            le_of_not_gt hmap
          have hactualBound :
              ‖initializationPostFirstKickOutputStrictHighField target (M := M)
                eta tau z‖ ≤ candidateRadius + errorCap := by
            calc
              _ = ‖initializationPostKickFrozenHighCandidateField
                    target (n := n) (r := r) (M := M) eta tau z +
                  initializationPostFirstKickStrictHighBlockMapError
                    (n := n) (r := r) (M := M) target expansion tau z‖ := by
                rw [hdecomp z]
              _ ≤ ‖initializationPostKickFrozenHighCandidateField
                    target (n := n) (r := r) (M := M) eta tau z‖ +
                  ‖initializationPostFirstKickStrictHighBlockMapError
                    (n := n) (r := r) (M := M) target expansion tau z‖ :=
                norm_add_le _ _
              _ ≤ candidateRadius + errorCap :=
                add_le_add hcandidateBound hmapBound
          exact False.elim ((not_lt_of_ge hactualBound) hhigh)
    · exact Or.inr (Or.inl ⟨Or.inr herror, hzShell⟩)
    · exact Or.inr (Or.inr ⟨hreferenceEvent, hz.2⟩)
  calc
    μ (initializationPostFirstKickOutputInitialAmplitudeFieldTailEvent
        target n r eta (3 / 4) ∩ environmentEvent) ≤
        μ (candidateBad ∪ (blockBad ∪ (referenceEvent ∩ environmentEvent))) :=
      measure_mono hsubset
    _ ≤ μ candidateBad + μ (blockBad ∪ (referenceEvent ∩ environmentEvent)) :=
      measure_union_le _ _
    _ ≤ μ candidateBad + (μ blockBad + μ (referenceEvent ∩ environmentEvent)) := by
      gcongr
      exact measure_union_le _ _
    _ ≤ candidateFailure +
        (blockFailure + ENNReal.ofReal
          (Real.exp (-(c * threshold / 2) + (4 / 21 : ℝ) * c * mu⁻¹))) :=
      add_le_add hCandidateBound (add_le_add hBlockBound hreferenceTail)

end

end MMNNTrain
