import MMNNTrain.Initialization.EntryKick.Reference.InitializationPostKickStrictReferenceHilbertGoodEvent
import MMNNTrain.Initialization.EntryKick.Reference.InitializationPostKickStrictReferenceCandidateProjectedEnergyGlobalTail

/-!
# The output source tail is redundant in the Hilbert reference shell

The output source is one coordinate of the full Hilbert source. Thus the
augmented strict-reference shell needs only three distinct tail exclusions.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The output source norm is bounded by the full Hilbert source norm. -/
theorem sourceInitialAmplitudeOutputL2Norm_le_fullHilbert
    {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (xi : InitialAmplitudeEuclideanSpace n) :
    sourceInitialAmplitudeOutputL2Norm e xi ≤
      ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e xi‖ := by
  rw [sourceInitialAmplitudeOutputL2Norm_eq]
  change ‖(sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e xi) none‖ ≤ _
  exact PiLp.norm_apply_le _ none

/-- Failure of the output source cap implies failure of the full Hilbert cap. -/
theorem initializationSourceInitialAmplitudeOutputL2NormTailEvent_subset_hilbertTail
    (n r : ℕ) (radius : ℝ) :
    initializationSourceInitialAmplitudeOutputL2NormTailEvent n r radius ⊆
      initializationSourceInitialAmplitudeL2HilbertTailEvent n r radius := by
  intro z hz
  exact hz.trans (sourceInitialAmplitudeOutputL2Norm_le_fullHilbert
    (nonAmplitudeEnvironmentTuple n r z)
    (initializationStandardizedOutputAmplitudeEuclideanVector n r z))

/-- The Hilbert strict-reference shell is exactly the full-entry event with
the complement and full-Hilbert tails removed. -/
theorem initializationPostKickStrictReferenceHilbertGoodEvent_eq_threeWay
    (n r M : ℕ) (B A W H tau fullRadius complementRadius : ℝ) :
    initializationPostKickStrictReferenceHilbertGoodEvent n r M B A W H tau
      fullRadius complementRadius =
      (fullEntryEvent n r B A W H ∩
        (initializationActualStrictComplementSourceTailEvent n r M tau
          complementRadius)ᶜ) ∩
        (initializationSourceInitialAmplitudeL2HilbertTailEvent n r fullRadius)ᶜ := by
  ext z
  constructor
  · intro hz
    exact ⟨⟨hz.1.1.1, hz.1.2⟩, hz.2⟩
  · intro hz
    refine ⟨⟨⟨hz.1.1, ?_⟩, hz.1.2⟩, hz.2⟩
    exact fun houtput ↦ hz.2
      (initializationSourceInitialAmplitudeOutputL2NormTailEvent_subset_hilbertTail
        n r fullRadius houtput)

/-- Intersect a capture event already contained in full entry with the
strict-reference half-ridge event without paying for the output-source tail
separately. Its failure is already contained in the full Hilbert-tail event. -/
theorem measureReal_inter_strictReferenceHalfRidgeGoodEvent_lower_of_subset_fullEntry_and_hilbert
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (B A W H fullRadius complementRadius threshold : ℝ)
    (good : Set (InitializationCoordinate n r → ℝ))
    {goodFailure complementFailure hilbertFailure energyFailure : ℝ}
    (hgood : 1 - goodFailure ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real good)
    (hgoodEntry : good ⊆ fullEntryEvent n r B A W H)
    (hcomplement :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationActualStrictComplementSourceTailEvent n r M tau complementRadius) ≤
        complementFailure)
    (hhilbert :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationSourceInitialAmplitudeL2HilbertTailEvent n r fullRadius) ≤
        hilbertFailure)
    (henergy :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostFirstKickStrictReferenceComplementRidgeEnergyEvent
          condition (mu / 2) (by linarith) threshold) ≤ energyFailure) :
    1 - (goodFailure + complementFailure + hilbertFailure + energyFailure) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (good ∩ initializationPostKickStrictReferenceHalfRidgeGoodEvent condition B A W H
          fullRadius complementRadius threshold) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let complementTail :=
    initializationActualStrictComplementSourceTailEvent n r M tau complementRadius
  let hilbertTail := initializationSourceInitialAmplitudeL2HilbertTailEvent n r fullRadius
  let energyTail := initializationPostFirstKickStrictReferenceComplementRidgeEnergyEvent
    condition (mu / 2) (by linarith) threshold
  let goodComplement := good ∩ complementTailᶜ
  let goodHilbert := goodComplement ∩ hilbertTailᶜ
  let goodHalfRidge := goodHilbert ∩ energyTailᶜ
  have hgoodComplement :
      1 - (goodFailure + complementFailure) ≤ μ.real goodComplement := by
    have h := measureReal_inter_compl_lower_of_measure_le μ good complementTail
      hgood hcomplement
    calc
      1 - (goodFailure + complementFailure) = (1 - goodFailure) - complementFailure := by ring
      _ ≤ μ.real goodComplement := by
        simpa only [goodComplement, complementTail] using h
  have hgoodHilbert :
      1 - (goodFailure + complementFailure + hilbertFailure) ≤ μ.real goodHilbert := by
    have h := measureReal_inter_compl_lower_of_measure_le μ goodComplement hilbertTail
      hgoodComplement hhilbert
    calc
      1 - (goodFailure + complementFailure + hilbertFailure) =
          (1 - (goodFailure + complementFailure)) - hilbertFailure := by ring
      _ ≤ μ.real goodHilbert := by
        simpa only [goodHilbert, goodComplement, hilbertTail, complementTail] using h
  have hgoodHalfRidge :
      1 - (goodFailure + complementFailure + hilbertFailure + energyFailure) ≤
        μ.real goodHalfRidge := by
    have h := measureReal_inter_compl_lower_of_measure_le μ goodHilbert energyTail
      hgoodHilbert henergy
    calc
      1 - (goodFailure + complementFailure + hilbertFailure + energyFailure) =
          (1 - (goodFailure + complementFailure + hilbertFailure)) - energyFailure := by ring
      _ ≤ μ.real goodHalfRidge := by
        simpa only [goodHalfRidge, goodHilbert, energyTail, hilbertTail,
          goodComplement, complementTail] using h
  have hsubset : goodHalfRidge ⊆
      good ∩ initializationPostKickStrictReferenceHalfRidgeGoodEvent condition B A W H
        fullRadius complementRadius threshold := by
    intro z hz
    rcases hz with ⟨⟨⟨hg, hcomplement⟩, hhilbert⟩, henergy⟩
    refine ⟨hg, ?_⟩
    change z ∈ initializationPostKickStrictReferenceHilbertGoodEvent n r M B A W H tau
        fullRadius complementRadius ∧ z ∉ energyTail at ⊢
    rw [initializationPostKickStrictReferenceHilbertGoodEvent_eq_threeWay]
    exact ⟨⟨⟨hgoodEntry hg, hcomplement⟩, hhilbert⟩, henergy⟩
  calc
    1 - (goodFailure + complementFailure + hilbertFailure + energyFailure) ≤
        μ.real goodHalfRidge := hgoodHalfRidge
    _ ≤ μ.real (good ∩ initializationPostKickStrictReferenceHalfRidgeGoodEvent condition
        B A W H fullRadius complementRadius threshold) := measureReal_mono hsubset

/-- Localize the frozen-energy failure to an environment/high-amplitude
subset. This is the version used with the sharper
covariance-localized candidate tail; the base event must already lie in that
shell, but the energy failure need not be small away from it. -/
theorem
    measureReal_inter_strictReferenceHalfRidgeGoodEvent_lower_of_subset_fullEntry_and_localizedHilbertEnergy
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (B A W H fullRadius complementRadius threshold : ℝ)
    (good : Set (InitializationCoordinate n r → ℝ))
    (environmentHigh : Set (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n))
    {goodFailure complementFailure hilbertFailure energyFailure : ℝ}
    (hgood : 1 - goodFailure ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real good)
    (hgoodEntry : good ⊆ fullEntryEvent n r B A W H)
    (hgoodEnvironment : good ⊆ {z | initializationActualStrictEnvironmentHigh
      (n := n) (r := r) M tau z ∈ environmentHigh})
    (hcomplement :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationActualStrictComplementSourceTailEvent n r M tau complementRadius) ≤
        complementFailure)
    (hhilbert :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationSourceInitialAmplitudeL2HilbertTailEvent n r fullRadius) ≤
        hilbertFailure)
    (henergy :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostFirstKickStrictReferenceComplementRidgeEnergyEvent
          condition (mu / 2) (by linarith) threshold ∩
        {z | initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z ∈
          environmentHigh}) ≤ energyFailure) :
    1 - (goodFailure + complementFailure + hilbertFailure + energyFailure) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (good ∩ initializationPostKickStrictReferenceHalfRidgeGoodEvent condition B A W H
          fullRadius complementRadius threshold) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let complementTail :=
    initializationActualStrictComplementSourceTailEvent n r M tau complementRadius
  let hilbertTail := initializationSourceInitialAmplitudeL2HilbertTailEvent n r fullRadius
  let energyTail := initializationPostFirstKickStrictReferenceComplementRidgeEnergyEvent
    condition (mu / 2) (by linarith) threshold
  let environmentEvent :=
    {z | initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z ∈ environmentHigh}
  let localEnergyTail := energyTail ∩ environmentEvent
  let goodComplement := good ∩ complementTailᶜ
  let goodHilbert := goodComplement ∩ hilbertTailᶜ
  let goodHalfRidge := goodHilbert ∩ localEnergyTailᶜ
  have hgoodComplement :
      1 - (goodFailure + complementFailure) ≤ μ.real goodComplement := by
    have h := measureReal_inter_compl_lower_of_measure_le μ good complementTail
      hgood hcomplement
    calc
      1 - (goodFailure + complementFailure) = (1 - goodFailure) - complementFailure := by ring
      _ ≤ μ.real goodComplement := by
        simpa only [goodComplement, complementTail] using h
  have hgoodHilbert :
      1 - (goodFailure + complementFailure + hilbertFailure) ≤ μ.real goodHilbert := by
    have h := measureReal_inter_compl_lower_of_measure_le μ goodComplement hilbertTail
      hgoodComplement hhilbert
    calc
      1 - (goodFailure + complementFailure + hilbertFailure) =
          (1 - (goodFailure + complementFailure)) - hilbertFailure := by ring
      _ ≤ μ.real goodHilbert := by
        simpa only [goodHilbert, goodComplement, hilbertTail, complementTail] using h
  have hgoodHalfRidge :
      1 - (goodFailure + complementFailure + hilbertFailure + energyFailure) ≤
        μ.real goodHalfRidge := by
    have h := measureReal_inter_compl_lower_of_measure_le μ goodHilbert localEnergyTail
      hgoodHilbert henergy
    calc
      1 - (goodFailure + complementFailure + hilbertFailure + energyFailure) =
          (1 - (goodFailure + complementFailure + hilbertFailure)) - energyFailure := by ring
      _ ≤ μ.real goodHalfRidge := by
        simpa only [goodHalfRidge, goodHilbert, localEnergyTail, hilbertTail,
          goodComplement, complementTail, environmentEvent, energyTail] using h
  have hsubset : goodHalfRidge ⊆
      good ∩ initializationPostKickStrictReferenceHalfRidgeGoodEvent condition B A W H
        fullRadius complementRadius threshold := by
    intro z hz
    rcases hz with ⟨⟨⟨hg, hcomplement⟩, hhilbert⟩, hlocalEnergy⟩
    have henergyNot : z ∉ energyTail := by
      intro henergy
      exact hlocalEnergy ⟨henergy, hgoodEnvironment hg⟩
    refine ⟨hg, ?_⟩
    change z ∈ initializationPostKickStrictReferenceHilbertGoodEvent n r M B A W H tau
        fullRadius complementRadius ∧ z ∉ energyTail at ⊢
    rw [initializationPostKickStrictReferenceHilbertGoodEvent_eq_threeWay]
    exact ⟨⟨⟨hgoodEntry hg, hcomplement⟩, hhilbert⟩, henergyNot⟩
  calc
    1 - (goodFailure + complementFailure + hilbertFailure + energyFailure) ≤
        μ.real goodHalfRidge := hgoodHalfRidge
    _ ≤ μ.real (good ∩ initializationPostKickStrictReferenceHalfRidgeGoodEvent condition
        B A W H fullRadius complementRadius threshold) := measureReal_mono hsubset

/-- The covariance-localized Gaussian candidate tail directly closes the
frozen-energy slot of the half-ridge splice. The remaining inputs are the
measurable covariance shell, its covariance cap, and the deterministic
containment of the base good event in that shell. -/
theorem
    measureReal_inter_strictReferenceHalfRidgeGoodEvent_lower_of_candidateLocalizedEnergy
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (hreference : condition.referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta)
    (hn : n ≠ 0) (B A W H fullRadius complementRadius threshold : ℝ)
    (good : Set (InitializationCoordinate n r → ℝ))
    (environmentHigh : Set (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n))
    (hEnvironmentHigh : MeasurableSet environmentHigh)
    (c covarianceBound : ℝ) (hc : 0 ≤ c)
    (hcovariance : ∀ (e : NonAmplitudeEnvironment n r)
      (high : InitialAmplitudeEuclideanSpace n), (e, high) ∈ environmentHigh →
      ‖finiteSourceFeatureCovariance
        (initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e high)‖ ≤
          covarianceBound)
    (hhalf : c * (covarianceBound / (mu / 2)) / 3 ≤ 1 / 8)
    {goodFailure complementFailure hilbertFailure : ℝ}
    (hgood : 1 - goodFailure ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real good)
    (hgoodEntry : good ⊆ fullEntryEvent n r B A W H)
    (hgoodEnvironment : good ⊆ {z | initializationActualStrictEnvironmentHigh
      (n := n) (r := r) M tau z ∈ environmentHigh})
    (hcomplement :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationActualStrictComplementSourceTailEvent n r M tau complementRadius) ≤
        complementFailure)
    (hhilbert :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationSourceInitialAmplitudeL2HilbertTailEvent n r fullRadius) ≤
        hilbertFailure) :
    1 - (goodFailure + complementFailure + hilbertFailure +
        Real.exp (-(c * threshold / 2) + (4 / 21 : ℝ) * c * (mu / 2)⁻¹)) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (good ∩ initializationPostKickStrictReferenceHalfRidgeGoodEvent condition B A W H
          fullRadius complementRadius threshold) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let energyTail := initializationPostFirstKickStrictReferenceComplementRidgeEnergyEvent
    condition (mu / 2) (by linarith) threshold
  let environmentEvent :=
    {z | initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z ∈ environmentHigh}
  have hmuHalf : 0 < mu / 2 := by linarith
  have henergyENN :=
    initializationPostFirstKickStrictReferenceCandidate_energyTail_inter_environmentHigh_of_covarianceBound
      target (n := n) (r := r) (M := M) hn eta tau hmuHalf threshold c covarianceBound hc
      environmentHigh hEnvironmentHigh
      hcovariance hhalf
  have henergyENN' :
      μ (energyTail ∩ environmentEvent) ≤
        ENNReal.ofReal
          (Real.exp (-(c * threshold / 2) + (4 / 21 : ℝ) * c * (mu / 2)⁻¹)) := by
    change (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationPostFirstKickStrictReferenceComplementRidgeEnergyEvent
        condition (mu / 2) (by linarith) threshold ∩
        {z | initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z ∈
          environmentHigh}) ≤ _
    rw [initializationPostFirstKickStrictReferenceComplementRidgeEnergyEvent_eq_candidate
      condition hreference (mu / 2) (by linarith) threshold]
    exact henergyENN
  have henergy :
      μ.real (energyTail ∩ environmentEvent) ≤
        Real.exp (-(c * threshold / 2) + (4 / 21 : ℝ) * c * (mu / 2)⁻¹) := by
    change (μ (energyTail ∩ environmentEvent)).toReal ≤ _
    have hreal :=
      (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr henergyENN'
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at hreal
    exact hreal
  exact measureReal_inter_strictReferenceHalfRidgeGoodEvent_lower_of_subset_fullEntry_and_localizedHilbertEnergy
    condition B A W H fullRadius complementRadius threshold good environmentHigh hgood hgoodEntry
    hgoodEnvironment hcomplement hhilbert henergy

#print axioms
  measureReal_inter_strictReferenceHalfRidgeGoodEvent_lower_of_subset_fullEntry_and_hilbert
#print axioms
  measureReal_inter_strictReferenceHalfRidgeGoodEvent_lower_of_subset_fullEntry_and_localizedHilbertEnergy
#print axioms
  measureReal_inter_strictReferenceHalfRidgeGoodEvent_lower_of_candidateLocalizedEnergy
#print axioms initializationPostKickStrictReferenceHilbertGoodEvent_eq_threeWay

end

end MMNNTrain
