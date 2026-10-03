import MMNNTrain.Initialization.EntryKick.Reference.InitializationPostKickStrictReferenceConditionFullEntryTailBounds
import MMNNTrain.Scaffold.Probability.Conditioning.MeasureRealIntersectionTailLowerBound

/-!
The literal common shell for the frozen-high strict reference.

It intersects full entry with the complements of the ordinary source-output
tail and the actual strict-complement source tail.  This is the smallest
event on which the deterministic strict-reference installation has all of
its residual, row, high-field, and complement-field inputs.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The concrete full-entry/source-tail shell for the strict frozen-high
reference construction. -/
def initializationPostKickStrictReferenceGoodEvent
    (n r M : ℕ) (B A W H tau fullRadius complementRadius : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  (fullEntryEvent n r B A W H ∩
    (initializationSourceInitialAmplitudeOutputL2NormTailEvent n r fullRadius)ᶜ) ∩
      (initializationActualStrictComplementSourceTailEvent n r M tau complementRadius)ᶜ

/-- Membership in the concrete strict-reference shell supplies the three
literal event memberships used by its deterministic installation. -/
theorem mem_initializationPostKickStrictReferenceGoodEvent
    {n r M : ℕ} (B A W H tau fullRadius complementRadius : ℝ)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostKickStrictReferenceGoodEvent n r M B A W H tau
      fullRadius complementRadius) :
    z ∈ fullEntryEvent n r B A W H ∧
      z ∉ initializationSourceInitialAmplitudeOutputL2NormTailEvent n r fullRadius ∧
        z ∉ initializationActualStrictComplementSourceTailEvent n r M tau complementRadius :=
  ⟨hz.1.1, hz.1.2, hz.2⟩

/-- Three already-established real failure charges give the lower probability
of the literal common strict-reference shell.  No independence is used. -/
theorem measureReal_initializationPostKickStrictReferenceGoodEvent_lower
    {n r M : ℕ} (B A W H tau fullRadius complementRadius : ℝ)
    {entryFailure fullFailure complementFailure : ℝ}
    (hentry : 1 - entryFailure ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (fullEntryEvent n r B A W H))
    (hfull : (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      (initializationSourceInitialAmplitudeOutputL2NormTailEvent n r fullRadius) ≤ fullFailure)
    (hcomplement :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationActualStrictComplementSourceTailEvent n r M tau complementRadius) ≤
          complementFailure) :
    1 - (entryFailure + fullFailure + complementFailure) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostKickStrictReferenceGoodEvent n r M B A W H tau
          fullRadius complementRadius) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let entry := fullEntryEvent n r B A W H
  let fullTail := initializationSourceInitialAmplitudeOutputL2NormTailEvent n r fullRadius
  let complementTail :=
    initializationActualStrictComplementSourceTailEvent n r M tau complementRadius
  have hfirst : 1 - (entryFailure + fullFailure) ≤ μ.real (entry ∩ fullTailᶜ) := by
    have h := measureReal_inter_compl_lower_of_measure_le μ entry fullTail hentry hfull
    calc
      1 - (entryFailure + fullFailure) = 1 - entryFailure - fullFailure := by ring
      _ ≤ μ.real (entry ∩ fullTailᶜ) := h
  have hsecond :=
    measureReal_inter_compl_lower_of_measure_le μ (entry ∩ fullTailᶜ) complementTail
      hfirst hcomplement
  calc
    1 - (entryFailure + fullFailure + complementFailure) =
        1 - (entryFailure + fullFailure) - complementFailure := by ring
    _ ≤ μ.real ((entry ∩ fullTailᶜ) ∩ complementTailᶜ) := hsecond
    _ = (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostKickStrictReferenceGoodEvent n r M B A W H tau
          fullRadius complementRadius) := by rfl

/-- The concrete strict-reference shell installs the frozen-high covariance
condition with no eventwise hypotheses left beyond the effective-dimension
bound. -/
noncomputable def initializationPostKickStrictReferenceCondition_of_goodEvent
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0)
    (tau expansion mu : ℝ) (hmu : 0 < mu)
    (B A W H : ℝ) (hW : 0 ≤ W)
    (dimensionBound fullRadius complementRadius : ℝ)
    (hhigh : ∀ z, z ∈ initializationPostKickStrictReferenceGoodEvent n r M B A W H tau
      fullRadius complementRadius →
      ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2‖ ≤
        fullRadius + complementRadius)
    (heffectiveDimension : ∀ (e : NonAmplitudeEnvironment n r)
      (high : InitialAmplitudeEuclideanSpace n),
      finiteSourceRidgeEffectiveDimension
        (initializationPostFirstKickStrictReferenceCandidateFeatureMap
          target (etaKick n r expansion) e high)
        mu hmu ≤ dimensionBound) :
    InitializationPostFirstKickStrictReferenceCondition target (etaKick n r expansion) M tau mu hmu
      (initializationPostKickStrictReferenceGoodEvent n r M B A W H tau
        fullRadius complementRadius)
      dimensionBound
      (2 * ((r : ℝ) * W * (Real.sqrt (r : ℝ) * |expansion| *
        (2 * complementRadius *
          (B + target.coefficientSum +
            2 * (fullRadius + complementRadius) + complementRadius))))) :=
  initializationPostKickStrictReferenceCondition_of_fullEntryTailBounds
    target hn tau expansion mu hmu B A W H hW
    (initializationPostKickStrictReferenceGoodEvent n r M B A W H tau
      fullRadius complementRadius)
    dimensionBound fullRadius complementRadius
    (fun z hz ↦ (mem_initializationPostKickStrictReferenceGoodEvent
      B A W H tau fullRadius complementRadius hz).1)
    hhigh
    (fun z hz ↦ (mem_initializationPostKickStrictReferenceGoodEvent
      B A W H tau fullRadius complementRadius hz).2.1)
    (fun z hz ↦ (mem_initializationPostKickStrictReferenceGoodEvent
      B A W H tau fullRadius complementRadius hz).2.2)
    heffectiveDimension

end

end MMNNTrain
