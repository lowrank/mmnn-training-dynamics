import MMNNTrain.InitializationPostKickStrictReferenceGoodEvent
import MMNNTrain.InitializationPostKickStrictReferenceLedgerFullEntryBounds
import MMNNTrain.InitializationPostKickStrictReferenceCandidateHilbertSchmidtBound

/-!
The strict-reference shell with the full Hilbert source tail made explicit.

The older shell controls the output projection tail used by the conditional
source Markov estimate.  The actual/reference error estimate additionally
needs the full Hilbert source norm, so this file intersects that shell with
the corresponding Hilbert-tail complement and keeps its charge as an explicit
input.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The strict-reference shell augmented by the full source Hilbert-tail
complement needed for the actual/reference error adapter. -/
def initializationPostKickStrictReferenceHilbertGoodEvent
    (n r M : ℕ) (B A W H tau fullRadius complementRadius : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  initializationPostKickStrictReferenceGoodEvent n r M B A W H tau
    fullRadius complementRadius ∩
      (initializationSourceInitialAmplitudeL2HilbertTailEvent n r fullRadius)ᶜ

/-- Membership in the augmented shell exposes every tail exclusion consumed by
the deterministic strict-reference component adapter. -/
theorem mem_initializationPostKickStrictReferenceHilbertGoodEvent
    {n r M : ℕ} (B A W H tau fullRadius complementRadius : ℝ)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostKickStrictReferenceHilbertGoodEvent n r M B A W H tau
      fullRadius complementRadius) :
    z ∈ fullEntryEvent n r B A W H ∧
      z ∉ initializationSourceInitialAmplitudeOutputL2NormTailEvent n r fullRadius ∧
        z ∉ initializationSourceInitialAmplitudeL2HilbertTailEvent n r fullRadius ∧
          z ∉ initializationActualStrictComplementSourceTailEvent n r M tau
            complementRadius := by
  have hgood := mem_initializationPostKickStrictReferenceGoodEvent
    B A W H tau fullRadius complementRadius hz.1
  exact ⟨hgood.1, hgood.2.1, hz.2, hgood.2.2⟩

/-- The augmented shell loses only the displayed full Hilbert-tail charge in
addition to the three charges already used for the output strict-reference
shell. -/
theorem measureReal_initializationPostKickStrictReferenceHilbertGoodEvent_lower
    {n r M : ℕ} (B A W H tau fullRadius complementRadius : ℝ)
    {entryFailure outputFailure complementFailure hilbertFailure : ℝ}
    (hgood : 1 - (entryFailure + outputFailure + complementFailure) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostKickStrictReferenceGoodEvent n r M B A W H tau
          fullRadius complementRadius))
    (hhilbert :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationSourceInitialAmplitudeL2HilbertTailEvent n r fullRadius) ≤
      hilbertFailure) :
    1 - (entryFailure + outputFailure + complementFailure + hilbertFailure) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostKickStrictReferenceHilbertGoodEvent n r M B A W H tau
          fullRadius complementRadius) := by
  have hinter := measureReal_inter_compl_lower_of_measure_le
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
    (initializationPostKickStrictReferenceGoodEvent n r M B A W H tau
      fullRadius complementRadius)
    (initializationSourceInitialAmplitudeL2HilbertTailEvent n r fullRadius)
    hgood hhilbert
  calc
    1 - (entryFailure + outputFailure + complementFailure + hilbertFailure) =
        (1 - (entryFailure + outputFailure + complementFailure)) - hilbertFailure := by ring
    _ ≤ (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostKickStrictReferenceGoodEvent n r M B A W H tau
          fullRadius complementRadius ∩
          (initializationSourceInitialAmplitudeL2HilbertTailEvent n r fullRadius)ᶜ) := hinter
    _ = (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostKickStrictReferenceHilbertGoodEvent n r M B A W H tau
          fullRadius complementRadius) := by rfl

/-- Install the frozen-high strict-reference condition on the augmented shell.
The high-field bound is derived from the full Hilbert and strict-complement
tail exclusions, so the only independent analytic input is the effective
dimension estimate. -/
noncomputable def initializationPostKickStrictReferenceCondition_of_hilbertGoodEvent
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0)
    (tau expansion mu : ℝ) (hmu : 0 < mu)
    (B A W H : ℝ) (hW : 0 ≤ W)
    (dimensionBound fullRadius complementRadius : ℝ)
    (heffectiveDimension : ∀ (e : NonAmplitudeEnvironment n r)
      (high : InitialAmplitudeEuclideanSpace n),
      finiteSourceRidgeEffectiveDimension
        (initializationPostFirstKickStrictReferenceCandidateFeatureMap
          target (etaKick n r expansion) e high)
        mu hmu ≤ dimensionBound) :
    InitializationPostFirstKickStrictReferenceCondition target (etaKick n r expansion) M tau mu hmu
      (initializationPostKickStrictReferenceHilbertGoodEvent n r M B A W H tau
        fullRadius complementRadius)
      dimensionBound
      (2 * ((r : ℝ) * W * (Real.sqrt (r : ℝ) * |expansion| *
        (2 * complementRadius *
          (B + target.coefficientSum +
            2 * (fullRadius + complementRadius) + complementRadius))))) :=
  initializationPostKickStrictReferenceCondition_of_fullEntryTailBounds
    target hn tau expansion mu hmu B A W H hW
    (initializationPostKickStrictReferenceHilbertGoodEvent n r M B A W H tau
      fullRadius complementRadius)
    dimensionBound fullRadius complementRadius
    (fun z hz ↦ (mem_initializationPostKickStrictReferenceHilbertGoodEvent
      B A W H tau fullRadius complementRadius hz).1)
    (fun z hz ↦
      (norm_sourceInitialAmplitude_actualStrictHigh_lt_add_of_not_tails
        tau fullRadius complementRadius z
        (mem_initializationPostKickStrictReferenceHilbertGoodEvent
          B A W H tau fullRadius complementRadius hz).2.2.1
        (mem_initializationPostKickStrictReferenceHilbertGoodEvent
          B A W H tau fullRadius complementRadius hz).2.2.2).le)
    (fun z hz ↦ (mem_initializationPostKickStrictReferenceHilbertGoodEvent
      B A W H tau fullRadius complementRadius hz).2.1)
    (fun z hz ↦ (mem_initializationPostKickStrictReferenceHilbertGoodEvent
      B A W H tau fullRadius complementRadius hz).2.2.2)
    heffectiveDimension

/-- Specialize the augmented-shell constructor to the standard inverse-ridge
effective-dimension bound of the literal frozen-high candidate. -/
noncomputable def initializationPostKickStrictReferenceCondition_of_hilbertGoodEvent_inv
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0)
    (tau expansion mu : ℝ) (hmu : 0 < mu)
    (B A W H : ℝ) (hW : 0 ≤ W)
    (fullRadius complementRadius : ℝ) :
    InitializationPostFirstKickStrictReferenceCondition target (etaKick n r expansion) M tau mu hmu
      (initializationPostKickStrictReferenceHilbertGoodEvent n r M B A W H tau
        fullRadius complementRadius)
      mu⁻¹
      (2 * ((r : ℝ) * W * (Real.sqrt (r : ℝ) * |expansion| *
        (2 * complementRadius *
          (B + target.coefficientSum +
            2 * (fullRadius + complementRadius) + complementRadius))))) :=
  initializationPostKickStrictReferenceCondition_of_hilbertGoodEvent
    target hn tau expansion mu hmu B A W H hW mu⁻¹ fullRadius complementRadius
    (fun e high ↦
      initializationPostFirstKickStrictReferenceCandidate_effectiveDimension_le_inv
        target hn (etaKick n r expansion) mu hmu e high)

/-- Package the usual scalar covariance budget together with the inverse-ridge
strict-reference condition.  This is the small deterministic handoff needed
by the ridge comparison: the displayed covariance error is at most `mu / 2`
whenever its four-times budget is at most `mu`. -/
theorem initializationPostKickStrictReferenceCondition_of_hilbertGoodEvent_inv_of_covariance_budget
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0)
    (tau expansion mu : ℝ) (hmu : 0 < mu)
    (B A W H : ℝ) (hW : 0 ≤ W)
    (fullRadius complementRadius : ℝ)
    (hbudget : 4 * ((r : ℝ) * W * (Real.sqrt (r : ℝ) * |expansion| *
      (2 * complementRadius *
        (B + target.coefficientSum +
          2 * (fullRadius + complementRadius) + complementRadius)))) ≤ mu) :
    ∃ covarianceError : ℝ,
      ∃ condition : InitializationPostFirstKickStrictReferenceCondition
        target (etaKick n r expansion) M tau mu hmu
          (initializationPostKickStrictReferenceHilbertGoodEvent n r M B A W H tau
            fullRadius complementRadius)
          mu⁻¹ covarianceError,
        covarianceError ≤ mu / 2 := by
  let covarianceError : ℝ :=
    2 * ((r : ℝ) * W * (Real.sqrt (r : ℝ) * |expansion| *
      (2 * complementRadius *
        (B + target.coefficientSum +
          2 * (fullRadius + complementRadius) + complementRadius))))
  have herror : covarianceError ≤ mu / 2 := by
    dsimp only [covarianceError]
    linarith
  exact ⟨covarianceError,
    initializationPostKickStrictReferenceCondition_of_hilbertGoodEvent_inv
      target hn tau expansion mu hmu B A W H hW fullRadius complementRadius,
    herror⟩

/-- On the augmented shell, excluding the frozen complementary-energy event
is exactly the remaining pointwise input for the canonical component event. -/
theorem mem_initializationPostFirstKickStrictReferenceHalfRidgeComponentEvent_of_mem_hilbertGoodEvent_not_frozenEnergy
    {n r M : ℕ} {target : RealTrigPolynomial} {tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)}
    {dimensionBound covarianceError : ℝ}
    (expansion : ℝ)
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target (etaKick n r expansion) M tau mu hmu shell dimensionBound covarianceError)
    (hreference : condition.referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target
        (etaKick n r expansion))
    (hn : n ≠ 0) (B A W H fullRadius complementRadius threshold : ℝ)
    (hA : 0 ≤ A) (hW : 0 ≤ W) (htau : 0 < tau)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostKickStrictReferenceHilbertGoodEvent n r M B A W H tau
      fullRadius complementRadius)
    (hfrozen : z ∉ initializationPostFirstKickStrictReferenceComplementRidgeEnergyEvent
      condition (mu / 2) (by linarith) threshold) :
    z ∈ initializationPostFirstKickStrictReferenceHalfRidgeComponentEvent condition
      B A W H (2 * target.coefficientSum ^ 2) (mu * threshold)
      ((fullRadius + complementRadius) / tau)
      (((n : ℝ) * A) * ((r : ℝ) * W *
        (Real.sqrt (r : ℝ) * |expansion| *
          (2 * complementRadius *
            (B + target.coefficientSum +
              2 * (fullRadius + complementRadius) + complementRadius))))) := by
  have hparts := mem_initializationPostKickStrictReferenceHilbertGoodEvent
    B A W H tau fullRadius complementRadius hz
  exact mem_initializationPostFirstKickStrictReferenceHalfRidgeComponentEvent_of_fullEntry_sourceTails_not_frozenEnergy
    expansion condition hreference hn B A W H fullRadius complementRadius threshold hA hW htau
    hparts.1 hparts.2.2.1 hparts.2.2.2 hfrozen

/-- The final finite common event is the augmented source shell with the
frozen complementary-energy failure removed. -/
noncomputable def initializationPostKickStrictReferenceHalfRidgeGoodEvent
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (B A W H fullRadius complementRadius threshold : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  initializationPostKickStrictReferenceHilbertGoodEvent n r M B A W H tau
    fullRadius complementRadius ∩
      (initializationPostFirstKickStrictReferenceComplementRidgeEnergyEvent
        condition (mu / 2) (by linarith) threshold)ᶜ

/-- The augmented source shell and the frozen-energy tail splice into one
real-measure lower bound.  The four source/entry charges and the Gaussian
energy charge stay as explicit caller-provided quantities. -/
theorem measureReal_initializationPostKickStrictReferenceHalfRidgeGoodEvent_lower
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (B A W H fullRadius complementRadius threshold : ℝ)
    {sourceFailure energyFailure : ℝ}
    (hsource : 1 - sourceFailure ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostKickStrictReferenceHilbertGoodEvent n r M B A W H tau
          fullRadius complementRadius))
    (henergy :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostFirstKickStrictReferenceComplementRidgeEnergyEvent
          condition (mu / 2) (by linarith) threshold) ≤ energyFailure) :
    1 - (sourceFailure + energyFailure) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostKickStrictReferenceHalfRidgeGoodEvent condition B A W H
          fullRadius complementRadius threshold) := by
  have hinter := measureReal_inter_compl_lower_of_measure_le
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
    (initializationPostKickStrictReferenceHilbertGoodEvent n r M B A W H tau
      fullRadius complementRadius)
    (initializationPostFirstKickStrictReferenceComplementRidgeEnergyEvent
      condition (mu / 2) (by linarith) threshold)
    hsource henergy
  calc
    1 - (sourceFailure + energyFailure) = (1 - sourceFailure) - energyFailure := by ring
    _ ≤ (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostKickStrictReferenceHilbertGoodEvent n r M B A W H tau
          fullRadius complementRadius ∩
          (initializationPostFirstKickStrictReferenceComplementRidgeEnergyEvent
            condition (mu / 2) (by linarith) threshold)ᶜ) := hinter
    _ = (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostKickStrictReferenceHalfRidgeGoodEvent condition B A W H
          fullRadius complementRadius threshold) := by rfl

/-- Every point in the finite common event lies in the canonical component
event at the deterministic target budget and the displayed source/error
budgets, once the reference map is the literal frozen-high candidate. -/
theorem mem_initializationPostFirstKickStrictReferenceHalfRidgeComponentEvent_of_mem_halfRidgeGoodEvent
    {n r M : ℕ} {target : RealTrigPolynomial} {tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (expansion : ℝ)
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target (etaKick n r expansion) M tau mu hmu shell dimensionBound covarianceError)
    (hreference : condition.referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target
        (etaKick n r expansion))
    (hn : n ≠ 0) (B A W H fullRadius complementRadius threshold : ℝ)
    (hA : 0 ≤ A) (hW : 0 ≤ W) (htau : 0 < tau)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostKickStrictReferenceHalfRidgeGoodEvent condition B A W H
      fullRadius complementRadius threshold) :
    z ∈ initializationPostFirstKickStrictReferenceHalfRidgeComponentEvent condition
      B A W H (2 * target.coefficientSum ^ 2) (mu * threshold)
      ((fullRadius + complementRadius) / tau)
      (((n : ℝ) * A) * ((r : ℝ) * W *
        (Real.sqrt (r : ℝ) * |expansion| *
          (2 * complementRadius *
            (B + target.coefficientSum +
              2 * (fullRadius + complementRadius) + complementRadius))))) := by
  exact mem_initializationPostFirstKickStrictReferenceHalfRidgeComponentEvent_of_mem_hilbertGoodEvent_not_frozenEnergy
    expansion condition hreference hn B A W H fullRadius complementRadius threshold hA hW htau
    hz.1 hz.2

/-- Transfer the finite common-event probability lower bound to the canonical
component event by monotonicity. -/
theorem measureReal_initializationPostFirstKickStrictReferenceHalfRidgeComponentEvent_lower_of_halfRidgeGoodEvent
    {n r M : ℕ} {target : RealTrigPolynomial} {tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (expansion : ℝ)
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target (etaKick n r expansion) M tau mu hmu shell dimensionBound covarianceError)
    (hreference : condition.referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target
        (etaKick n r expansion))
    (hn : n ≠ 0) (B A W H fullRadius complementRadius threshold : ℝ)
    (hA : 0 ≤ A) (hW : 0 ≤ W) (htau : 0 < tau)
    {sourceFailure energyFailure : ℝ}
    (hsource : 1 - sourceFailure ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostKickStrictReferenceHilbertGoodEvent n r M B A W H tau
          fullRadius complementRadius))
    (henergy :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostFirstKickStrictReferenceComplementRidgeEnergyEvent
          condition (mu / 2) (by linarith) threshold) ≤ energyFailure) :
    1 - (sourceFailure + energyFailure) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostFirstKickStrictReferenceHalfRidgeComponentEvent condition
          B A W H (2 * target.coefficientSum ^ 2) (mu * threshold)
          ((fullRadius + complementRadius) / tau)
          (((n : ℝ) * A) * ((r : ℝ) * W *
            (Real.sqrt (r : ℝ) * |expansion| *
              (2 * complementRadius *
                (B + target.coefficientSum +
                  2 * (fullRadius + complementRadius) + complementRadius)))))) := by
  have hgood := measureReal_initializationPostKickStrictReferenceHalfRidgeGoodEvent_lower
    condition B A W H fullRadius complementRadius threshold hsource henergy
  calc
    1 - (sourceFailure + energyFailure) ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          (initializationPostKickStrictReferenceHalfRidgeGoodEvent condition B A W H
            fullRadius complementRadius threshold) := hgood
    _ ≤ (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostFirstKickStrictReferenceHalfRidgeComponentEvent condition
          B A W H (2 * target.coefficientSum ^ 2) (mu * threshold)
          ((fullRadius + complementRadius) / tau)
          (((n : ℝ) * A) * ((r : ℝ) * W *
            (Real.sqrt (r : ℝ) * |expansion| *
              (2 * complementRadius *
                (B + target.coefficientSum +
                  2 * (fullRadius + complementRadius) + complementRadius)))))) := by
      apply measureReal_mono
      intro z hz
      exact mem_initializationPostFirstKickStrictReferenceHalfRidgeComponentEvent_of_mem_halfRidgeGoodEvent
        expansion condition hreference hn B A W H fullRadius complementRadius threshold hA hW htau hz
      exact measure_ne_top _ _

/-- A single ledger-facing theorem collecting the four source/entry charges
and the existing Gaussian complementary-energy charge. -/
theorem measureReal_initializationPostFirstKickStrictReferenceHalfRidgeComponentEvent_lower_of_explicit_charges
    {n r M : ℕ} {target : RealTrigPolynomial} {tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (expansion : ℝ)
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target (etaKick n r expansion) M tau mu hmu shell dimensionBound covarianceError)
    (hreference : condition.referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target
        (etaKick n r expansion))
    (hn : n ≠ 0) (B A W H fullRadius complementRadius threshold : ℝ)
    (hA : 0 ≤ A) (hW : 0 ≤ W) (htau : 0 < tau)
    {entryFailure outputFailure complementFailure hilbertFailure : ℝ}
    (hentry : 1 - entryFailure ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (fullEntryEvent n r B A W H))
    (houtput :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationSourceInitialAmplitudeOutputL2NormTailEvent n r fullRadius) ≤
      outputFailure)
    (hcomplement :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationActualStrictComplementSourceTailEvent n r M tau complementRadius) ≤
      complementFailure)
    (hhilbert :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationSourceInitialAmplitudeL2HilbertTailEvent n r fullRadius) ≤
      hilbertFailure) :
    1 - (entryFailure + outputFailure + complementFailure + hilbertFailure +
      Real.exp (-((mu / 2) * threshold / 2) + (mu / 2) * (mu / 2)⁻¹ / 3)) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostFirstKickStrictReferenceHalfRidgeComponentEvent condition
          B A W H (2 * target.coefficientSum ^ 2) (mu * threshold)
          ((fullRadius + complementRadius) / tau)
          (((n : ℝ) * A) * ((r : ℝ) * W *
            (Real.sqrt (r : ℝ) * |expansion| *
              (2 * complementRadius *
                (B + target.coefficientSum +
                  2 * (fullRadius + complementRadius) + complementRadius)))))) := by
  have hgood := measureReal_initializationPostKickStrictReferenceGoodEvent_lower
    B A W H tau fullRadius complementRadius hentry houtput hcomplement
  have hsource := measureReal_initializationPostKickStrictReferenceHilbertGoodEvent_lower
    B A W H tau fullRadius complementRadius hgood hhilbert
  have henergy := measureReal_initializationPostFirstKickStrictReferenceComplementRidgeEnergyEvent_le_exp
    condition hreference hn (mu / 2) (by linarith) threshold
  have hcomponent :=
    measureReal_initializationPostFirstKickStrictReferenceHalfRidgeComponentEvent_lower_of_halfRidgeGoodEvent
      expansion condition hreference hn B A W H fullRadius complementRadius threshold hA hW htau
      (energyFailure :=
        Real.exp (-((mu / 2) * threshold / 2) + (mu / 2) * (mu / 2)⁻¹ / 3))
      hsource henergy
  calc
    1 - (entryFailure + outputFailure + complementFailure + hilbertFailure +
        Real.exp (-((mu / 2) * threshold / 2) + (mu / 2) * (mu / 2)⁻¹ / 3)) =
        1 - ((entryFailure + outputFailure + complementFailure + hilbertFailure) +
          Real.exp (-((mu / 2) * threshold / 2) + (mu / 2) * (mu / 2)⁻¹ / 3)) := by ring
    _ ≤ _ := hcomponent

/-- Insert the canonical Hilbert--Schmidt environment charge into the complete
component-event ledger. -/
theorem measureReal_initializationPostFirstKickStrictReferenceHalfRidgeComponentEvent_lower_of_HSEvent_charge
    {n r M : ℕ} {target : RealTrigPolynomial} {tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (expansion : ℝ)
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target (etaKick n r expansion) M tau mu hmu shell dimensionBound covarianceError)
    (hreference : condition.referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target
        (etaKick n r expansion))
    (hn : n ≠ 0) (B A W H fullRadius complementRadius threshold : ℝ)
    (hfullRadius : 0 < fullRadius) (hA : 0 ≤ A) (hW : 0 ≤ W) (htau : 0 < tau)
    (hilbertScale : ℝ)
    {entryFailure outputFailure complementFailure hsFailure : ℝ}
    (hentry : 1 - entryFailure ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (fullEntryEvent n r B A W H))
    (houtput :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationSourceInitialAmplitudeOutputL2NormTailEvent n r fullRadius) ≤
      outputFailure)
    (hcomplement :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationActualStrictComplementSourceTailEvent n r M tau complementRadius) ≤
      complementFailure)
    (hhsFailure :
      (((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r)).real
          (initializationSourceInitialAmplitudeL2HilbertHSEvent n r hilbertScale)ᶜ) ≤
      hsFailure) :
    1 - (entryFailure + outputFailure + complementFailure +
      (hsFailure + (1 / 3 : ℝ) * hilbertScale ^ 2 / fullRadius ^ 2) +
      Real.exp (-((mu / 2) * threshold / 2) + (mu / 2) * (mu / 2)⁻¹ / 3)) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostFirstKickStrictReferenceHalfRidgeComponentEvent condition
          B A W H (2 * target.coefficientSum ^ 2) (mu * threshold)
          ((fullRadius + complementRadius) / tau)
          (((n : ℝ) * A) * ((r : ℝ) * W *
            (Real.sqrt (r : ℝ) * |expansion| *
              (2 * complementRadius *
                (B + target.coefficientSum +
                  2 * (fullRadius + complementRadius) + complementRadius)))))) := by
  have hhilbert := measureReal_initializationSourceInitialAmplitudeL2HilbertTailEvent_le_of_HSEvent
    hn hilbertScale hfullRadius hhsFailure
  exact measureReal_initializationPostFirstKickStrictReferenceHalfRidgeComponentEvent_lower_of_explicit_charges
    expansion condition hreference hn B A W H fullRadius complementRadius threshold hA hW htau
    hentry houtput hcomplement hhilbert

/- The full-entry envelope now supplies the canonical Hilbert--Schmidt
   environment charge.  Thus callers need only the existing full-entry
   failure budget; no independent analytic-tail premise is required. -/
theorem measureReal_initializationPostFirstKickStrictReferenceHalfRidgeComponentEvent_lower_of_fullEntry_HSEvent_charge
    {n r M : ℕ} {target : RealTrigPolynomial} {tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (expansion : ℝ)
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target (etaKick n r expansion) M tau mu hmu shell dimensionBound covarianceError)
    (hreference : condition.referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target
        (etaKick n r expansion))
    (hn : n ≠ 0) (B A W H fullRadius complementRadius threshold : ℝ)
    (hfullRadius : 0 < fullRadius) (hA : 0 ≤ A) (hW : 0 ≤ W) (htau : 0 < tau)
    {entryFailure outputFailure complementFailure : ℝ}
    (hentry : 1 - entryFailure ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (fullEntryEvent n r B A W H))
    (houtput :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationSourceInitialAmplitudeOutputL2NormTailEvent n r fullRadius) ≤
      outputFailure)
    (hcomplement :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationActualStrictComplementSourceTailEvent n r M tau complementRadius) ≤
      complementFailure) :
    1 - (entryFailure + outputFailure + complementFailure +
      (entryFailure + (1 / 3 : ℝ) *
        (Real.sqrt (1 + (r : ℝ) * W ^ 2) * Real.sqrt (n : ℝ)) ^ 2 /
          fullRadius ^ 2) +
      Real.exp (-((mu / 2) * threshold / 2) + (mu / 2) * (mu / 2)⁻¹ / 3)) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostFirstKickStrictReferenceHalfRidgeComponentEvent condition
          B A W H (2 * target.coefficientSum ^ 2) (mu * threshold)
          ((fullRadius + complementRadius) / tau)
          (((n : ℝ) * A) * ((r : ℝ) * W *
            (Real.sqrt (r : ℝ) * |expansion| *
              (2 * complementRadius *
                (B + target.coefficientSum +
                  2 * (fullRadius + complementRadius) + complementRadius)))))) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have hmap := measureReal_map_initializationSourceInitialAmplitudeL2HilbertHSEvent_compl_le_fullEntryEvent_compl
    (n := n) (r := r) hn B A W H hW
  have hcomplementEntry : μ.real (fullEntryEvent n r B A W H)ᶜ ≤ entryFailure := by
    have hsum : μ.real (fullEntryEvent n r B A W H) +
        μ.real (fullEntryEvent n r B A W H)ᶜ = 1 :=
      probReal_add_probReal_compl (measurableSet_fullEntryEvent n r B A W H)
    have hentry' : 1 - entryFailure ≤ μ.real (fullEntryEvent n r B A W H) := by
      simpa only [μ] using hentry
    linarith
  have hhsFailure :
      (((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r)).real
          (initializationSourceInitialAmplitudeL2HilbertHSEvent n r
            (Real.sqrt (1 + (r : ℝ) * W ^ 2) * Real.sqrt (n : ℝ)))ᶜ) ≤
      entryFailure := by
    exact hmap.trans (by simpa only [μ] using hcomplementEntry)
  exact measureReal_initializationPostFirstKickStrictReferenceHalfRidgeComponentEvent_lower_of_HSEvent_charge
    expansion condition hreference hn B A W H fullRadius complementRadius threshold hfullRadius hA hW htau
    (Real.sqrt (1 + (r : ℝ) * W ^ 2) * Real.sqrt (n : ℝ)) hentry houtput hcomplement hhsFailure

/-- Once the displayed scalar ledger budget is met, the finite common event
implies the literal half-ridge ledger event pointwise. -/
theorem mem_initializationPostFirstKickStrictReferenceHalfRidgeLedgerEvent_of_mem_halfRidgeGoodEvent
    {n r M : ℕ} {target : RealTrigPolynomial} {tau mu zeta : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (expansion : ℝ)
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target (etaKick n r expansion) M tau mu hmu shell dimensionBound covarianceError)
    (hreference : condition.referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target
        (etaKick n r expansion))
    (hn : n ≠ 0) (B A W H fullRadius complementRadius threshold : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (htau : 0 < tau)
    (hbudget :
      16 * (2 * target.coefficientSum ^ 2) + 8 * (mu * threshold) +
        16 * ((fullRadius + complementRadius) / tau) ^ 2 +
        16 * (((n : ℝ) * A) * ((r : ℝ) * W *
          (Real.sqrt (r : ℝ) * |expansion| *
            (2 * complementRadius *
              (B + target.coefficientSum +
                2 * (fullRadius + complementRadius) + complementRadius))))) ^ 2 +
        32 * B ^ 2 +
        8 * (|etaKick n r expansion| * (B + (n : ℝ) * A + target.coefficientSum)) ^ 2 +
        8 * (|etaKick n r expansion| *
          ((n : ℝ) * (B + (n : ℝ) * A + target.coefficientSum))) ^ 2 ≤ zeta ^ 2 / 2)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostKickStrictReferenceHalfRidgeGoodEvent condition B A W H
      fullRadius complementRadius threshold) :
    z ∈ initializationPostFirstKickStrictReferenceHalfRidgeLedgerEvent condition zeta := by
  have hcomponent :=
    mem_initializationPostFirstKickStrictReferenceHalfRidgeComponentEvent_of_mem_halfRidgeGoodEvent
      expansion condition hreference hn B A W H fullRadius complementRadius threshold hA hW htau hz
  exact mem_initializationPostFirstKickStrictReferenceHalfRidgeLedgerEvent_of_memComponentEvent
    condition B A W H (2 * target.coefficientSum ^ 2) (mu * threshold)
      ((fullRadius + complementRadius) / tau)
      (((n : ℝ) * A) * ((r : ℝ) * W *
        (Real.sqrt (r : ℝ) * |expansion| *
          (2 * complementRadius *
            (B + target.coefficientSum +
              2 * (fullRadius + complementRadius) + complementRadius))))) hB hA hbudget
    hcomponent

end

end MMNNTrain
