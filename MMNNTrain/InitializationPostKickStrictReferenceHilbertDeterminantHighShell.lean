import MMNNTrain.InitializationPostKickStrictReferenceHilbertDeterminantGoodEvent
import MMNNTrain.InitializationPostKickStrictReferenceDeterminantHighShellGoodEvent
import MMNNTrain.InitializationPostKickStrictReferenceDeterminantHighShellTail
import MMNNTrain.InitializationPostKickStrictReferenceDeterminantProbability

/-!
The direct-Taylor high shell synchronized with the full Hilbert/determinant
strict-reference event.  The Hilbert-tail exclusion is kept as a separate
charge, while the resulting event feeds the existing entry and scheduled-tail
certificates without a repeated high-field premise.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- The direct-Taylor high shell with the full Hilbert source tail excluded. -/
def initializationPostKickStrictReferenceHilbertDeterminantHighShellGoodEvent
    (target : RealTrigPolynomial) (n r M : ℕ)
    (B A W H strictTau fullRadius complementRadius : ℝ)
    (delta sourceTau highRadius amplitudeRadius residualFloor d : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  initializationPostKickStrictReferenceDeterminantHighShellGoodEvent target n r M
    B A W H strictTau fullRadius complementRadius delta sourceTau highRadius amplitudeRadius
      residualFloor d ∩
    (initializationSourceInitialAmplitudeL2HilbertTailEvent n r fullRadius)ᶜ

/-- The synchronized event is contained in the previously checked
Hilbert/determinant event. -/
theorem mem_initializationPostKickStrictReferenceHilbertDeterminantGoodEvent_of_highShell
    (target : RealTrigPolynomial) {n r M : ℕ}
    (B A W H strictTau fullRadius complementRadius : ℝ)
    (delta sourceTau highRadius amplitudeRadius residualFloor d : ℝ)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostKickStrictReferenceHilbertDeterminantHighShellGoodEvent
      target n r M B A W H strictTau fullRadius complementRadius delta sourceTau highRadius
        amplitudeRadius residualFloor d) :
    z ∈ initializationPostKickStrictReferenceHilbertDeterminantGoodEvent target n r M
      B A W H strictTau fullRadius complementRadius d := by
  rcases hz with ⟨⟨⟨⟨hhigh, hfull⟩, hcomplement⟩, hdet⟩, hhilbert⟩
  have hstrict : z ∈ initializationPostKickStrictReferenceGoodEvent n r M B A W H
      strictTau fullRadius complementRadius :=
    ⟨⟨hhigh.1, hfull⟩, hcomplement⟩
  exact ⟨⟨hstrict, hhilbert⟩, hdet⟩

/-- The synchronized event supplies the high-field norm used by the strict
reference covariance transport. -/
theorem norm_sourceInitialAmplitude_actualStrictHigh_le_of_hilbertDeterminantHighShellGoodEvent
    (target : RealTrigPolynomial) {n r M : ℕ}
    (B A W H strictTau fullRadius complementRadius : ℝ)
    (delta sourceTau highRadius amplitudeRadius residualFloor d : ℝ)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostKickStrictReferenceHilbertDeterminantHighShellGoodEvent
      target n r M B A W H strictTau fullRadius complementRadius delta sourceTau highRadius
        amplitudeRadius residualFloor d) :
    ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationActualStrictEnvironmentHigh (n := n) (r := r) M strictTau z).2‖ ≤
      fullRadius + complementRadius := by
  have hdet := mem_initializationPostKickStrictReferenceHilbertDeterminantGoodEvent_of_highShell
    target B A W H strictTau fullRadius complementRadius delta sourceTau highRadius
      amplitudeRadius residualFloor d hz
  have hhilbert : z ∈ initializationPostKickStrictReferenceHilbertGoodEvent n r M B A W H
      strictTau fullRadius complementRadius := hdet.1
  have hparts := mem_initializationPostKickStrictReferenceHilbertGoodEvent
    B A W H strictTau fullRadius complementRadius hhilbert
  exact (norm_sourceInitialAmplitude_actualStrictHigh_lt_add_of_not_tails
    strictTau fullRadius complementRadius z hparts.2.2.1 hparts.2.2.2).le

/-- The direct-Taylor shell inside the synchronized event supplies the
post-kick relative target residual after the explicit movement calibration. -/
theorem hasInitializationPostKickRelativeTargetResidual_of_hilbertDeterminantHighShellGoodEvent
    (target : RealTrigPolynomial) {n r M : ℕ}
    (B A W H strictTau expansion fullRadius complementRadius : ℝ) {d : ℝ}
    (delta sourceTau highRadius amplitudeRadius residualFloor alpha beta etaInfinity : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H) (hn : n ≠ 0)
    (hdelta : 0 < delta) (hsourceTau : 0 < sourceTau)
    (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta)
    (hetaKick : 0 ≤ etaKick n r expansion)
    (hinitial_budget : highRadius + (delta + sourceTau) * amplitudeRadius ≤
      alpha * residualFloor)
    (htransport :
      alpha * (B + (n : ℝ) * A + target.coefficientSum) +
          2 * fullEntryResidualL2StoppedBallMovementCap n r A W
            (etaKick n r expansion * Real.sqrt (fullEntryGradientNormSqCap target n r B A W)) ≤
        beta * (residualFloor -
          fullEntryResidualL2StoppedBallMovementCap n r A W
            (etaKick n r expansion * Real.sqrt (fullEntryGradientNormSqCap target n r B A W))))
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostKickStrictReferenceHilbertDeterminantHighShellGoodEvent
      target n r M B A W H strictTau fullRadius complementRadius delta sourceTau highRadius
        amplitudeRadius residualFloor d) :
    HasInitializationPostKickRelativeTargetResidual target n r expansion beta z := by
  exact fullEntryDirectTaylorHighResidualShell_hasInitializationPostKickRelativeTargetResidual
    target B A W H delta sourceTau highRadius amplitudeRadius residualFloor alpha beta expansion
    etaInfinity hB hA hW hH hn hdelta hsourceTau halpha hbeta hetaKick hinitial_budget htransport
    hz.1.1.1.1

/-- The Hilbert/determinant high-shell event loses only the displayed
Hilbert-tail charge in addition to the direct-Taylor high-shell charges. -/
theorem measureReal_initializationPostKickStrictReferenceHilbertDeterminantHighShellGoodEvent_lower
    (target : RealTrigPolynomial) {n r M : ℕ}
    (B A W H strictTau fullRadius complementRadius : ℝ)
    (delta sourceTau highRadius amplitudeRadius residualFloor d : ℝ)
    {highFailure hilbertFailure : ℝ}
    (hhigh : 1 - highFailure ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostKickStrictReferenceDeterminantHighShellGoodEvent target n r M
          B A W H strictTau fullRadius complementRadius delta sourceTau highRadius
            amplitudeRadius residualFloor d))
    (hhilbert :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationSourceInitialAmplitudeL2HilbertTailEvent n r fullRadius) ≤
      hilbertFailure) :
    1 - (highFailure + hilbertFailure) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostKickStrictReferenceHilbertDeterminantHighShellGoodEvent target n r M
          B A W H strictTau fullRadius complementRadius delta sourceTau highRadius amplitudeRadius
            residualFloor d) := by
  have h := measureReal_inter_compl_lower_of_measure_le
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
    (initializationPostKickStrictReferenceDeterminantHighShellGoodEvent target n r M
      B A W H strictTau fullRadius complementRadius delta sourceTau highRadius amplitudeRadius
        residualFloor d)
    (initializationSourceInitialAmplitudeL2HilbertTailEvent n r fullRadius)
    hhigh hhilbert
  calc
    1 - (highFailure + hilbertFailure) = 1 - highFailure - hilbertFailure := by ring
    _ ≤ (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostKickStrictReferenceDeterminantHighShellGoodEvent target n r M
          B A W H strictTau fullRadius complementRadius delta sourceTau highRadius amplitudeRadius
            residualFloor d ∩
          (initializationSourceInitialAmplitudeL2HilbertTailEvent n r fullRadius)ᶜ) := by
      simpa only [initializationPostKickStrictReferenceHilbertDeterminantHighShellGoodEvent] using h

/-- Positive centered target energy supplies the deterministic reference
determinant needed to charge the synchronized event. -/
theorem measureReal_initializationPostKickStrictReferenceHilbertDeterminantHighShellGoodEvent_lower_of_centeredTargetEnergy
    (target : RealTrigPolynomial) (m s M N : ℕ) (k : Fin (2 + m))
    (B A W H strictTau expansion fullRadius complementRadius : ℝ)
    (delta sourceTau highRadius amplitudeRadius residualFloor : ℝ)
    (henergy : 0 < target.centeredTargetL2Energy) (hN : 0 < N)
    (hdelta : 0 ≤ delta) (hdelta_lt_one : delta < 1)
    (hdelta_rank : 2 / (9 * ((1 + s : ℕ) : ℝ) + 2) ≤ delta)
    (heta : 0 ≤ eta) (htau : 0 ≤ tau) (hepsilon : 0 ≤ epsilon)
    (hbudget : target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 *
      (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
          (2 + m) delta eta +
        initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
          (2 + m) (1 + s) N tau) ≤ rho)
    {highFailure fullFailure complementFailure hilbertFailure : ℝ}
    (hhigh : 1 - highFailure ≤
      (initializationProbabilitySpace (2 + m) (1 + s) :
        Measure (InitializationCoordinate (2 + m) (1 + s) → ℝ)).real
        (fullEntryDirectTaylorHighResidualShellEvent target B A W H delta sourceTau
          highRadius amplitudeRadius residualFloor))
    (hfull :
      (initializationProbabilitySpace (2 + m) (1 + s) :
        Measure (InitializationCoordinate (2 + m) (1 + s) → ℝ)).real
        (initializationSourceInitialAmplitudeOutputL2NormTailEvent (2 + m) (1 + s)
          fullRadius) ≤ fullFailure)
    (hcomplement :
      (initializationProbabilitySpace (2 + m) (1 + s) :
        Measure (InitializationCoordinate (2 + m) (1 + s) → ℝ)).real
        (initializationActualStrictComplementSourceTailEvent (2 + m) (1 + s) M strictTau
          complementRadius) ≤ complementFailure)
    (hhilbert :
      (initializationProbabilitySpace (2 + m) (1 + s) :
        Measure (InitializationCoordinate (2 + m) (1 + s) → ℝ)).real
        (initializationSourceInitialAmplitudeL2HilbertTailEvent (2 + m) (1 + s)
          fullRadius) ≤ hilbertFailure) :
    1 - (highFailure + fullFailure + complementFailure + hilbertFailure +
      (8 * Real.exp (-epsilon ^ 2 /
        (2 * ∑ _q : Fin (2 + m), boundedIntervalSubgaussianVariance
          (-target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope (2 + m))
          (target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope (2 + m)))) +
        (((N + 1 : ℕ) : ℝ) ^ 2 *
          initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
            (2 + m) (1 + s) delta eta +
          2 * ((1 + s : ℕ) : ℝ) * ((2 + m : ℕ) : ℝ) *
            Real.exp (-(3 * tau / 2))))) ≤
      (initializationProbabilitySpace (2 + m) (1 + s) :
        Measure (InitializationCoordinate (2 + m) (1 + s) → ℝ)).real
        (initializationPostKickStrictReferenceHilbertDeterminantHighShellGoodEvent target
          (2 + m) (1 + s) M B A W H strictTau fullRadius complementRadius delta sourceTau
            highRadius amplitudeRadius residualFloor
            ((initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
              target (2 + m) (1 + s)).det / 2 -
              finiteTwoDeterminantEntrywiseLoss
                (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
                  target (2 + m) (1 + s)) (epsilon + rho))) := by
  have hreference : 0 <
      (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
        target (2 + m) (1 + s)).det :=
    target.det_targetBasisTestPopulationReference_pos_of_centeredTargetL2Energy_pos m s henergy
  let d : ℝ :=
    (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
      target (2 + m) (1 + s)).det / 2 -
      finiteTwoDeterminantEntrywiseLoss
        (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
          target (2 + m) (1 + s)) (epsilon + rho)
  have hdet :=
    measureReal_targetBasisTestReferenceDetLowerEvent_compl_le_of_reference_det_pos
      k (by omega : 2 + m ≠ 0) (by positivity : 0 < (1 + s : ℕ)) hN
      target delta eta tau epsilon rho hdelta hdelta_lt_one hdelta_rank heta htau hepsilon
      hbudget hreference
  have hhighDet :=
    measureReal_initializationPostKickStrictReferenceDeterminantHighShellGoodEvent_lower
      target (n := 2 + m) (r := 1 + s) (M := M) B A W H strictTau fullRadius complementRadius
      delta sourceTau highRadius amplitudeRadius residualFloor d hhigh hfull hcomplement hdet
  have hcombined :=
    measureReal_initializationPostKickStrictReferenceHilbertDeterminantHighShellGoodEvent_lower
      target (n := 2 + m) (r := 1 + s) (M := M) B A W H strictTau fullRadius complementRadius
      delta sourceTau highRadius amplitudeRadius residualFloor d hhighDet hhilbert
  calc
    1 - (highFailure + fullFailure + complementFailure + hilbertFailure +
        (8 * Real.exp (-epsilon ^ 2 /
          (2 * ∑ _q : Fin (2 + m), boundedIntervalSubgaussianVariance
            (-target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope (2 + m))
            (target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope (2 + m)))) +
          (((N + 1 : ℕ) : ℝ) ^ 2 *
            initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
              (2 + m) (1 + s) delta eta +
            2 * ((1 + s : ℕ) : ℝ) * ((2 + m : ℕ) : ℝ) *
              Real.exp (-(3 * tau / 2))))) =
        1 - (highFailure + fullFailure + complementFailure +
          (8 * Real.exp (-epsilon ^ 2 /
            (2 * ∑ _q : Fin (2 + m), boundedIntervalSubgaussianVariance
              (-target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope (2 + m))
              (target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope (2 + m)))) +
            (((N + 1 : ℕ) : ℝ) ^ 2 *
              initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
                (2 + m) (1 + s) delta eta +
            2 * ((1 + s : ℕ) : ℝ) * ((2 + m : ℕ) : ℝ) *
                Real.exp (-(3 * tau / 2)))) + hilbertFailure) := by ring
    _ ≤ (initializationProbabilitySpace (2 + m) (1 + s) :
        Measure (InitializationCoordinate (2 + m) (1 + s) → ℝ)).real
        (initializationPostKickStrictReferenceHilbertDeterminantHighShellGoodEvent target
          (2 + m) (1 + s) M B A W H strictTau fullRadius complementRadius delta sourceTau
            highRadius amplitudeRadius residualFloor
            ((initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
              target (2 + m) (1 + s)).det / 2 -
              finiteTwoDeterminantEntrywiseLoss
                (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
                  target (2 + m) (1 + s)) (epsilon + rho))) := by
      simpa only [d, Nat.cast_add, Nat.cast_one] using hcombined

/-- The centered-energy high-shell ledger can pay its Hilbert-tail charge from
the ordinary full-entry failure budget and the canonical fibre Markov term.
This removes the independent Hilbert-tail probability input. -/
theorem measureReal_initializationPostKickStrictReferenceHilbertDeterminantHighShellGoodEvent_lower_of_centeredTargetEnergy_of_fullEntryCharge
    (target : RealTrigPolynomial) (m s M N : ℕ) (k : Fin (2 + m))
    (B A W H strictTau expansion fullRadius complementRadius : ℝ)
    (delta sourceTau highRadius amplitudeRadius residualFloor : ℝ)
    (henergy : 0 < target.centeredTargetL2Energy) (hN : 0 < N)
    (hfullRadius : 0 < fullRadius)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hdelta : 0 ≤ delta) (hdelta_lt_one : delta < 1)
    (hdelta_rank : 2 / (9 * ((1 + s : ℕ) : ℝ) + 2) ≤ delta)
    (heta : 0 ≤ eta) (htau : 0 ≤ tau) (hepsilon : 0 ≤ epsilon)
    (hbudget : target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 *
      (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
          (2 + m) delta eta +
        initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
          (2 + m) (1 + s) N tau) ≤ rho)
    {highFailure entryFailure fullFailure complementFailure : ℝ}
    (hhigh : 1 - highFailure ≤
      (initializationProbabilitySpace (2 + m) (1 + s) :
        Measure (InitializationCoordinate (2 + m) (1 + s) → ℝ)).real
        (fullEntryDirectTaylorHighResidualShellEvent target B A W H delta sourceTau
          highRadius amplitudeRadius residualFloor))
    (hentry : 1 - entryFailure ≤
      (initializationProbabilitySpace (2 + m) (1 + s) :
        Measure (InitializationCoordinate (2 + m) (1 + s) → ℝ)).real
        (fullEntryEvent (2 + m) (1 + s) B A W H))
    (hfull :
      (initializationProbabilitySpace (2 + m) (1 + s) :
        Measure (InitializationCoordinate (2 + m) (1 + s) → ℝ)).real
        (initializationSourceInitialAmplitudeOutputL2NormTailEvent (2 + m) (1 + s)
          fullRadius) ≤ fullFailure)
    (hcomplement :
      (initializationProbabilitySpace (2 + m) (1 + s) :
        Measure (InitializationCoordinate (2 + m) (1 + s) → ℝ)).real
        (initializationActualStrictComplementSourceTailEvent (2 + m) (1 + s) M strictTau
          complementRadius) ≤ complementFailure) :
    1 - (highFailure + fullFailure + complementFailure +
      (entryFailure + (1 / 3 : ℝ) *
        (Real.sqrt (1 + ((1 + s : ℕ) : ℝ) * W ^ 2) *
          Real.sqrt ((2 + m : ℕ) : ℝ)) ^ 2 / fullRadius ^ 2) +
      (8 * Real.exp (-epsilon ^ 2 /
        (2 * ∑ _q : Fin (2 + m), boundedIntervalSubgaussianVariance
          (-target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope (2 + m))
          (target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope (2 + m)))) +
        (((N + 1 : ℕ) : ℝ) ^ 2 *
          initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
            (2 + m) (1 + s) delta eta +
          2 * ((1 + s : ℕ) : ℝ) * ((2 + m : ℕ) : ℝ) *
            Real.exp (-(3 * tau / 2))))) ≤
      (initializationProbabilitySpace (2 + m) (1 + s) :
        Measure (InitializationCoordinate (2 + m) (1 + s) → ℝ)).real
        (initializationPostKickStrictReferenceHilbertDeterminantHighShellGoodEvent target
          (2 + m) (1 + s) M B A W H strictTau fullRadius complementRadius delta sourceTau
            highRadius amplitudeRadius residualFloor
            ((initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
              target (2 + m) (1 + s)).det / 2 -
              finiteTwoDeterminantEntrywiseLoss
                (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
                  target (2 + m) (1 + s)) (epsilon + rho))) := by
  let μ : Measure (InitializationCoordinate (2 + m) (1 + s) → ℝ) :=
    initializationProbabilitySpace (2 + m) (1 + s)
  let full := fullEntryEvent (2 + m) (1 + s) B A W H
  have hfull_compl : μ.real fullᶜ ≤ entryFailure := by
    have hsum : μ.real full + μ.real fullᶜ = 1 :=
      probReal_add_probReal_compl (measurableSet_fullEntryEvent (2 + m) (1 + s) B A W H)
    have hentry' : 1 - entryFailure ≤ μ.real full := by
      simpa only [μ, full] using hentry
    linarith
  have hmap := measureReal_map_initializationSourceInitialAmplitudeL2HilbertHSEvent_compl_le_fullEntryEvent_compl
    (n := 2 + m) (r := 1 + s) (by omega : 2 + m ≠ 0) B A W H hW
  have hhsFailure :
      (((initializationProbabilitySpace (2 + m) (1 + s) :
        Measure (InitializationCoordinate (2 + m) (1 + s) → ℝ)).map
        (nonAmplitudeEnvironmentTuple (2 + m) (1 + s))).real
          (initializationSourceInitialAmplitudeL2HilbertHSEvent (2 + m) (1 + s)
            (Real.sqrt (1 + ((1 + s : ℕ) : ℝ) * W ^ 2) *
              Real.sqrt ((2 + m : ℕ) : ℝ)))ᶜ) ≤ entryFailure := by
    exact hmap.trans (by simpa only [μ, full] using hfull_compl)
  have hhilbert :
      (initializationProbabilitySpace (2 + m) (1 + s) :
        Measure (InitializationCoordinate (2 + m) (1 + s) → ℝ)).real
        (initializationSourceInitialAmplitudeL2HilbertTailEvent (2 + m) (1 + s)
          fullRadius) ≤
      entryFailure + (1 / 3 : ℝ) *
        (Real.sqrt (1 + ((1 + s : ℕ) : ℝ) * W ^ 2) *
          Real.sqrt ((2 + m : ℕ) : ℝ)) ^ 2 / fullRadius ^ 2 := by
    simpa only [μ] using
      measureReal_initializationSourceInitialAmplitudeL2HilbertTailEvent_le_of_HSEvent
        (n := 2 + m) (r := 1 + s) (by omega : 2 + m ≠ 0)
        (Real.sqrt (1 + ((1 + s : ℕ) : ℝ) * W ^ 2) *
          Real.sqrt ((2 + m : ℕ) : ℝ)) hfullRadius hhsFailure
  simpa only [μ] using
    measureReal_initializationPostKickStrictReferenceHilbertDeterminantHighShellGoodEvent_lower_of_centeredTargetEnergy
      target m s M N k B A W H strictTau expansion fullRadius complementRadius
      delta sourceTau highRadius amplitudeRadius residualFloor henergy hN hdelta hdelta_lt_one
      hdelta_rank heta htau hepsilon hbudget hhigh hfull hcomplement hhilbert

/-- The synchronized event discharges the high-field premise of the
positive-margin first-kick PL certificate. -/
theorem initializedMMNNPostEntry_pl_zero_of_hilbertDeterminantHighShellGoodEvent_of_calibration
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0)
    (B A W H strictTau expansion fullRadius complementRadius : ℝ) {d : ℝ} (hd : 0 ≤ d)
    (delta sourceTau highRadius amplitudeRadius residualFloor beta etaInfinity : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hdelta : 0 < delta) (hsourceTau : 0 < sourceTau)
    (hbeta : 0 ≤ beta) (hbeta_lt_one : beta < 1)
    (hetaKick : 0 ≤ etaKick n r expansion)
    (hhigh_budget : highRadius + (delta + sourceTau) * amplitudeRadius ≤
      (beta / 2) * residualFloor)
    (hceiling : B + (n : ℝ) * A + target.coefficientSum ≤ 3 * residualFloor / 2)
    (hmovement : 12 * fullEntryResidualL2StoppedBallMovementCap n r A W
      (etaKick n r expansion * Real.sqrt (fullEntryGradientNormSqCap target n r B A W)) ≤
        beta * residualFloor)
    (hmargin : 0 < initializationPostKickReferenceDeterminantMargin
      target n r B W fullRadius complementRadius expansion d)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostKickStrictReferenceHilbertDeterminantHighShellGoodEvent
      target n r M B A W H strictTau fullRadius complementRadius delta sourceTau highRadius
        amplitudeRadius residualFloor d) :
    ((n : ℝ) *
      (2 * (initializationPostKickReferenceDeterminantMargin
        target n r B W fullRadius complementRadius expansion d * (1 - beta) ^ 2 - 2 * beta))) *
        initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z 0 ≤
      initializedMMNNPostEntryGradientSq target (etaKick n r expansion) etaInfinity z 0 := by
  exact initializationPostKickStrictReferenceDeterminantHighShellGoodEvent_entry_pl_of_calibration
    target hn B A W H strictTau expansion fullRadius complementRadius hd
    delta sourceTau highRadius amplitudeRadius residualFloor beta etaInfinity
    hB hA hW hH hdelta hsourceTau hbeta hbeta_lt_one hetaKick hhigh_budget hceiling hmovement
    hmargin hz.1
    (norm_sourceInitialAmplitude_actualStrictHigh_le_of_hilbertDeterminantHighShellGoodEvent
      target B A W H strictTau fullRadius complementRadius delta sourceTau highRadius
        amplitudeRadius residualFloor d hz)

/-- The synchronized event supplies the deterministic scheduled-tail field;
only the candidate-ball containment remains a dynamic input. -/
theorem initializationPostKickStrictReferenceHilbertDeterminantHighShellGoodEvent_scheduledTail
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0)
    (B A W H strictTau expansion fullRadius complementRadius : ℝ) {d : ℝ} (hd : 0 ≤ d)
    (delta sourceTau highRadius amplitudeRadius residualFloor alpha beta radius etaInfinity : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hdelta : 0 < delta) (hsourceTau : 0 < sourceTau)
    (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta) (hbeta_lt_one : beta < 1)
    (hetaInfinity : 0 < etaInfinity) (hetaInfinity_lt_kick : etaInfinity < etaKick n r expansion)
    (hradius : 0 ≤ radius)
    (hinitial_budget : highRadius + (delta + sourceTau) * amplitudeRadius ≤
      alpha * residualFloor)
    (htransport :
      alpha * (B + (n : ℝ) * A + target.coefficientSum) +
          2 * fullEntryResidualL2StoppedBallMovementCap n r A W
            (etaKick n r expansion * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) +
              radius) ≤
        beta * (residualFloor -
          fullEntryResidualL2StoppedBallMovementCap n r A W
            (etaKick n r expansion * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) +
              radius)))
    (hmargin : 0 ≤ initializationPostKickReferenceDeterminantMargin
      target n r B W fullRadius complementRadius expansion d)
    (hcurvature : 0 ≤ initializationPostKickStrictReferenceDeterminantHighShellBallCurvature
      target n r B A W expansion radius)
    (hstability : 2 * etaInfinity *
      initializationPostKickStrictReferenceDeterminantHighShellBallCurvature
        target n r B A W expansion radius ≤ 1)
    (hrate : etaInfinity *
      initializationPostKickStrictReferenceDeterminantHighShellBallPLConstant
        target n r B W fullRadius complementRadius expansion d beta radius / 2 ≤ 1)
    (hconstant : 0 ≤
      initializationPostKickStrictReferenceDeterminantHighShellBallPLConstant
        target n r B W fullRadius complementRadius expansion d beta radius)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostKickStrictReferenceHilbertDeterminantHighShellGoodEvent
      target n r M B A W H strictTau fullRadius complementRadius delta sourceTau highRadius
        amplitudeRadius residualFloor d)
    (hcandidate : ∀ t : ℕ, ∀ s ∈ Set.Icc 0 1,
      trainableEuclideanDistance
        ((initializedPopulationGradientRun target (etaKick n r expansion) etaInfinity z).postEntryTrajectory 0)
        ((initializedPopulationGradientRun target (etaKick n r expansion) etaInfinity z).postEntryCandidateSegment t s) ≤ radius) :
    ScheduledTrajectoryTailConditions
      (initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z)
      (initializedMMNNPostEntryGradientSq target (etaKick n r expansion) etaInfinity z)
      (etaKick n r expansion) etaInfinity
      (initializationPostKickStrictReferenceDeterminantHighShellBallCurvature
        target n r B A W expansion radius)
      (initializationPostKickStrictReferenceDeterminantHighShellBallPLConstant
        target n r B W fullRadius complementRadius expansion d beta radius) := by
  exact initializationPostKickStrictReferenceDeterminantHighShellGoodEvent_scheduledTail
    target hn B A W H strictTau expansion fullRadius complementRadius hd
    delta sourceTau highRadius amplitudeRadius residualFloor alpha beta radius etaInfinity
    hB hA hW hH hdelta hsourceTau halpha hbeta hbeta_lt_one hetaInfinity
    hetaInfinity_lt_kick hradius hinitial_budget htransport hmargin hcurvature hstability hrate
    hconstant hz.1
    (norm_sourceInitialAmplitude_actualStrictHigh_le_of_hilbertDeterminantHighShellGoodEvent
      target B A W H strictTau fullRadius complementRadius delta sourceTau highRadius
        amplitudeRadius residualFloor d hz)
    hcandidate

end RealTrigPolynomial

end

end MMNNTrain
