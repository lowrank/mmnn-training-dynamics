import MMNNTrain.InitializationPostKickStrictReferenceHilbertDeterminantHighShell
import MMNNTrain.InitializationTargetProjectionDirectTaylorHighShellFiveTailProbability

/-!
The synchronized high-shell probability ledger with its projected-high charge
instantiated by the existing trigonometric-five row-Gram tail.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- The trigonometric-five residual-shell tail, full-entry charge, and source
tail charges give the centered-energy synchronized high-shell probability.
The projected-high failure is generated internally from the row-Gram tail. -/
theorem measureReal_initializationPostKickStrictReferenceHilbertDeterminantHighShellGoodEvent_lower_of_centeredTargetEnergy_of_trigonometricFiveTail
    (target : RealTrigPolynomial) (m s M N : ℕ) (k : Fin (2 + m))
    (B A W H strictTau expansion fullRadius complementRadius : ℝ)
    (delta sourceTau amplitudeCap residualFloor rowDetThreshold sigma rowTail eta tau epsilon rho : ℝ)
    (henergy : 0 < target.centeredTargetL2Energy) (hN : 0 < N)
    (hfullRadius : 0 < fullRadius)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hdelta : 0 ≤ delta) (hdelta_lt_one : delta < 1)
    (hdelta_pos : 0 < delta) (hsourceTau : 0 < sourceTau)
    (hdelta_rank : 2 / (9 * ((1 + s : ℕ) : ℝ) + 2) ≤ delta)
    (heta : 0 ≤ eta) (htau : 0 ≤ tau) (hepsilon : 0 ≤ epsilon)
    (hsigma : 0 < sigma) (hsigma_lower : sigma ^ 2 ≤ rowDetThreshold / 1875)
    (hamplitudeCap : 0 ≤ amplitudeCap)
    (hbudget : target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 *
      (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
          (2 + m) delta eta +
        initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
          (2 + m) (1 + s) N tau) ≤ rho)
    (hrowTail :
      ((initializationProbabilitySpace (2 + m) (1 + s) :
        Measure (InitializationCoordinate (2 + m) (1 + s) → ℝ)).map
        (nonAmplitudeEnvironmentTuple (2 + m) (1 + s))).real
        (sourceTrigonometricFiveOutputAnalysisRowGramDetEvent (n := 2 + m) (r := 1 + s)
          rowDetThreshold)ᶜ ≤ rowTail)
    {entryFailure fullFailure complementFailure : ℝ}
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
    1 - (fullEntryGaussianFailureBudget (2 + m) (1 + s) B A W H + rowTail +
      ((ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
        ENNReal.ofReal (2 * residualFloor)) ^ 5).toReal +
      ∑ _k : Fin (2 + m), 2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ))) +
      fullFailure + complementFailure +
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
            ((1 + delta + sourceTau) * (Real.sqrt ((2 + m : ℕ) : ℝ) * amplitudeCap))
            (Real.sqrt ((2 + m : ℕ) : ℝ) * amplitudeCap) residualFloor
            ((initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
              target (2 + m) (1 + s)).det / 2 -
              finiteTwoDeterminantEntrywiseLoss
                (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
                  target (2 + m) (1 + s)) (epsilon + rho))) := by
  have hhigh := fullEntryDirectTaylorHighShell_prob_lower_of_trigonometricFiveTail
    target B A W H rowDetThreshold delta sourceTau amplitudeCap residualFloor sigma rowTail
    hB hA hW hH (by omega : 2 + m ≠ 0) hdelta_pos hsourceTau hsigma hsigma_lower
    hamplitudeCap hrowTail
  simpa only [Nat.cast_add, Nat.cast_one] using
    measureReal_initializationPostKickStrictReferenceHilbertDeterminantHighShellGoodEvent_lower_of_centeredTargetEnergy_of_fullEntryCharge
      target m s M N k B A W H strictTau expansion fullRadius complementRadius delta sourceTau
      ((1 + delta + sourceTau) * (Real.sqrt ((2 + m : ℕ) : ℝ) * amplitudeCap))
      (Real.sqrt ((2 + m : ℕ) : ℝ) * amplitudeCap) residualFloor henergy hN hfullRadius hB hA hW hH
      hdelta hdelta_lt_one hdelta_rank heta htau hepsilon hbudget hhigh hentry hfull hcomplement

end RealTrigPolynomial

end

end MMNNTrain
