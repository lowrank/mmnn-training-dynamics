import MMNNTrain.InitializationDirectTaylorH10ActualCovarianceHighShellStoppedBallPL

/-!
The residual-shell-first probability ledger for the direct-Taylor `H^10`
actual-covariance route.

The projected-high shell contains full entry already.  Starting the finite
union bound from that shell avoids converting its lower probability into a
complement probability, so no Borel assertion for the old spectral selector
is needed.  The three remaining tail charges are exactly the high-source,
strict-complement, and target-Gram failures.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- A lower projected-high shell probability and the three covariance-tail
charges give the direct-Taylor common event without assuming measurability of
the old projected-high shell. -/
theorem measureReal_initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent_lower_of_shell
    (target : RealTrigPolynomial) {n r M : ℕ}
    (B A W H strictTau covarianceHighRadius covarianceComplementRadius d : ℝ)
    (delta sourceTau projectionHighRadius amplitudeRadius residualFloor : ℝ)
    {residualFailure highFailure complementFailure determinantFailure : ℝ}
    (hresidual : 1 - residualFailure ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (fullEntryDirectTaylorHighResidualShellEvent target B A W H delta sourceTau
          projectionHighRadius amplitudeRadius residualFloor))
    (hhigh :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationDirectTaylorH10StrictHighSourceTailEvent n r M strictTau
          covarianceHighRadius) ≤ highFailure)
    (hcomplement :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationDirectTaylorH10StrictComplementSourceTailEvent n r M strictTau
          covarianceComplementRadius) ≤ complementFailure)
    (hdeterminant :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationOuterFeatureMatrixFiberTargetBasisTestReferenceDetLowerEvent
          target n r d)ᶜ ≤ determinantFailure) :
    1 - (residualFailure + highFailure + complementFailure + determinantFailure) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent target n r M
          B A W H strictTau covarianceHighRadius covarianceComplementRadius d delta sourceTau
            projectionHighRadius amplitudeRadius residualFloor) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let shell := fullEntryDirectTaylorHighResidualShellEvent (n := n) (r := r) target B A W H delta sourceTau
    projectionHighRadius amplitudeRadius residualFloor
  let highTail := initializationDirectTaylorH10StrictHighSourceTailEvent n r M strictTau
    covarianceHighRadius
  let complementTail := initializationDirectTaylorH10StrictComplementSourceTailEvent
    n r M strictTau covarianceComplementRadius
  let determinant := initializationOuterFeatureMatrixFiberTargetBasisTestReferenceDetLowerEvent
    target n r d
  have hfirst : 1 - (residualFailure + highFailure) ≤ μ.real (shell ∩ highTailᶜ) := by
    have h := measureReal_inter_compl_lower_of_measure_le μ shell highTail
      (a := 1 - residualFailure) (b := highFailure)
      (by simpa only [μ, shell] using hresidual)
      (by simpa only [μ, highTail] using hhigh)
    calc
      1 - (residualFailure + highFailure) = (1 - residualFailure) - highFailure := by ring
      _ ≤ μ.real (shell ∩ highTailᶜ) := h
  have hsecond : 1 - (residualFailure + highFailure + complementFailure) ≤
      μ.real ((shell ∩ highTailᶜ) ∩ complementTailᶜ) := by
    have h := measureReal_inter_compl_lower_of_measure_le μ (shell ∩ highTailᶜ) complementTail
      (a := 1 - (residualFailure + highFailure)) (b := complementFailure)
      hfirst (by simpa only [μ, complementTail] using hcomplement)
    calc
      1 - (residualFailure + highFailure + complementFailure) =
          (1 - (residualFailure + highFailure)) - complementFailure := by ring
      _ ≤ μ.real ((shell ∩ highTailᶜ) ∩ complementTailᶜ) := h
  have hthird : 1 - (residualFailure + highFailure + complementFailure + determinantFailure) ≤
      μ.real (((shell ∩ highTailᶜ) ∩ complementTailᶜ) ∩ determinant) := by
    have h := measureReal_inter_compl_lower_of_measure_le μ
      ((shell ∩ highTailᶜ) ∩ complementTailᶜ) determinantᶜ hsecond
      (by simpa only [μ, determinant] using hdeterminant)
    calc
      1 - (residualFailure + highFailure + complementFailure + determinantFailure) =
          (1 - (residualFailure + highFailure + complementFailure)) - determinantFailure := by ring
      _ ≤ μ.real (((shell ∩ highTailᶜ) ∩ complementTailᶜ) ∩ determinant) := by
        simpa only [compl_compl] using h
  calc
    1 - (residualFailure + highFailure + complementFailure + determinantFailure) ≤
        μ.real (((shell ∩ highTailᶜ) ∩ complementTailᶜ) ∩ determinant) := hthird
    _ ≤ μ.real (initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent target n r M
        B A W H strictTau covarianceHighRadius covarianceComplementRadius d delta sourceTau
          projectionHighRadius amplitudeRadius residualFloor) := by
      apply measureReal_mono _ (measure_ne_top _ _)
      rintro z ⟨⟨⟨hshell, hhighTail⟩, hcomplementTail⟩, hdet⟩
      refine ⟨?_, hshell⟩
      exact ⟨⟨⟨hshell.1, hhighTail⟩, hcomplementTail⟩, hdet⟩
    _ = (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent target n r M
          B A W H strictTau covarianceHighRadius covarianceComplementRadius d delta sourceTau
            projectionHighRadius amplitudeRadius residualFloor) := by
      rfl

end RealTrigPolynomial

end

end MMNNTrain
