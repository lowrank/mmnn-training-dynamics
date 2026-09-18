import MMNNTrain.InitializationStandardizedAmplitudeEnergyShell
import MMNNTrain.InitializationTargetProjectionDirectTaylorHighShellBridge
import MMNNTrain.InitializationTrigonometricFiveCovarianceFullEntryShell
import MMNNTrain.MeasureRealIntersectionTailLowerBound

/-!
The projected-high shell has a genuine upper-tail construction: full entry
controls its direct-Taylor operator, and the standard amplitude energy shell
then controls the realized high output.  This avoids misusing the separate
fifth-margin small-ball estimate as a likely event.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- A lower-shell probability and the standard amplitude energy tail give a
lower probability for the deterministic projected-high shell. -/
theorem fullEntryDirectTaylorHighShell_prob_lower_of_lowerShell_and_amplitude
    (target : RealTrigPolynomial) {n r : ℕ}
    (B A W H delta tau amplitudeCap residualFloor : ℝ)
    (hH : 0 ≤ H) (hW : 0 ≤ W) (hn : n ≠ 0) (hdelta : 0 < delta) (htau : 0 < tau)
    {failure : ℝ}
    (hlower : 1 - failure ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationFullEntryResidualL2LowerShellEvent target B A W H residualFloor))
    (hamplitudeCap : 0 ≤ amplitudeCap) :
    1 - (failure + ∑ _k : Fin n, 2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ)))) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (fullEntryDirectTaylorHighResidualShellEvent target B A W H delta tau
          ((1 + delta + tau) * (Real.sqrt (n : ℝ) * amplitudeCap))
          (Real.sqrt (n : ℝ) * amplitudeCap) residualFloor) := by
  have htail :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationStandardizedOutputAmplitudeEnergyShellEvent n r amplitudeCap)ᶜ ≤
        ∑ _k : Fin n, 2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ))) :=
    initialization_standardizedOutputAmplitudeEnergyShell_compl_measure_le n r hn hamplitudeCap
  have hinter := measureReal_inter_compl_lower_of_measure_le
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
    (initializationFullEntryResidualL2LowerShellEvent target B A W H residualFloor)
    (initializationStandardizedOutputAmplitudeEnergyShellEvent n r amplitudeCap)ᶜ hlower htail
  have hinter' :
      1 - failure - ∑ _k : Fin n, 2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ))) ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          (initializationFullEntryResidualL2LowerShellEvent target B A W H residualFloor ∩
            initializationStandardizedOutputAmplitudeEnergyShellEvent n r amplitudeCap) := by
    simpa only [compl_compl] using hinter
  calc
    1 - (failure + ∑ _k : Fin n, 2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ)))) =
        1 - failure - ∑ _k : Fin n, 2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ))) := by
      ring
    _ ≤ (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationFullEntryResidualL2LowerShellEvent target B A W H residualFloor ∩
          initializationStandardizedOutputAmplitudeEnergyShellEvent n r amplitudeCap) := hinter'
    _ ≤ (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (fullEntryDirectTaylorHighResidualShellEvent target B A W H delta tau
          ((1 + delta + tau) * (Real.sqrt (n : ℝ) * amplitudeCap))
          (Real.sqrt (n : ℝ) * amplitudeCap) residualFloor) := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro z hz
      exact target.fullEntryDirectTaylorHighResidualShellEvent_of_amplitude_and_lowerResidual
        B A W H delta tau (Real.sqrt (n : ℝ) * amplitudeCap) residualFloor
        hH hW hn hdelta htau z hz.1.1 hz.2 hz.1.2

/-- The upper projected shell can retain the amplitude-energy event that
constructed it.  This stronger ledger is needed when the later stopped-ball
transport uses the sharp affine residual ceiling, rather than discarding the
energy information after constructing the high shell. -/
theorem fullEntryDirectTaylorHighShell_inter_amplitude_prob_lower_of_lowerShell_and_amplitude
    (target : RealTrigPolynomial) {n r : ℕ}
    (B A W H delta tau amplitudeCap residualFloor : ℝ)
    (hH : 0 ≤ H) (hW : 0 ≤ W) (hn : n ≠ 0) (hdelta : 0 < delta) (htau : 0 < tau)
    {failure : ℝ}
    (hlower : 1 - failure ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationFullEntryResidualL2LowerShellEvent target B A W H residualFloor))
    (hamplitudeCap : 0 ≤ amplitudeCap) :
    1 - (failure + ∑ _k : Fin n, 2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ)))) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (fullEntryDirectTaylorHighResidualShellEvent target B A W H delta tau
          ((1 + delta + tau) * (Real.sqrt (n : ℝ) * amplitudeCap))
          (Real.sqrt (n : ℝ) * amplitudeCap) residualFloor ∩
          initializationStandardizedOutputAmplitudeEnergyShellEvent n r amplitudeCap) := by
  have htail :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationStandardizedOutputAmplitudeEnergyShellEvent n r amplitudeCap)ᶜ ≤
        ∑ _k : Fin n, 2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ))) :=
    initialization_standardizedOutputAmplitudeEnergyShell_compl_measure_le n r hn hamplitudeCap
  have hinter := measureReal_inter_compl_lower_of_measure_le
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
    (initializationFullEntryResidualL2LowerShellEvent target B A W H residualFloor)
    (initializationStandardizedOutputAmplitudeEnergyShellEvent n r amplitudeCap)ᶜ hlower htail
  have hinter' :
      1 - failure - ∑ _k : Fin n, 2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ))) ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          (initializationFullEntryResidualL2LowerShellEvent target B A W H residualFloor ∩
            initializationStandardizedOutputAmplitudeEnergyShellEvent n r amplitudeCap) := by
    simpa only [compl_compl] using hinter
  calc
    1 - (failure + ∑ _k : Fin n, 2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ)))) =
        1 - failure - ∑ _k : Fin n, 2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ))) := by
      ring
    _ ≤ (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationFullEntryResidualL2LowerShellEvent target B A W H residualFloor ∩
          initializationStandardizedOutputAmplitudeEnergyShellEvent n r amplitudeCap) := hinter'
    _ ≤ (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (fullEntryDirectTaylorHighResidualShellEvent target B A W H delta tau
          ((1 + delta + tau) * (Real.sqrt (n : ℝ) * amplitudeCap))
          (Real.sqrt (n : ℝ) * amplitudeCap) residualFloor ∩
          initializationStandardizedOutputAmplitudeEnergyShellEvent n r amplitudeCap) := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro z hz
      exact ⟨target.fullEntryDirectTaylorHighResidualShellEvent_of_amplitude_and_lowerResidual
        B A W H delta tau (Real.sqrt (n : ℝ) * amplitudeCap) residualFloor
        hH hW hn hdelta htau z hz.1.1 hz.2 hz.1.2, hz.2⟩

/-- The existing trigonometric lower-residual ledger therefore gives a
concrete probability bound for the projected-high shell. -/
theorem fullEntryDirectTaylorHighShell_prob_lower_of_trigonometricFiveRowGram
    (target : RealTrigPolynomial) {n r : ℕ}
    (B A W H rowDetThreshold delta tau amplitudeCap residualFloor sigma : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hn : n ≠ 0) (hdelta : 0 < delta) (htau : 0 < tau)
    (hsigma : 0 < sigma) (hsigma_lower : sigma ^ 2 ≤ rowDetThreshold / 1875)
    (hamplitudeCap : 0 ≤ amplitudeCap) :
    1 - (fullEntryGaussianFailureBudget n r B A W H +
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r)
        (sourceTrigonometricFiveOutputAnalysisRowGramDetEvent (n := n) (r := r)
          rowDetThreshold)ᶜ +
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
          ENNReal.ofReal (2 * residualFloor)) ^ 5).toReal +
      ∑ _k : Fin n, 2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ)))) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (fullEntryDirectTaylorHighResidualShellEvent target B A W H delta tau
          ((1 + delta + tau) * (Real.sqrt (n : ℝ) * amplitudeCap))
          (Real.sqrt (n : ℝ) * amplitudeCap) residualFloor) := by
  apply target.fullEntryDirectTaylorHighShell_prob_lower_of_lowerShell_and_amplitude
    B A W H delta tau amplitudeCap residualFloor hH hW hn hdelta htau
    (hamplitudeCap := hamplitudeCap)
  exact target.
    initialization_fullEntryResidualL2LowerShellEvent_measure_lower_of_trigonometricFiveRowGramDetEvent
      B A W H rowDetThreshold hB hA hW hH hn hsigma hsigma_lower

/-- The trigonometric five-row lower-residual ledger also retains the
standard amplitude-energy event, so it can feed the sharp residual ceiling
without an additional union bound. -/
theorem fullEntryDirectTaylorHighShell_inter_amplitude_prob_lower_of_trigonometricFiveRowGram
    (target : RealTrigPolynomial) {n r : ℕ}
    (B A W H rowDetThreshold delta tau amplitudeCap residualFloor sigma : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hn : n ≠ 0) (hdelta : 0 < delta) (htau : 0 < tau)
    (hsigma : 0 < sigma) (hsigma_lower : sigma ^ 2 ≤ rowDetThreshold / 1875)
    (hamplitudeCap : 0 ≤ amplitudeCap) :
    1 - (fullEntryGaussianFailureBudget n r B A W H +
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r)
        (sourceTrigonometricFiveOutputAnalysisRowGramDetEvent (n := n) (r := r)
          rowDetThreshold)ᶜ +
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
          ENNReal.ofReal (2 * residualFloor)) ^ 5).toReal +
      ∑ _k : Fin n, 2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ)))) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (fullEntryDirectTaylorHighResidualShellEvent target B A W H delta tau
          ((1 + delta + tau) * (Real.sqrt (n : ℝ) * amplitudeCap))
          (Real.sqrt (n : ℝ) * amplitudeCap) residualFloor ∩
          initializationStandardizedOutputAmplitudeEnergyShellEvent n r amplitudeCap) := by
  apply target.fullEntryDirectTaylorHighShell_inter_amplitude_prob_lower_of_lowerShell_and_amplitude
    B A W H delta tau amplitudeCap residualFloor hH hW hn hdelta htau
    (hamplitudeCap := hamplitudeCap)
  exact target.
    initialization_fullEntryResidualL2LowerShellEvent_measure_lower_of_trigonometricFiveRowGramDetEvent
      B A W H rowDetThreshold hB hA hW hH hn hsigma hsigma_lower

end RealTrigPolynomial

end

end MMNNTrain
