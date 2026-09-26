import MMNNTrain.InitializationFrozenHiddenTaylorChordJetExactScoreSmallTail
import MMNNTrain.InitializationCompactifiedHiddenKickBridge
import MMNNTrain.InitializationFirstKickScoreAmplitudePolynomialIntegrability

/-!
# Exact first-kick lower bound

This paper-facing estimate concerns the *kick displacement* itself, before
adding it to the initialized hidden curve.  The frozen hidden-Taylor chart
argument gives the rank-dimensional Gaussian charge for the exact
compactified score; the pointwise simultaneous-step identity then transfers
that lower bound to the literal kick on every compactified chord.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The exact first-kick displacement has uniformly large compactified-chord
energy except for the shared-event complement and the two rank-dimensional
Gaussian charges.  The displacement is the actual simultaneous update minus
its initialization, so there is no initial-chord subtraction loss. -/
def initializationExactFirstKickUniformDisplacementEnergyLowerEvent
    (n r : ℕ) (target : RealTrigPolynomial) (expansion lower : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  {z | ∀ p : CompactifiedChordEndpoint,
    lower ≤ ∑ i,
      (initialHiddenKickDisplacementDividedDifference z target.eval expansion
        p.1.1 p.1.2 i) ^ 2}

/-- Rank-dimensional exact-score anti-concentration implies the paper-scale
uniform lower bound for the literal first-kick displacement.  Only the
shared energy/calibration, mesh, and score-radius hypotheses needed by that
Gaussian tail are exposed; unit inner-frequency support is already an
almost-sure initialization event. -/
theorem measure_exactFirstKickUniformDisplacementEnergyLowerEvent_compl_le
    {n r M N : ℕ} (target : RealTrigPolynomial)
    {energyFloor amplitudeCap residualCap B A W H L K chartBound margin
      scoreTailRadius expansion u : ℝ}
    (hn : 0 < n) (hr : 0 < r) (hN : 0 < N)
    (hrank : 2 * (M + 3) < r)
    (hK : 0 < K) (hL : 1 ≤ L)
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hfloor : 0 < energyFloor) (hresidual : 0 ≤ residualCap)
    (hcalibration : 10 * residualCap ^ 2 ≤ 3 * K)
    (hthreshold : 9 * Real.sqrt (6 * K) ≤ chartBound)
    (hmesh : chartBound * (4 / N) ≤
      Real.sqrt (energyFloor / 100) - margin)
    (hscoreTailRadius : scoreTailRadius < margin - Real.sqrt (r : ℝ) *
      initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
        n r M A L W H (B + target.coefficientSum) 1)
    (hu : 0 ≤ u) (hscoreRadius : u ≤ scoreTailRadius) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
        (initializationExactFirstKickUniformDisplacementEnergyLowerEvent
          n r target expansion
            ((Real.sqrt (r : ℝ) * |expansion| * u) ^ 2))ᶜ ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))
          (initializationFrozenChordJetSharedTotalAmplitudeEnergyEvent
            n r M target energyFloor amplitudeCap residualCap B A W H L)ᶜ +
        (ENNReal.ofReal (Real.exp (-(r : ℝ))) +
          ((N + 1) ^ 2 : ℕ) * ENNReal.ofReal (Real.exp (-(r : ℝ) / 32))) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) :=
    initializationProbabilitySpace n r
  let shared := initializationFrozenChordJetSharedTotalAmplitudeEnergyEvent
    n r M target energyFloor amplitudeCap residualCap B A W H L
  let scoreSmall := compactifiedExactScoreEndpointSmallEvent
    (n := n) (r := r) target scoreTailRadius
  let freq := allInnerFrequencyUnitEvent n r
  have htail := measure_compactifiedExactScoreEndpointSmallEvent_le_chordJetRankTail
    (N := N) (M := M) (target := target) (energyFloor := energyFloor)
    (amplitudeCap := amplitudeCap) (residualCap := residualCap)
    (B := B) (A := A) (W := W) (H := H) (L := L) (K := K)
    (chartBound := chartBound) (margin := margin) (scoreRadius := scoreTailRadius)
    hn hr hN hrank hK hL hcenter hB hA hW hH hfloor hresidual
    hcalibration hthreshold hmesh hscoreTailRadius
  have hfreqBad : μ freqᶜ = 0 := by
    exact ae_iff.mp (ae_mem_allInnerFrequencyUnitEvent n r)
  have hgood : freq ∩ scoreSmallᶜ ⊆
      initializationExactFirstKickUniformDisplacementEnergyLowerEvent
        n r target expansion ((Real.sqrt (r : ℝ) * |expansion| * u) ^ 2) := by
    intro z hz p
    rcases hz with ⟨hzFreq, hzNotSmall⟩
    have hfrequency : ∀ j, |(decodeInitialization z).1.innerFrequency j| ≤ 1 :=
      decodeInitialization_innerFrequency_abs_le_one_of_mem_allInnerFrequencyUnitEvent
        z hzFreq
    let e := nonAmplitudeEnvironmentTuple n r z
    let a := initializationOutputAmplitudeVector n r z
    let fixed := (decodeInitialization z).1
    let S : ℝ := ∑ i,
      (initialHiddenKickCompactifiedChordScore e target.eval a fixed
        p.1.1 p.1.2 i) ^ 2
    have hnot : ¬ ‖initialHiddenKickCompactifiedChordScoreEuclideanVector
        e target.eval a fixed p.1.1 p.1.2‖ ≤ scoreTailRadius := by
      intro hs
      exact hzNotSmall ⟨p, hs⟩
    have hrootStrict : scoreTailRadius < Real.sqrt S := by
      rw [← norm_initialHiddenKickCompactifiedChordScoreEuclideanVector]
      exact lt_of_not_ge hnot
    have hroot : u ≤ Real.sqrt S := le_trans hscoreRadius hrootStrict.le
    have hSNonneg : 0 ≤ S := by
      dsimp only [S]
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hscoreSq : u ^ 2 ≤ S := by
      have hsq := (sq_le_sq₀ hu (Real.sqrt_nonneg S)).2 hroot
      rw [Real.sq_sqrt hSNonneg] at hsq
      exact hsq
    have hdisp (i : Fin r) :
        initialHiddenKickDisplacementDividedDifference z target.eval expansion
            p.1.1 p.1.2 i =
          -Real.sqrt (r : ℝ) * expansion *
            initialHiddenKickCompactifiedChordScore e target.eval a fixed
              p.1.1 p.1.2 i := by
      simpa only [e, a, fixed] using
        initialHiddenKickDisplacementDividedDifference_eq_compactifiedChordScore
          z target.continuous_eval hn.ne' expansion p.1.1 p.1.2 hfrequency i
    have hsqrt : (Real.sqrt (r : ℝ)) ^ 2 = (r : ℝ) :=
      Real.sq_sqrt (Nat.cast_nonneg r)
    have hscale : (-Real.sqrt (r : ℝ) * expansion) ^ 2 =
        (r : ℝ) * expansion ^ 2 := by
      calc
        (-Real.sqrt (r : ℝ) * expansion) ^ 2 =
            (Real.sqrt (r : ℝ)) ^ 2 * expansion ^ 2 := by ring
        _ = (r : ℝ) * expansion ^ 2 := by rw [hsqrt]
    have hdispEnergy :
        (∑ i, (initialHiddenKickDisplacementDividedDifference z target.eval
          expansion p.1.1 p.1.2 i) ^ 2) = (r : ℝ) * expansion ^ 2 * S := by
      calc
        _ = ∑ i, ((-Real.sqrt (r : ℝ) * expansion) ^ 2 *
            (initialHiddenKickCompactifiedChordScore e target.eval a fixed
              p.1.1 p.1.2 i) ^ 2) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [hdisp i]
          ring
        _ = (-Real.sqrt (r : ℝ) * expansion) ^ 2 * S := by
          rw [Finset.mul_sum]
        _ = (r : ℝ) * expansion ^ 2 * S := by rw [hscale]
    have hfloorCompare :
        (Real.sqrt (r : ℝ) * |expansion| * u) ^ 2 ≤
          (r : ℝ) * expansion ^ 2 * S := by
      calc
        _ = (r : ℝ) * expansion ^ 2 * u ^ 2 := by
          calc
            _ = (Real.sqrt (r : ℝ)) ^ 2 * |expansion| ^ 2 * u ^ 2 := by ring
            _ = (r : ℝ) * expansion ^ 2 * u ^ 2 := by
              rw [hsqrt, sq_abs]
        _ ≤ (r : ℝ) * expansion ^ 2 * S :=
          mul_le_mul_of_nonneg_left hscoreSq (by positivity)
    exact hfloorCompare.trans hdispEnergy.symm.le
  have hcompl :
      (initializationExactFirstKickUniformDisplacementEnergyLowerEvent
        n r target expansion ((Real.sqrt (r : ℝ) * |expansion| * u) ^ 2))ᶜ ⊆
      freqᶜ ∪ scoreSmall := by
    intro z hz
    by_cases hzFreq : z ∈ freq
    · by_cases hzSmall : z ∈ scoreSmall
      · exact Or.inr hzSmall
      · exact False.elim (hz (hgood ⟨hzFreq, hzSmall⟩))
    · exact Or.inl hzFreq
  calc
    μ (initializationExactFirstKickUniformDisplacementEnergyLowerEvent
        n r target expansion ((Real.sqrt (r : ℝ) * |expansion| * u) ^ 2))ᶜ ≤
        μ (freqᶜ ∪ scoreSmall) :=
      measure_mono hcompl
    _ ≤ μ freqᶜ + μ scoreSmall :=
      measure_union_le _ _
    _ ≤ μ sharedᶜ +
        (ENNReal.ofReal (Real.exp (-(r : ℝ))) +
          ((N + 1) ^ 2 : ℕ) * ENNReal.ofReal (Real.exp (-(r : ℝ) / 32))) := by
      have hsum := add_le_add hfreqBad.le htail
      simpa [μ, shared, scoreSmall, hfreqBad] using hsum

#print axioms measure_exactFirstKickUniformDisplacementEnergyLowerEvent_compl_le

/-- The literal divided-difference kick is a degree-two polynomial in the
initialized output amplitudes.  This is the exact compactified-chord
specialization of the simultaneous-update identity and the score expansion;
it does not freeze the residual or discard its amplitude dependence. -/
theorem initialHiddenKickDisplacementDividedDifference_eq_amplitudePolynomial
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ)
    (target : RealTrigPolynomial) (hn : n ≠ 0) (expansion x y : ℝ)
    (hfrequency : ∀ j, |(decodeInitialization z).1.innerFrequency j| ≤ 1)
    (i : Fin r) :
    initialHiddenKickDisplacementDividedDifference z target.eval expansion x y i =
      -Real.sqrt (r : ℝ) * expansion *
        ((∑ l, initializationOutputAmplitudeVector n r z l *
          initialHiddenKickScoreLinearCoefficient (nonAmplitudeEnvironmentTuple n r z)
            target.eval (innerKernelCompactifiedChord (decodeInitialization z).1 x y) i l) +
        ∑ k, ∑ l, initializationOutputAmplitudeVector n r z k *
          initializationOutputAmplitudeVector n r z l *
          initialHiddenKickScoreQuadraticCoefficient
            (nonAmplitudeEnvironmentTuple n r z)
            (innerKernelCompactifiedChord (decodeInitialization z).1 x y) i k l) := by
  let e := nonAmplitudeEnvironmentTuple n r z
  let a := initializationOutputAmplitudeVector n r z
  let fixed := (decodeInitialization z).1
  have hpoly := initialHiddenKickScore_eq_amplitude_linear_add_quadratic_of_continuous
    e target.eval a (innerKernelCompactifiedChord fixed x y) i target.continuous_eval
    (continuous_innerKernelCompactifiedChord_right fixed x y)
  have hkick := initialHiddenKickDisplacementDividedDifference_eq_compactifiedChordScore
    z target.continuous_eval hn expansion x y hfrequency i
  simpa only [e, a, fixed, initialHiddenKickCompactifiedChordScore] using
    hkick.trans (congrArg (fun q : ℝ ↦ -Real.sqrt (r : ℝ) * expansion * q) hpoly)

#print axioms initialHiddenKickDisplacementDividedDifference_eq_amplitudePolynomial

end

end MMNNTrain
