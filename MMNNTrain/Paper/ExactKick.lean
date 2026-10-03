import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetExactScoreSmallTail
import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetPaperKickSlackExactScoreTail
import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedHiddenKickBridge
import MMNNTrain.Initialization.EntryKick.Fields.InitializationFirstKickScoreAmplitudePolynomialIntegrability
import MMNNTrain.Initialization.Fields.Score.InitializationActualScoreGaussianPolynomialBridge
import MMNNTrain.Initialization.Fields.Score.InitializationActualScoreProjectedRowSpectralSchedule
import MMNNTrain.Initialization.ProbabilityBounds.InitializationAnchoredGaussianFieldFixedPoint
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSynthesisBounds
import MMNNTrain.Initialization.ProbabilityBounds.InitializationSignedQuadraticMatrixGaussianTail
import MMNNTrain.Initialization.Fields.ChordJets.InitializationChordJetDiskScoreRadiusAlignment
import MMNNTrain.Model.Operators.InnerKernelRegularity

/-!
## Mathematical correspondence

Role: Supporting estimates, not a claim of standalone full-lemma closure.
Mathematical content: Proves the literal simultaneous-kick identities and projected
linear-plus-quadratic Gaussian tail estimates under explicit row and environment hypotheses.
Lean entry: `measureReal_exactScoreProjected_abs_gt_le_of_rowCovariance_rowFourth`.
Manuscript references (secondary): `lem: exact kick lower`, `lem: exact kick upper`.
A supporting module is not by itself a proof of the full referenced paper statement.
-/

/-!
# Exact first-kick lower and upper estimates

This module owns proof steps for the tightly related first-update labels
`lem: exact kick lower` and `lem: exact kick upper`.  Its local results cover
the literal simultaneous-update displacement, its linear-plus-quadratic
Gaussian decomposition, and fixed-section tail estimates.  The lower-bound
theorem uses the frozen hidden-Taylor chart charge and transfers it to every
compactified chord.  The chart-uniform upper bound and the complete scheduled
renewal event remain open; the conditional sublemmas below are not the
finished paper estimates.  The distinct old--new covariance statement
`lem: deterministic tube renewal` does not live in this file and still needs
its own paper-facing owner.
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

/-- An unconditional small-tail bound for the compactified score transfers to
the corresponding first-kick divided-difference energy event. -/
theorem measure_exactFirstKickUniformDisplacementEnergyLowerEvent_compl_le_of_scoreTail
    {n r : ℕ} (target : RealTrigPolynomial) (expansion u scoreRadius : ℝ)
    (failure : ℝ≥0∞) (hn : n ≠ 0) (hu : 0 ≤ u)
    (hscoreRadius : u ≤ scoreRadius)
    (htail : (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
      (compactifiedExactScoreEndpointSmallEvent target scoreRadius) ≤ failure) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
        (initializationExactFirstKickUniformDisplacementEnergyLowerEvent
          n r target expansion ((Real.sqrt (r : ℝ) * |expansion| * u) ^ 2))ᶜ ≤ failure := by
  let μ : Measure (InitializationCoordinate n r → ℝ) :=
    initializationProbabilitySpace n r
  let scoreSmall := compactifiedExactScoreEndpointSmallEvent
    (n := n) (r := r) target scoreRadius
  let freq := allInnerFrequencyUnitEvent n r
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
        e target.eval a fixed p.1.1 p.1.2‖ ≤ scoreRadius := by
      intro hs
      exact hzNotSmall ⟨p, hs⟩
    have hrootStrict : scoreRadius < Real.sqrt S := by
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
          z target.continuous_eval hn expansion p.1.1 p.1.2 hfrequency i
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
        μ (freqᶜ ∪ scoreSmall) := measure_mono hcompl
    _ ≤ μ freqᶜ + μ scoreSmall := measure_union_le _ _
    _ ≤ failure := by
      rw [hfreqBad, zero_add]
      simpa only [μ, scoreSmall] using htail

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
  have htail := measure_compactifiedExactScoreEndpointSmallEvent_le_chordJetRankTail
    (N := N) (M := M) (target := target) (energyFloor := energyFloor)
    (amplitudeCap := amplitudeCap) (residualCap := residualCap)
    (B := B) (A := A) (W := W) (H := H) (L := L) (K := K)
    (chartBound := chartBound) (margin := margin) (scoreRadius := scoreTailRadius)
    hn hr hN hrank hK hL hcenter hB hA hW hH hfloor hresidual
    hcalibration hthreshold hmesh hscoreTailRadius
  exact measure_exactFirstKickUniformDisplacementEnergyLowerEvent_compl_le_of_scoreTail
    target expansion u scoreTailRadius
    ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationFrozenChordJetSharedTotalAmplitudeEnergyEvent
        n r M target energyFloor amplitudeCap residualCap B A W H L)ᶜ +
      (ENNReal.ofReal (Real.exp (-(r : ℝ))) +
        ((N + 1) ^ 2 : ℕ) * ENNReal.ofReal (Real.exp (-(r : ℝ) / 32))))
    hn.ne' hu hscoreRadius htail

#print axioms measure_exactFirstKickUniformDisplacementEnergyLowerEvent_compl_le

/-- The unconditional scheduled compactified-score tail gives the matching
inverse-log failure schedule for the literal first-kick divided differences. -/
theorem exists_pos_eventually_measure_exactFirstKickUniformDisplacementEnergyLowerEvent_compl_le
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) (target : RealTrigPolynomial)
    (expansion : ℝ) :
    ∃ N₀ : ℕ, ∃ deltaEnv : ℝ, 0 < N₀ ∧ 0 < deltaEnv ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        let r := logarithmicHiddenRank R n
        let u := logarithmicTailTolerance n (D + 4)
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ))
          (initializationExactFirstKickUniformDisplacementEnergyLowerEvent
            n r target expansion ((Real.sqrt (r : ℝ) * |expansion| * u) ^ 2))ᶜ ≤
          ENNReal.ofReal (9 * logarithmicTailTolerance n D) := by
  obtain ⟨N₀, deltaEnv, hN₀, hdeltaEnv, htail⟩ :=
    exists_eventually_compactifiedExactScoreEndpointSmallEvent_le_diskNineLogTail
      hR hD target
  refine ⟨N₀, deltaEnv, hN₀, hdeltaEnv, ?_⟩
  have hlarge : ∀ᶠ n : ℕ in Filter.atTop, 1 < n :=
    Filter.eventually_gt_atTop (1 : ℕ)
  have htarget : ∀ᶠ n : ℕ in Filter.atTop,
      (initializationProbabilitySpace n (logarithmicHiddenRank R n) :
        Measure (InitializationCoordinate n (logarithmicHiddenRank R n) → ℝ))
        (initializationExactFirstKickUniformDisplacementEnergyLowerEvent
          n (logarithmicHiddenRank R n) target expansion
            ((Real.sqrt (logarithmicHiddenRank R n : ℝ) * |expansion| *
              logarithmicTailTolerance n (D + 4)) ^ 2))ᶜ ≤
        ENNReal.ofReal (9 * logarithmicTailTolerance n D) := by
    filter_upwards [htail, hlarge] with n htail hn
    dsimp only at htail
    let r := logarithmicHiddenRank R n
    let u := logarithmicTailTolerance n (D + 4)
    have hn0 : 0 < n := by omega
    have hu : 0 ≤ u := (logarithmicTailTolerance_pos hn (D + 4)).le
    have hscoreTail :
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ))
          (compactifiedExactScoreEndpointSmallEvent target u) ≤
          ENNReal.ofReal (9 * logarithmicTailTolerance n D) := by
      simpa only [r, u] using htail
    exact measure_exactFirstKickUniformDisplacementEnergyLowerEvent_compl_le_of_scoreTail
      target expansion u u (ENNReal.ofReal (9 * logarithmicTailTolerance n D))
      (Nat.ne_of_gt hn0) hu le_rfl hscoreTail
  simpa only using htarget

#print axioms
  exists_pos_eventually_measure_exactFirstKickUniformDisplacementEnergyLowerEvent_compl_le

/-- The new paper-kick chord-score schedule transfers directly to the exact
first-kick divided differences at the selected TeX exponent
`K = D / 3 + 3 / 8`. This closes only the compactified-chord component of
`lem: exact kick lower`; the separate point-score branch remains independent. -/
theorem exists_pos_eventually_exactFirstKickChord_lower_paperScale
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) (target : RealTrigPolynomial)
    (expansion : ℝ) :
    ∃ N₀ : ℕ, ∃ deltaEnv : ℝ, 0 < N₀ ∧ 0 < deltaEnv ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        let r := logarithmicHiddenRank R n
        let u := logarithmicTailTolerance n (D / 3 + 3 / 8) / 40
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ))
          (initializationExactFirstKickUniformDisplacementEnergyLowerEvent
            n r target expansion ((Real.sqrt (r : ℝ) * |expansion| * u) ^ 2))ᶜ ≤
          ENNReal.ofReal (9 * logarithmicTailTolerance n D) := by
  obtain ⟨N₀, deltaEnv, hN₀, hdeltaEnv, htail⟩ :=
    exists_eventually_compactifiedExactScoreEndpointSmallEvent_le_paperKickSlackRadius
      hR hD target
  refine ⟨N₀, deltaEnv, hN₀, hdeltaEnv, ?_⟩
  filter_upwards [htail, Filter.eventually_gt_atTop (1 : ℕ)] with n htail hn
  dsimp only at htail ⊢
  let r := logarithmicHiddenRank R n
  let u := logarithmicTailTolerance n (D / 3 + 3 / 8) / 40
  have hn0 : n ≠ 0 := by omega
  have hu : 0 ≤ u :=
    div_nonneg (logarithmicTailTolerance_pos hn (D / 3 + 3 / 8)).le (by norm_num)
  have hscoreTail :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (compactifiedExactScoreEndpointSmallEvent target u) ≤
        ENNReal.ofReal (9 * logarithmicTailTolerance n D) := by
    simpa only [r, u] using htail
  exact measure_exactFirstKickUniformDisplacementEnergyLowerEvent_compl_le_of_scoreTail
    target expansion u u (ENNReal.ofReal (9 * logarithmicTailTolerance n D))
      hn0 hu le_rfl hscoreTail

#print axioms
  exists_pos_eventually_exactFirstKickChord_lower_paperScale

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

/-- The homogeneous directional fourth-moment condition on the initialized
outer rows, in the exact form used by the quadratic-score estimate. -/
def exactKickOuterRowFourthBound {n r : ℕ} (W : Fin n → Fin r → ℝ) : Prop :=
  ∀ u : Fin r → ℝ,
    (∑ k, (∑ i, u i * W k i) ^ 4) ≤
      2 * (n : ℝ) / (r : ℝ) ^ 2 * (∑ i, u i ^ 2) ^ 2

private theorem abs_exactScoreProjectedQuadraticCoefficientMatrix_le_rowProjection
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (v : ℝ → ℝ)
    (w : Fin r → ℝ) (hv : Continuous v) (hunit : ∀ y, |v y| ≤ 1)
    (k l : Fin n) :
    |exactScoreProjectedQuadraticCoefficientMatrix e v w k l| ≤
      |∑ i, w i * initialOuterWeightFromEnvironment e l i| := by
  let p := ∑ i, w i * initialOuterWeightFromEnvironment e l i
  have hinter (i : Fin r) : Integrable
      (fun y ↦ initialOuterFeatureFromEnvironment e k y *
        initialHiddenResponseFeature e l i y * v y) normalizedIntervalMeasure :=
    integrable_initialHiddenKickScoreQuadraticCoefficient_integrand e v i k l hv
  have hmatrixEntry :
      exactScoreProjectedQuadraticCoefficientMatrix e v w k l =
        ∑ i, w i * initialHiddenKickScoreQuadraticCoefficient e v i k l := by
    exact exactScoreProjectedQuadraticCoefficientMatrix_apply e v w k l
  have hsum : (∑ i, w i *
      ∫ y, initialOuterFeatureFromEnvironment e k y *
        initialHiddenResponseFeature e l i y * v y ∂normalizedIntervalMeasure) =
      ∫ y, ∑ i, w i * (initialOuterFeatureFromEnvironment e k y *
        initialHiddenResponseFeature e l i y * v y) ∂normalizedIntervalMeasure := by
    symm
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro i _
      rw [integral_const_mul]
    · intro i _
      exact (hinter i).const_mul (w i)
  have hfactor (y : ℝ) :
      (∑ i, w i * (initialOuterFeatureFromEnvironment e k y *
        initialHiddenResponseFeature e l i y * v y)) =
      initialOuterFeatureFromEnvironment e k y * p *
        Real.cos (initialOuterPhaseFromEnvironment e l y) * v y := by
    calc
      (∑ i, w i * (initialOuterFeatureFromEnvironment e k y *
          initialHiddenResponseFeature e l i y * v y)) =
          ∑ i, (initialOuterFeatureFromEnvironment e k y *
            Real.cos (initialOuterPhaseFromEnvironment e l y) * v y) *
              (w i * initialOuterWeightFromEnvironment e l i) := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [initialHiddenResponseFeature]
        ring
      _ = (initialOuterFeatureFromEnvironment e k y *
          Real.cos (initialOuterPhaseFromEnvironment e l y) * v y) * p := by
        dsimp [p]
        rw [Finset.mul_sum]
      _ = initialOuterFeatureFromEnvironment e k y * p *
          Real.cos (initialOuterPhaseFromEnvironment e l y) * v y := by ring
  have hpoint (y : ℝ) :
      |initialOuterFeatureFromEnvironment e k y * p *
          Real.cos (initialOuterPhaseFromEnvironment e l y) * v y| ≤ |p| := by
    rw [abs_mul, abs_mul, abs_mul]
    calc
      |initialOuterFeatureFromEnvironment e k y| * |p| *
          |Real.cos (initialOuterPhaseFromEnvironment e l y)| * |v y| ≤
        1 * |p| * 1 * 1 := by
          gcongr
          · unfold initialOuterFeatureFromEnvironment
            exact Real.abs_sin_le_one _
          · exact Real.abs_cos_le_one _
          · exact hunit y
      _ = |p| := by ring
  rw [hmatrixEntry]
  unfold initialHiddenKickScoreQuadraticCoefficient
  rw [hsum]
  rw [show (fun y ↦ ∑ i, w i * (initialOuterFeatureFromEnvironment e k y *
      initialHiddenResponseFeature e l i y * v y)) =
      fun y ↦ initialOuterFeatureFromEnvironment e k y * p *
        Real.cos (initialOuterPhaseFromEnvironment e l y) * v y by
    funext y
    exact hfactor y]
  apply abs_integral_normalizedIntervalMeasure_le_of_abs_le
  intro y
  exact hpoint y

/-- The literal projected linear coefficient has the row-projection envelope
forced by the initialized-residual bound and the unit section envelope. -/
private theorem abs_exactScoreProjectedLinearCoefficient_le_rowProjection
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (target v : ℝ → ℝ)
    (w : Fin r → ℝ) (htarget : Continuous target) (hv : Continuous v)
    (hunit : ∀ y, |v y| ≤ 1)
    {R : ℝ} (hR : 0 ≤ R) (hresidual : ∀ y, |initialResidualOffset e target y| ≤ R)
    (l : Fin n) :
    |∑ i, w i * initialHiddenKickScoreLinearCoefficient e target v i l| ≤
      R * |∑ i, w i * initialOuterWeightFromEnvironment e l i| := by
  let p := ∑ i, w i * initialOuterWeightFromEnvironment e l i
  have hinter (i : Fin r) : Integrable
      (fun y ↦ initialResidualOffset e target y * initialHiddenResponseFeature e l i y * v y)
      normalizedIntervalMeasure :=
    integrable_initialHiddenKickScoreLinearCoefficient_integrand e target v i l
      htarget hv
  have hsum : (∑ i, w i *
      ∫ y, initialResidualOffset e target y *
        initialHiddenResponseFeature e l i y * v y ∂normalizedIntervalMeasure) =
      ∫ y, ∑ i, w i * (initialResidualOffset e target y *
        initialHiddenResponseFeature e l i y * v y) ∂normalizedIntervalMeasure := by
    symm
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro i _
      rw [integral_const_mul]
    · intro i _
      exact (hinter i).const_mul (w i)
  have hfactor (y : ℝ) :
      (∑ i, w i * (initialResidualOffset e target y *
        initialHiddenResponseFeature e l i y * v y)) =
      initialResidualOffset e target y * p *
        Real.cos (initialOuterPhaseFromEnvironment e l y) * v y := by
    calc
      (∑ i, w i * (initialResidualOffset e target y *
          initialHiddenResponseFeature e l i y * v y)) =
          ∑ i, (initialResidualOffset e target y *
            Real.cos (initialOuterPhaseFromEnvironment e l y) * v y) *
              (w i * initialOuterWeightFromEnvironment e l i) := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [initialHiddenResponseFeature]
        ring
      _ = (initialResidualOffset e target y *
          Real.cos (initialOuterPhaseFromEnvironment e l y) * v y) * p := by
        dsimp [p]
        rw [Finset.mul_sum]
      _ = initialResidualOffset e target y * p *
          Real.cos (initialOuterPhaseFromEnvironment e l y) * v y := by ring
  have hpoint (y : ℝ) :
      |initialResidualOffset e target y * p *
          Real.cos (initialOuterPhaseFromEnvironment e l y) * v y| ≤ R * |p| := by
    rw [abs_mul, abs_mul, abs_mul]
    calc
      |initialResidualOffset e target y| * |p| *
          |Real.cos (initialOuterPhaseFromEnvironment e l y)| * |v y| ≤
        R * |p| * 1 * 1 := by
          gcongr
          · exact hresidual y
          · exact Real.abs_cos_le_one _
          · exact hunit y
      _ = R * |p| := by ring
  rw [show (∑ i, w i * initialHiddenKickScoreLinearCoefficient e target v i l) =
      ∫ y, ∑ i, w i * (initialResidualOffset e target y *
        initialHiddenResponseFeature e l i y * v y) ∂normalizedIntervalMeasure by
    simpa only [initialHiddenKickScoreLinearCoefficient] using hsum]
  rw [show (fun y ↦ ∑ i, w i * (initialResidualOffset e target y *
      initialHiddenResponseFeature e l i y * v y)) =
      fun y ↦ initialResidualOffset e target y * p *
        Real.cos (initialOuterPhaseFromEnvironment e l y) * v y by
    funext y
    exact hfactor y]
  apply abs_integral_normalizedIntervalMeasure_le_of_abs_le
  intro y
  exact hpoint y

/-- Row covariance gives the exact linear-chaos variance proxy bound for the
projected score, uniformly over every continuous unit-bounded source section. -/
theorem exactScoreProjectedLinearVarianceProxy_le_of_rowCovariance
    {n r : ℕ} (hn : 0 < n) (hr : 0 < r) (e : NonAmplitudeEnvironment n r)
    (target v : ℝ → ℝ) (w : Fin r → ℝ) (htarget : Continuous target)
    (hv : Continuous v)
    (hunit : ∀ y, |v y| ≤ 1) {R : ℝ} (hR : 0 ≤ R)
    (hresidual : ∀ y, |initialResidualOffset e target y| ≤ R)
    (hcov : paperOuterRowCovarianceBound
      (fun k i ↦ initialOuterWeightFromEnvironment e k i)) :
    (initializedAmplitudeLinearVarianceProxy n
      (fun l ↦ ∑ i, w i * initialHiddenKickScoreLinearCoefficient e target v i l) : ℝ) ≤
      2 * R ^ 2 / (9 * (r : ℝ)) * ∑ i, w i ^ 2 := by
  let coeff : Fin n → ℝ := fun l ↦
    ∑ i, w i * initialHiddenKickScoreLinearCoefficient e target v i l
  let projection : Fin n → ℝ := fun l ↦
    ∑ i, w i * initialOuterWeightFromEnvironment e l i
  have hcoeff (l : Fin n) : |coeff l| ≤ R * |projection l| := by
    simpa only [coeff, projection] using
      abs_exactScoreProjectedLinearCoefficient_le_rowProjection e target v w htarget hv hunit
        hR hresidual l
  have hsum : (∑ l, coeff l ^ 2) ≤
      R ^ 2 * (2 * (n : ℝ) / (3 * (r : ℝ)) * ∑ i, w i ^ 2) := by
    calc
      (∑ l, coeff l ^ 2) ≤ ∑ l, (R * |projection l|) ^ 2 := by
        apply Finset.sum_le_sum
        intro l _
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hcoeff l) 2
      _ = R ^ 2 * ∑ l, projection l ^ 2 := by
        simp_rw [mul_pow, sq_abs]
        rw [Finset.mul_sum]
      _ ≤ R ^ 2 * (2 * (n : ℝ) / (3 * (r : ℝ)) * ∑ i, w i ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg R)
        simpa only [projection] using hcov w
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast hn
  have hrReal : 0 < (r : ℝ) := by exact_mod_cast hr
  rw [show (initializedAmplitudeLinearVarianceProxy n coeff : ℝ) =
      (trainableVariance n : ℝ) * ∑ l, coeff l ^ 2 by
    exact coe_initializedAmplitudeLinearVarianceProxy n coeff]
  calc
    (trainableVariance n : ℝ) * ∑ l, coeff l ^ 2 ≤
        (trainableVariance n : ℝ) *
          (R ^ 2 * (2 * (n : ℝ) / (3 * (r : ℝ)) * ∑ i, w i ^ 2)) :=
      mul_le_mul_of_nonneg_left hsum (NNReal.coe_nonneg _)
    _ = 2 * R ^ 2 / (9 * (r : ℝ)) * ∑ i, w i ^ 2 := by
      rw [trainableVariance_coe]
      field_simp
      ring

/-- The centered-quadratic decomposition of the exact score has a
deterministic trace shift. The row-covariance event makes that shift small
at the same hidden-direction scale as the linear Gaussian term. -/
theorem abs_exactScoreProjectedTraceShift_le_of_rowCovariance
    {n r : ℕ} (hn : 0 < n) (hr : 0 < r) (e : NonAmplitudeEnvironment n r)
    (v : ℝ → ℝ) (w : Fin r → ℝ) (hv : Continuous v)
    (hunit : ∀ y, |v y| ≤ 1)
    (hcov : paperOuterRowCovarianceBound
      (fun k i ↦ initialOuterWeightFromEnvironment e k i)) :
    |(1 / 3 : ℝ) * (exactScoreProjectedHermitianMatrix e v w).trace| ≤
      (1 / 3 : ℝ) * Real.sqrt
        (2 * (∑ i, w i ^ 2) / (3 * (r : ℝ))) := by
  let projection : Fin n → ℝ := fun l ↦
    ∑ i, w i * initialOuterWeightFromEnvironment e l i
  let C := exactScoreProjectedQuadraticCoefficientMatrix e v w
  let Q := exactScoreProjectedHermitianMatrix e v w
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast hn
  have hrReal : 0 < (r : ℝ) := by exact_mod_cast hr
  have hprojectionSq : (∑ l, projection l ^ 2) ≤
      2 * (n : ℝ) / (3 * (r : ℝ)) * ∑ i, w i ^ 2 := by
    simpa only [projection] using hcov w
  have hdiag (k : Fin n) :
      sourceInitialHiddenQuadraticSymmetricPart C k k = C k k := by
    simp only [sourceInitialHiddenQuadraticSymmetricPart, Matrix.smul_apply,
      Matrix.add_apply, Matrix.transpose_apply]
    ring
  have hscale : (Real.sqrt (n : ℝ))⁻¹ ^ 2 = (n : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt hnReal.le]
  have hQdiag (k : Fin n) : Q k k = (n : ℝ)⁻¹ * C k k := by
    change ((Real.sqrt (n : ℝ))⁻¹ ^ 2) *
        sourceInitialHiddenQuadraticSymmetricPart C k k =
      (n : ℝ)⁻¹ * C k k
    rw [hscale, hdiag]
  have htrace : Q.trace = (n : ℝ)⁻¹ * ∑ k, C k k := by
    calc
      Q.trace = ∑ k, (n : ℝ)⁻¹ * C k k := by
        unfold Matrix.trace
        apply Finset.sum_congr rfl
        intro k _
        exact hQdiag k
      _ = (n : ℝ)⁻¹ * ∑ k, C k k := by rw [Finset.mul_sum]
  have hentry (k : Fin n) : |C k k| ≤ |projection k| := by
    simpa only [C, projection] using
      abs_exactScoreProjectedQuadraticCoefficientMatrix_le_rowProjection
        e v w hv hunit k k
  have hinv : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr hnReal.le
  have htraceAbs : |Q.trace| ≤ (n : ℝ)⁻¹ * ∑ k, |projection k| := by
    rw [htrace, abs_mul, abs_of_nonneg hinv]
    calc
      (n : ℝ)⁻¹ * |∑ k, C k k| ≤
          (n : ℝ)⁻¹ * ∑ k, |C k k| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hinv
      _ ≤ (n : ℝ)⁻¹ * ∑ k, |projection k| :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun k _ ↦ hentry k) hinv
  have hprojectionCauchy : (∑ l, |projection l|) ^ 2 ≤
      (n : ℝ) * ∑ l, projection l ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun l ↦ |projection l|) (fun _ ↦ (1 : ℝ))
    calc
      (∑ l, |projection l|) ^ 2 =
          (∑ l, |projection l| * (1 : ℝ)) ^ 2 := by simp
      _ ≤ (∑ l, |projection l| ^ 2) * ∑ l, (1 : ℝ) ^ 2 := h
      _ = (∑ l, projection l ^ 2) * (n : ℝ) := by
        have habs : (∑ l : Fin n, |projection l| ^ 2) =
            ∑ l, projection l ^ 2 := by
          apply Finset.sum_congr rfl
          intro l _
          rw [sq_abs]
        rw [habs]
        simp
      _ = (n : ℝ) * ∑ l, projection l ^ 2 := by ring
  have htraceSq : |Q.trace| ^ 2 ≤
      2 * (∑ i, w i ^ 2) / (3 * (r : ℝ)) := by
    calc
      |Q.trace| ^ 2 ≤ ((n : ℝ)⁻¹ * ∑ l, |projection l|) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) htraceAbs 2
      _ = ((n : ℝ)⁻¹) ^ 2 * (∑ l, |projection l|) ^ 2 := by ring
      _ ≤ ((n : ℝ)⁻¹) ^ 2 *
          ((n : ℝ) * ∑ l, projection l ^ 2) :=
        mul_le_mul_of_nonneg_left hprojectionCauchy (sq_nonneg _)
      _ ≤ ((n : ℝ)⁻¹) ^ 2 *
          ((n : ℝ) * (2 * (n : ℝ) / (3 * (r : ℝ)) * ∑ i, w i ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        exact mul_le_mul_of_nonneg_left hprojectionSq hnReal.le
      _ = 2 * (∑ i, w i ^ 2) / (3 * (r : ℝ)) := by
        field_simp
  have htraceSqrt : |Q.trace| ≤ Real.sqrt
      (2 * (∑ i, w i ^ 2) / (3 * (r : ℝ))) := by
    apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    calc
      |Q.trace| ^ 2 ≤ 2 * (∑ i, w i ^ 2) / (3 * (r : ℝ)) := htraceSq
      _ = (Real.sqrt
          (2 * (∑ i, w i ^ 2) / (3 * (r : ℝ))) : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (1 / 3 : ℝ))]
  exact mul_le_mul_of_nonneg_left htraceSqrt (by norm_num)

/-- The row-fourth input controls the spectral mass of both signs of the
standardized quadratic score matrix. -/
theorem exactScoreProjectedHermitianEigenvalueMass_le_of_rowFourth
    {n r : ℕ} (hn : 0 < n) (hr : 0 < r) (e : NonAmplitudeEnvironment n r)
    (v : ℝ → ℝ) (w : Fin r → ℝ) (hv : Continuous v)
    (hunit : ∀ y, |v y| ≤ 1)
    (hfourth : exactKickOuterRowFourthBound
      (fun k i ↦ initialOuterWeightFromEnvironment e k i)) :
    let Q := exactScoreProjectedHermitianMatrix e v w
    (∑ k, (exactScoreProjectedHermitianMatrix_isHermitian e v w).eigenvalues k ^ 2 ≤
      Real.sqrt (2 * (n : ℝ) ^ 2 / (r : ℝ) ^ 2 * (∑ i, w i ^ 2) ^ 2) /
        (n : ℝ)) ∧
    (∑ k, sourceInitialHiddenSignedQuadraticEigenvalue
        (-Q) (exactScoreProjectedHermitianMatrix_isHermitian e v w).neg k ^ 2 ≤
      Real.sqrt (2 * (n : ℝ) ^ 2 / (r : ℝ) ^ 2 * (∑ i, w i ^ 2) ^ 2) /
        (n : ℝ)) := by
  let projection : Fin n → ℝ := fun l ↦
    ∑ i, w i * initialOuterWeightFromEnvironment e l i
  let C := exactScoreProjectedQuadraticCoefficientMatrix e v w
  let S := sourceInitialHiddenQuadraticSymmetricPart C
  let Q := exactScoreProjectedHermitianMatrix e v w
  let hQ := exactScoreProjectedHermitianMatrix_isHermitian e v w
  have hcoeff (k l : Fin n) : |C k l| ≤ |projection l| := by
    simpa only [C, projection] using
      abs_exactScoreProjectedQuadraticCoefficientMatrix_le_rowProjection e v w hv hunit k l
  have hprojectionFour : (∑ l, projection l ^ 4) ≤
      2 * (n : ℝ) / (r : ℝ) ^ 2 * (∑ i, w i ^ 2) ^ 2 := by
    simpa only [projection] using hfourth w
  have hprojectionNonneg : 0 ≤ ∑ l, projection l ^ 2 :=
    Finset.sum_nonneg fun l _ ↦ sq_nonneg _
  have hprojectionCauchy : (∑ l, projection l ^ 2) ^ 2 ≤
      (n : ℝ) * ∑ l, projection l ^ 4 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun l ↦ projection l ^ 2) (fun _ ↦ (1 : ℝ))
    calc
      (∑ l, projection l ^ 2) ^ 2 =
          (∑ l, projection l ^ 2 * (1 : ℝ)) ^ 2 := by simp
      _ ≤ (∑ l, (projection l ^ 2) ^ 2) *
          ∑ l, (1 : ℝ) ^ 2 := h
      _ = (n : ℝ) * ∑ l, projection l ^ 4 := by
        have hpow : (∑ l : Fin n, (projection l ^ 2) ^ 2) =
            ∑ l, projection l ^ 4 := by
          apply Finset.sum_congr rfl
          intro l _
          ring
        have hone : (∑ l : Fin n, (1 : ℝ) ^ 2) = (n : ℝ) := by simp
        rw [hpow, hone]
        ring
  have hprojectionSq : (∑ l, projection l ^ 2) ^ 2 ≤
      2 * (n : ℝ) ^ 2 / (r : ℝ) ^ 2 * (∑ i, w i ^ 2) ^ 2 := by
    calc
      _ ≤ (n : ℝ) * ∑ l, projection l ^ 4 := hprojectionCauchy
      _ ≤ (n : ℝ) *
          (2 * (n : ℝ) / (r : ℝ) ^ 2 * (∑ i, w i ^ 2) ^ 2) :=
        mul_le_mul_of_nonneg_left hprojectionFour (by positivity)
      _ = 2 * (n : ℝ) ^ 2 / (r : ℝ) ^ 2 * (∑ i, w i ^ 2) ^ 2 := by ring
  let mass : ℝ := Real.sqrt
    (2 * (n : ℝ) ^ 2 / (r : ℝ) ^ 2 * (∑ i, w i ^ 2) ^ 2) / (n : ℝ)
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast hn
  have hrReal : 0 < (r : ℝ) := by exact_mod_cast hr
  have hmassNonneg : 0 ≤ Real.sqrt
      (2 * (n : ℝ) ^ 2 / (r : ℝ) ^ 2 * (∑ i, w i ^ 2) ^ 2) := Real.sqrt_nonneg _
  have hprojectionBound : ∑ l, projection l ^ 2 ≤
      Real.sqrt (2 * (n : ℝ) ^ 2 / (r : ℝ) ^ 2 * (∑ i, w i ^ 2) ^ 2) := by
    apply (sq_le_sq₀ hprojectionNonneg hmassNonneg).mp
    calc
      (∑ l, projection l ^ 2) ^ 2 ≤
          2 * (n : ℝ) ^ 2 / (r : ℝ) ^ 2 * (∑ i, w i ^ 2) ^ 2 := hprojectionSq
      _ = (Real.sqrt
          (2 * (n : ℝ) ^ 2 / (r : ℝ) ^ 2 * (∑ i, w i ^ 2) ^ 2)) ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]
  have hsymEntry (k l : Fin n) : S k l =
      (1 / 2 : ℝ) * (C k l + C l k) := by
    simp only [S, sourceInitialHiddenQuadraticSymmetricPart, Matrix.smul_apply,
      smul_eq_mul, Matrix.add_apply, Matrix.transpose_apply]
  have hsymEntrySq (k l : Fin n) : S k l ^ 2 ≤
      (C k l ^ 2 + C l k ^ 2) / 2 := by
    rw [hsymEntry]
    nlinarith [sq_nonneg (C k l - C l k)]
  have hsum_div_two (f : Fin n → Fin n → ℝ) :
      (∑ k, ∑ l, f k l / 2) = (∑ k, ∑ l, f k l) / 2 := by
    calc
      (∑ k, ∑ l, f k l / 2) =
          ∑ k, (∑ l, f k l) / 2 := by
        apply Finset.sum_congr rfl
        intro k _
        exact (Finset.sum_div Finset.univ (fun l : Fin n ↦ f k l) (2 : ℝ)).symm
      _ = (∑ k, ∑ l, f k l) / 2 :=
        (Finset.sum_div Finset.univ (fun k : Fin n ↦ ∑ l, f k l) (2 : ℝ)).symm
  have hsymFrob : (∑ k, ∑ l, S k l ^ 2) ≤ ∑ k, ∑ l, C k l ^ 2 := by
    calc
      (∑ k, ∑ l, S k l ^ 2) ≤
          ∑ k, ∑ l, (C k l ^ 2 + C l k ^ 2) / 2 := by
        apply Finset.sum_le_sum
        intro k _
        apply Finset.sum_le_sum
        intro l _
        exact hsymEntrySq k l
      _ = ∑ k, ∑ l, C k l ^ 2 := by
        have htranspose : (∑ k, ∑ l, C l k ^ 2) = ∑ k, ∑ l, C k l ^ 2 := by
          rw [Finset.sum_comm]
        calc
          (∑ k, ∑ l, (C k l ^ 2 + C l k ^ 2) / 2) =
              (∑ k, ∑ l, C k l ^ 2 / 2) +
                (∑ k, ∑ l, C l k ^ 2 / 2) := by
            calc
              _ = ∑ k, ∑ l, (C k l ^ 2 / 2 + C l k ^ 2 / 2) := by
                apply Finset.sum_congr rfl
                intro k _
                apply Finset.sum_congr rfl
                intro l _
                ring
              _ = (∑ k, ∑ l, C k l ^ 2 / 2) +
                    (∑ k, ∑ l, C l k ^ 2 / 2) := by
                simp_rw [Finset.sum_add_distrib]
          _ = ((∑ k, ∑ l, C k l ^ 2) +
                (∑ k, ∑ l, C l k ^ 2)) / 2 := by
            rw [hsum_div_two, hsum_div_two]
            ring
          _ = ∑ k, ∑ l, C k l ^ 2 := by rw [htranspose]; ring
  have hCFrob : (∑ k, ∑ l, C k l ^ 2) ≤
      (n : ℝ) * ∑ l, projection l ^ 2 := by
    calc
      (∑ k, ∑ l, C k l ^ 2) ≤ ∑ k, ∑ l, projection l ^ 2 := by
        apply Finset.sum_le_sum
        intro k _
        apply Finset.sum_le_sum
        intro l _
        calc
          C k l ^ 2 = |C k l| ^ 2 := (sq_abs _).symm
          _ ≤ |projection l| ^ 2 :=
            (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr (hcoeff k l)
          _ = projection l ^ 2 := sq_abs _
      _ = (n : ℝ) * ∑ l, projection l ^ 2 := by
        simp [Finset.sum_const]
  have hscale : (Real.sqrt (n : ℝ))⁻¹ ^ 2 = (n : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt hnReal.le]
  have hQentry (k l : Fin n) : Q k l = (n : ℝ)⁻¹ * S k l := by
    change ((Real.sqrt (n : ℝ))⁻¹ ^ 2) *
        sourceInitialHiddenQuadraticSymmetricPart C k l =
      (n : ℝ)⁻¹ * sourceInitialHiddenQuadraticSymmetricPart C k l
    rw [hscale]
  have hQfrob : (∑ k, ∑ l, Q k l ^ 2) ≤ mass := by
    have hscaleSum : (∑ k, ∑ l, Q k l ^ 2) =
        ((n : ℝ)⁻¹) ^ 2 * ∑ k, ∑ l, S k l ^ 2 := by
      simp_rw [hQentry, mul_pow]
      calc
        (∑ k, ∑ l, ((n : ℝ)⁻¹) ^ 2 * S k l ^ 2) =
            ∑ k, ((n : ℝ)⁻¹) ^ 2 * ∑ l, S k l ^ 2 := by
          apply Finset.sum_congr rfl
          intro k _
          rw [Finset.mul_sum]
        _ = ((n : ℝ)⁻¹) ^ 2 * ∑ k, ∑ l, S k l ^ 2 := by
          rw [Finset.mul_sum]
    have hnInv : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr hnReal.le
    calc
      (∑ k, ∑ l, Q k l ^ 2) =
          ((n : ℝ)⁻¹) ^ 2 * ∑ k, ∑ l, S k l ^ 2 := hscaleSum
      _ ≤ ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * ∑ l, projection l ^ 2) :=
        mul_le_mul_of_nonneg_left (hsymFrob.trans hCFrob) (sq_nonneg _)
      _ = (n : ℝ)⁻¹ * ∑ l, projection l ^ 2 := by field_simp
      _ ≤ mass := by
        calc
          (n : ℝ)⁻¹ * ∑ l, projection l ^ 2 ≤
              (n : ℝ)⁻¹ * Real.sqrt
                (2 * (n : ℝ) ^ 2 / (r : ℝ) ^ 2 * (∑ i, w i ^ 2) ^ 2) :=
            mul_le_mul_of_nonneg_left hprojectionBound hnInv
          _ = mass := by
            dsimp [mass]
            rw [div_eq_mul_inv]
            ring
  have hmass : ∑ k, hQ.eigenvalues k ^ 2 ≤ mass := by
    rw [actualScoreSignedEigenvalue_sq_sum_eq_entry_sq_sum Q hQ]
    exact hQfrob
  have hmassNeg : ∑ k,
      (sourceInitialHiddenSignedQuadraticEigenvalue (-Q) hQ.neg k) ^ 2 ≤ mass := by
    calc
      ∑ k, (sourceInitialHiddenSignedQuadraticEigenvalue (-Q) hQ.neg k) ^ 2 =
          ∑ k, ∑ l, (-Q) k l ^ 2 :=
        actualScoreSignedEigenvalue_sq_sum_eq_entry_sq_sum (-Q) hQ.neg
      _ = ∑ k, ∑ l, Q k l ^ 2 := by
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro l _
        simp
      _ ≤ mass := hQfrob
  dsimp only [Q, hQ, mass] at hmass hmassNeg ⊢
  exact ⟨hmass, hmassNeg⟩

/-- The signed Gaussian Chernoff estimate applied to the actual centered
quadratic part of a projected kick score, with its spectral mass obtained
from the row-fourth input. -/
theorem measureReal_exactScoreProjectedCenteredQuadratic_abs_gt_le_of_rowFourth
    {n r : ℕ} (hn : n ≠ 0) (hr : 0 < r) (e : NonAmplitudeEnvironment n r)
    (v : ℝ → ℝ) (w : Fin r → ℝ) (hv : Continuous v)
    (hunit : ∀ y, |v y| ≤ 1)
    (hfourth : exactKickOuterRowFourthBound
      (fun k i ↦ initialOuterWeightFromEnvironment e k i))
    {threshold tau : ℝ} (htau : 0 ≤ tau)
    (hschedule : tau * Real.sqrt
      (Real.sqrt (2 * (n : ℝ) ^ 2 / (r : ℝ) ^ 2 * (∑ i, w i ^ 2) ^ 2) /
        (n : ℝ)) / 3 ≤ 1 / 2) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      {z | threshold < |sourceInitialHiddenQuadraticHermitianCenteredForm
        (exactScoreProjectedHermitianMatrix e v w)
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)|} ≤
      2 * Real.exp (-(tau * threshold / 2) + (tau ^ 2 / 9) *
        (Real.sqrt (2 * (n : ℝ) ^ 2 / (r : ℝ) ^ 2 * (∑ i, w i ^ 2) ^ 2) /
          (n : ℝ))) := by
  let Q := exactScoreProjectedHermitianMatrix e v w
  let hQ := exactScoreProjectedHermitianMatrix_isHermitian e v w
  let mass := Real.sqrt
    (2 * (n : ℝ) ^ 2 / (r : ℝ) ^ 2 * (∑ i, w i ^ 2) ^ 2) / (n : ℝ)
  have hmass := exactScoreProjectedHermitianEigenvalueMass_le_of_rowFourth
    (Nat.pos_of_ne_zero hn) hr e v w hv hunit hfourth
  have hmassPos : ∑ k,
      sourceInitialHiddenSignedQuadraticEigenvalue Q hQ k ^ 2 ≤ mass := by
    simpa only [Q, hQ, mass, sourceInitialHiddenSignedQuadraticEigenvalue] using hmass.1
  have hmassNeg : ∑ k,
      sourceInitialHiddenSignedQuadraticEigenvalue (-Q) hQ.neg k ^ 2 ≤ mass := by
    simpa only [Q, hQ, mass, sourceInitialHiddenSignedQuadraticEigenvalue] using hmass.2
  have hmassNonneg : 0 ≤ mass := by
    dsimp [mass]
    positivity
  have heigAbs (matrix : Matrix (Fin n) (Fin n) ℝ)
      (hm : matrix.IsHermitian) (hbudget : ∑ k,
        sourceInitialHiddenSignedQuadraticEigenvalue matrix hm k ^ 2 ≤ mass)
      (k : Fin n) :
      |sourceInitialHiddenSignedQuadraticEigenvalue matrix hm k| ≤ Real.sqrt mass := by
    have hsingle :
        sourceInitialHiddenSignedQuadraticEigenvalue matrix hm k ^ 2 ≤
          ∑ j, sourceInitialHiddenSignedQuadraticEigenvalue matrix hm j ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ k)
    have hsq : |sourceInitialHiddenSignedQuadraticEigenvalue matrix hm k| ^ 2 ≤
        (Real.sqrt mass) ^ 2 := by
      rw [sq_abs, Real.sq_sqrt hmassNonneg]
      exact hsingle.trans hbudget
    exact (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp hsq
  have hhalfPos : ∀ k, tau *
      |sourceInitialHiddenSignedQuadraticEigenvalue Q hQ k| / 3 ≤ 1 / 2 := by
    intro k
    calc
      tau * |sourceInitialHiddenSignedQuadraticEigenvalue Q hQ k| / 3 ≤
          tau * Real.sqrt mass / 3 := by
        gcongr
        exact heigAbs Q hQ hmassPos k
      _ ≤ 1 / 2 := by simpa only [mass] using hschedule
  have hhalfNeg : ∀ k, tau *
      |sourceInitialHiddenSignedQuadraticEigenvalue (-Q) hQ.neg k| / 3 ≤ 1 / 2 := by
    intro k
    calc
      tau * |sourceInitialHiddenSignedQuadraticEigenvalue (-Q) hQ.neg k| / 3 ≤
          tau * Real.sqrt mass / 3 := by
        gcongr
        exact heigAbs (-Q) hQ.neg hmassNeg k
      _ ≤ 1 / 2 := by simpa only [mass] using hschedule
  have htail := measureReal_sourceInitialHiddenQuadraticHermitianCenteredForm_abs_gt_le
    (r := r) hn Q hQ (threshold := threshold) htau hhalfPos hhalfNeg
  calc
    (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
      {z | threshold < |sourceInitialHiddenQuadraticHermitianCenteredForm Q
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)|} ≤
        Real.exp (-(tau * threshold / 2) + (tau ^ 2 / 9) *
          ∑ k, sourceInitialHiddenSignedQuadraticEigenvalue Q hQ k ^ 2) +
        Real.exp (-(tau * threshold / 2) + (tau ^ 2 / 9) *
          ∑ k, sourceInitialHiddenSignedQuadraticEigenvalue (-Q) hQ.neg k ^ 2) := htail
    _ ≤ 2 * Real.exp (-(tau * threshold / 2) + (tau ^ 2 / 9) * mass) := by
      have hfactor : 0 ≤ tau ^ 2 / 9 := by positivity
      have hpos := Real.exp_le_exp.mpr (add_le_add_left
        (mul_le_mul_of_nonneg_left hmassPos hfactor)
        (-(tau * threshold / 2)))
      have hneg := Real.exp_le_exp.mpr (add_le_add_left
        (mul_le_mul_of_nonneg_left hmassNeg hfactor)
        (-(tau * threshold / 2)))
      simpa [add_comm, two_mul] using add_le_add hpos hneg

/-- The same centered-quadratic tail estimate for an actual positive-order
point-kernel derivative section.  The pointwise unit envelope is supplied by
the arbitrary-order jet theorem for the finite inner kernel; continuity of the
derivative section is the only section regularity hypothesis needed here. -/
theorem measureReal_exactScoreProjectedCenteredQuadratic_abs_gt_le_innerKernelDerivative
    {n r : ℕ} (hn : 0 < n) (hr : 0 < r) (e : NonAmplitudeEnvironment n r)
    (fixed : FixedParameters n r)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (q : ℕ) (hq : 0 < q) (x : ℝ) (w : Fin r → ℝ)
    (hv : Continuous (fun y ↦ iteratedDeriv q (fun t ↦ innerKernel fixed t y) x))
    (hfourth : exactKickOuterRowFourthBound
      (fun k i ↦ initialOuterWeightFromEnvironment e k i))
    {threshold tau : ℝ} (htau : 0 ≤ tau)
    (hschedule : tau * Real.sqrt
      (Real.sqrt (2 * (n : ℝ) ^ 2 / (r : ℝ) ^ 2 * (∑ i, w i ^ 2) ^ 2) /
        (n : ℝ)) / 3 ≤ 1 / 2) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      {z | threshold < |sourceInitialHiddenQuadraticHermitianCenteredForm
        (exactScoreProjectedHermitianMatrix e
          (fun y ↦ iteratedDeriv q (fun t ↦ innerKernel fixed t y) x) w)
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)|} ≤
      2 * Real.exp (-(tau * threshold / 2) + (tau ^ 2 / 9) *
        (Real.sqrt (2 * (n : ℝ) ^ 2 / (r : ℝ) ^ 2 * (∑ i, w i ^ 2) ^ 2) /
          (n : ℝ))) := by
  have hunit : ∀ y, |iteratedDeriv q (fun t ↦ innerKernel fixed t y) x| ≤ 1 := by
    intro y
    exact abs_iteratedDeriv_innerKernel_le_one_of_unitFrequency
      fixed hn hfrequency q hq x y
  exact measureReal_exactScoreProjectedCenteredQuadratic_abs_gt_le_of_rowFourth
    (Nat.ne_of_gt hn) hr e (fun y ↦ iteratedDeriv q (fun t ↦ innerKernel fixed t y) x) w
    hv hunit hfourth htau hschedule

/-- A fixed-section tail for the literal exact score, obtained by splitting
the threshold between its deterministic trace shift, Gaussian linear part,
and centered quadratic remainder. The chart-uniform Sobolev upgrade is
separate. -/
theorem measureReal_exactScoreProjected_abs_gt_le_of_rowCovariance_rowFourth
    {n r : ℕ} (hn : 0 < n) (hr : 0 < r) (e : NonAmplitudeEnvironment n r)
    (target v : ℝ → ℝ) (w : Fin r → ℝ)
    (htarget : Continuous target) (hv : Continuous v)
    (hunit : ∀ y, |v y| ≤ 1) {R threshold tau : ℝ}
    (hresidual : ∀ y, |initialResidualOffset e target y| ≤ R)
    (hcov : paperOuterRowCovarianceBound
      (fun k i ↦ initialOuterWeightFromEnvironment e k i))
    (hfourth : exactKickOuterRowFourthBound
      (fun k i ↦ initialOuterWeightFromEnvironment e k i))
    (htrace : Real.sqrt (2 * (∑ i, w i ^ 2) / (3 * (r : ℝ))) ≤ threshold)
    (htau : 0 ≤ tau)
    (hschedule : tau * Real.sqrt
      (Real.sqrt (2 * (n : ℝ) ^ 2 / (r : ℝ) ^ 2 * (∑ i, w i ^ 2) ^ 2) /
        (n : ℝ)) / 3 ≤ 1 / 2) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      {z | threshold < |exactScoreProjectedAtInitialization e target v w z|} ≤
      2 * Real.exp (-((threshold / 3) ^ 2) /
        (2 * (2 * R ^ 2 / (9 * (r : ℝ)) * ∑ i, w i ^ 2))) +
      2 * Real.exp (-(tau * (threshold / 3) / 2) + (tau ^ 2 / 9) *
        (Real.sqrt (2 * (n : ℝ) ^ 2 / (r : ℝ) ^ 2 * (∑ i, w i ^ 2) ^ 2) /
          (n : ℝ))) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let coeff : Fin n → ℝ := fun l ↦
    ∑ i, w i * initialHiddenKickScoreLinearCoefficient e target v i l
  let linearBad : Set (InitializationCoordinate n r → ℝ) :=
    {z | threshold / 3 ≤ |∑ l, coeff l * z (.outputAmplitude l)|}
  let quadraticBad : Set (InitializationCoordinate n r → ℝ) :=
    {z | threshold / 3 < |sourceInitialHiddenQuadraticHermitianCenteredForm
      (exactScoreProjectedHermitianMatrix e v w)
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z)|}
  let varianceBound : ℝ := 2 * R ^ 2 / (9 * (r : ℝ)) * ∑ i, w i ^ 2
  have hR : 0 ≤ R := le_trans (abs_nonneg _) (hresidual 0)
  have hthreshold_nonneg : 0 ≤ threshold :=
    (Real.sqrt_nonneg _).trans htrace
  have hvarianceBound : 0 ≤ varianceBound := by
    dsimp [varianceBound]
    positivity
  let varianceProxy : NNReal := NNReal.mk varianceBound hvarianceBound
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast hn
  have hsqrtN : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnReal
  have hcoef (l : Fin n) :
      (exactScoreProjectedLinearCovector e target v w).ofLp l =
        (Real.sqrt (n : ℝ))⁻¹ * coeff l := by
    simp [exactScoreProjectedLinearCovector, coeff]
  have hxi (z : InitializationCoordinate n r → ℝ) (l : Fin n) :
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z).ofLp l =
        Real.sqrt (n : ℝ) * initializationOutputAmplitudeVector n r z l := by
    rw [initializationStandardizedOutputAmplitudeEuclideanVector_eq_sqrt_smul]
    simp
  have hlinearForm (z : InitializationCoordinate n r → ℝ) :
      inner ℝ (exactScoreProjectedLinearCovector e target v w)
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z) =
        ∑ l, coeff l * z (.outputAmplitude l) := by
    rw [PiLp.inner_apply]
    simp only [Real.inner_apply]
    calc
      (∑ l, (exactScoreProjectedLinearCovector e target v w).ofLp l *
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z).ofLp l) =
        ∑ l, ((Real.sqrt (n : ℝ))⁻¹ * coeff l) *
          (Real.sqrt (n : ℝ) * initializationOutputAmplitudeVector n r z l) := by
            apply Finset.sum_congr rfl
            intro l _
            rw [hcoef, hxi]
      _ = ∑ l, coeff l * z (.outputAmplitude l) := by
        apply Finset.sum_congr rfl
        intro l _
        simp only [initializationOutputAmplitudeVector]
        field_simp [ne_of_gt hsqrtN]
  have hvariance := exactScoreProjectedLinearVarianceProxy_le_of_rowCovariance
    hn hr e target v w htarget hv hunit hR hresidual hcov
  have hproxy : initializedAmplitudeLinearVarianceProxy n coeff ≤ varianceProxy := by
    apply NNReal.coe_le_coe.mp
    simpa only [coeff, varianceProxy, NNReal.coe_mk] using hvariance
  have hlinearTail : μ.real linearBad ≤
      2 * Real.exp (-((threshold / 3) ^ 2) / (2 * (varianceProxy : ℝ))) := by
    simpa only [μ, linearBad] using
      initializedAmplitude_weighted_absTail_of_proxy_le n r coeff varianceProxy hproxy
        (show 0 ≤ threshold / 3 by positivity)
  have hquadraticTail : μ.real quadraticBad ≤
      2 * Real.exp (-(tau * (threshold / 3) / 2) + (tau ^ 2 / 9) *
        (Real.sqrt (2 * (n : ℝ) ^ 2 / (r : ℝ) ^ 2 * (∑ i, w i ^ 2) ^ 2) /
          (n : ℝ))) := by
    simpa only [μ, quadraticBad] using
      measureReal_exactScoreProjectedCenteredQuadratic_abs_gt_le_of_rowFourth
        (Nat.ne_of_gt hn) hr e v w hv hunit hfourth htau hschedule
        (threshold := threshold / 3)
  have htraceBound := abs_exactScoreProjectedTraceShift_le_of_rowCovariance
    hn hr e v w hv hunit hcov
  have htraceSmall :
      |(1 / 3 : ℝ) * (exactScoreProjectedHermitianMatrix e v w).trace| ≤ threshold / 3 := by
    calc
      _ ≤ (1 / 3 : ℝ) * Real.sqrt
          (2 * (∑ i, w i ^ 2) / (3 * (r : ℝ))) := htraceBound
      _ ≤ threshold / 3 := by nlinarith [htrace]
  have hdecomp (z : InitializationCoordinate n r → ℝ) :
      exactScoreProjectedAtInitialization e target v w z =
        (1 / 3 : ℝ) * (exactScoreProjectedHermitianMatrix e v w).trace +
          (∑ l, coeff l * z (.outputAmplitude l)) +
          sourceInitialHiddenQuadraticHermitianCenteredForm
            (exactScoreProjectedHermitianMatrix e v w)
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z) := by
    have h := exactScoreProjectedAtInitialization_eq_gaussianPart_add_centeredQuadratic
      (Nat.ne_of_gt hn) e target v w z htarget hv
    simpa only [exactScoreProjectedGaussianPart, hlinearForm z] using h
  have hsubset :
      {z | threshold < |exactScoreProjectedAtInitialization e target v w z|} ⊆
        linearBad ∪ quadraticBad := by
    intro z hz
    by_cases hlinear : z ∈ linearBad
    · exact Or.inl hlinear
    · by_cases hquadratic : z ∈ quadraticBad
      · exact Or.inr hquadratic
      · have hlinearSmall :
          |∑ l, coeff l * z (.outputAmplitude l)| ≤ threshold / 3 :=
        le_of_not_ge (by simpa only [linearBad, Set.mem_ofPred_eq] using hlinear)
        have hquadraticSmall :
            |sourceInitialHiddenQuadraticHermitianCenteredForm
              (exactScoreProjectedHermitianMatrix e v w)
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z)| ≤
                threshold / 3 :=
          le_of_not_gt (by simpa only [quadraticBad, Set.mem_ofPred_eq] using hquadratic)
        have hscore : |exactScoreProjectedAtInitialization e target v w z| ≤ threshold := by
          rw [hdecomp z]
          nlinarith
            [abs_add_le
              ((1 / 3 : ℝ) * (exactScoreProjectedHermitianMatrix e v w).trace +
                ∑ l, coeff l * z (.outputAmplitude l))
              (sourceInitialHiddenQuadraticHermitianCenteredForm
                (exactScoreProjectedHermitianMatrix e v w)
                (initializationStandardizedOutputAmplitudeEuclideanVector n r z)),
             abs_add_le ((1 / 3 : ℝ) * (exactScoreProjectedHermitianMatrix e v w).trace)
               (∑ l, coeff l * z (.outputAmplitude l)),
             htraceSmall, hlinearSmall, hquadraticSmall]
        exact False.elim ((not_lt_of_ge hscore) hz)
  calc
    μ.real {z | threshold < |exactScoreProjectedAtInitialization e target v w z|} ≤
        μ.real (linearBad ∪ quadraticBad) := measureReal_mono hsubset
    _ ≤ μ.real linearBad + μ.real quadraticBad := measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-((threshold / 3) ^ 2) /
          (2 * (varianceProxy : ℝ))) +
        2 * Real.exp (-(tau * (threshold / 3) / 2) + (tau ^ 2 / 9) *
          (Real.sqrt (2 * (n : ℝ) ^ 2 / (r : ℝ) ^ 2 * (∑ i, w i ^ 2) ^ 2) /
            (n : ℝ))) := add_le_add hlinearTail hquadraticTail
    _ = _ := by simp [varianceProxy, varianceBound]

/-- The existing outer-row covariance and fourth-moment good events provide
the hypotheses of the fixed-environment exact-score tail.  The sample fixes
the non-amplitude environment; the probability variable in the conclusion
then supplies the independent trainable output amplitudes. -/
theorem measureReal_exactScoreProjected_abs_gt_le_of_initializationRowGood
    {n r : ℕ} (hn : 0 < n) (hr : 25 ≤ r)
    (sample : InitializationCoordinate n r → ℝ) {T threshold tau R : ℝ}
    (hT : T ≤ (n : ℝ) / (2 * (r : ℝ)))
    (hcovGood : sample ∉ initializationOuterWeightProjectedEnergyFiniteNetBadEvent n r T)
    (hfourthGood : sample ∈ initializationOuterRowFourthConcreteGoodEvent n r)
    (target v : ℝ → ℝ) (w : Fin r → ℝ)
    (htarget : Continuous target) (hv : Continuous v) (hunit : ∀ y, |v y| ≤ 1)
    (hresidual : ∀ y, |initialResidualOffset (nonAmplitudeEnvironmentTuple n r sample)
      target y| ≤ R)
    (htrace : Real.sqrt (2 * (∑ i, w i ^ 2) / (3 * (r : ℝ))) ≤ threshold)
    (htau : 0 ≤ tau)
    (hschedule : tau * Real.sqrt
      (Real.sqrt (2 * (n : ℝ) ^ 2 / (r : ℝ) ^ 2 * (∑ i, w i ^ 2) ^ 2) /
        (n : ℝ)) / 3 ≤ 1 / 2) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      {z | threshold < |exactScoreProjectedAtInitialization
        (nonAmplitudeEnvironmentTuple n r sample) target v w z|} ≤
      2 * Real.exp (-((threshold / 3) ^ 2) /
        (2 * (2 * R ^ 2 / (9 * (r : ℝ)) * ∑ i, w i ^ 2))) +
      2 * Real.exp (-(tau * (threshold / 3) / 2) + (tau ^ 2 / 9) *
        (Real.sqrt (2 * (n : ℝ) ^ 2 / (r : ℝ) ^ 2 * (∑ i, w i ^ 2) ^ 2) /
          (n : ℝ))) := by
  have hcovRaw := paperOuterRowCovarianceBound_of_not_projectedEnergyFiniteNetBadEvent
    hr sample hT hcovGood
  have hcov : paperOuterRowCovarianceBound
      (fun k i ↦ initialOuterWeightFromEnvironment
        (nonAmplitudeEnvironmentTuple n r sample) k i) := by
    simpa only [initialOuterWeightFromEnvironment_nonAmplitudeEnvironmentTuple,
      decodeInitialization_outerWeight] using hcovRaw
  have hfourthRaw := (initializationOuterRowFourthConcreteGoodEvent_bounds
    sample hfourthGood).2
  have hfourth : exactKickOuterRowFourthBound
      (fun k i ↦ initialOuterWeightFromEnvironment
        (nonAmplitudeEnvironmentTuple n r sample) k i) := by
    intro u
    simpa only [exactKickOuterRowFourthBound,
      initialOuterWeightFromEnvironment_nonAmplitudeEnvironmentTuple,
      decodeInitialization_outerWeight] using hfourthRaw u
  exact measureReal_exactScoreProjected_abs_gt_le_of_rowCovariance_rowFourth
    hn (by omega) (nonAmplitudeEnvironmentTuple n r sample) target v w htarget hv hunit
    hresidual hcov hfourth htrace htau hschedule

#print axioms initialHiddenKickDisplacementDividedDifference_eq_amplitudePolynomial
#print axioms exactScoreProjectedLinearVarianceProxy_le_of_rowCovariance
#print axioms abs_exactScoreProjectedTraceShift_le_of_rowCovariance
#print axioms measureReal_exactScoreProjectedCenteredQuadratic_abs_gt_le_of_rowFourth
#print axioms measureReal_exactScoreProjectedCenteredQuadratic_abs_gt_le_innerKernelDerivative
#print axioms measureReal_exactScoreProjected_abs_gt_le_of_rowCovariance_rowFourth
#print axioms measureReal_exactScoreProjected_abs_gt_le_of_initializationRowGood

end

end MMNNTrain
