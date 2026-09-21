import MMNNTrain.InitializationEnvironmentDependentFrozenHiddenTaylorNormalCoordinateAtlasSmallBall
import MMNNTrain.InitializationEnvironmentDependentCompactifiedChordSection
import MMNNTrain.InitializationEnvironmentDependentScoreFamilyComparison
import MMNNTrain.InitializationSelectedScoreEnergyAntiConcentration

/-!
The adaptive normal-coordinate small-ball bound for the actual hidden score.

The coordinate tuple is chosen only from the exposed outer environment and is
then held fixed on its disjoint stratum.  This transfers the weighted frozen
candidate atlas bound through the deterministic Taylor comparison without a
union bound over coordinate tuples.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real

noncomputable section

/-- The usual selected-coordinate covectors agree with the standard basis
covectors used by the normal-coordinate atlas. -/
theorem initializationCoordinateCovectorFamily_eq_outerWeightNormalCoordinateTuple
    (r : ℕ) (a : Fin 5 → Fin r) :
    initializationCoordinateCovectorFamily a = outerWeightNormalCoordinateTuple r a := by
  funext i j
  by_cases h : j = a i
  · subst j
    simp [initializationCoordinateCovectorFamily, outerWeightNormalCoordinateTuple]
  · have h' : a i ≠ j := Ne.symm h
    simp [initializationCoordinateCovectorFamily, outerWeightNormalCoordinateTuple, h, h']

/-- The actual five-score box associated with the fixed normal-coordinate
tuple on the stratum containing the exposed environment. -/
def initializationEnvironmentDependentActualNormalCoordinateAtlasSmallBoxEvent
    (n r M : ℕ) (target : ℝ → ℝ)
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ) (t : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  {z | ∀ k : Fin (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartCount r),
    (outerWeightMatrixEnvironmentTuple n r z,
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional n r M z).fst)
        ∈ outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartFiniteStratumLift n r M k →
      ∀ i,
        |initializationEnvironmentDependentActualHiddenKickScoreFamily n r 5 target v
          (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k) z i| ≤ t}

/-- The disjoint normal-coordinate candidate atlas transfers to the literal
actual hidden score.  The only added charge is the factorial comparison-good
event complement; the coordinate atlas remains weighted and hence has no
`r^5` factor. -/
theorem measure_envActual_normalCoordinateAtlasBox_le_of_coeff_det_trace
    {n r : ℕ} (B A W H R V : ℝ) (M : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (htarget : Continuous target) (hvcont : ∀ e j, Continuous (v e j))
    (hvmeas : ∀ j,
      Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2))
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hR : 0 ≤ R) (hV : 0 ≤ V)
    (hresidual : ∀ z ∈ initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H,
      ∀ y ∈ Icc (-1 : ℝ) 1,
        |initialResidualOffset (nonAmplitudeEnvironmentTuple n r z) target y| ≤ R)
    (hsection : ∀ z ∈ initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H,
      ∀ j : Fin 5, ∀ y ∈ Icc (-1 : ℝ) 1,
        |v (outerWeightMatrixEnvironmentTuple n r z) j y| ≤ V)
    (hrank : 2 * (M + 3) < r) {sigma d D T t : ℝ}
    (hd : 0 ≤ d)
    (hdet : ∀ k ep,
      ep ∈ outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartFiniteStratumLift
        n r M k →
      d ≤ (initializationEnvironmentDependentFrozenCandidateCoefficientGram n r M target v ep).det)
    (htrace : ∀ k ep,
      ep ∈ outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartFiniteStratumLift
        n r M k →
      (initializationEnvironmentDependentFrozenCandidateCoefficientGram n r M target v ep).trace ≤
        D)
    (hD : 0 < D)
    (henergy : ∀ k ep,
      ep ∈ outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartFiniteStratumLift
        n r M k → ∀ i,
      (outerWeightVariance r : ℝ) *
        (∑ q, outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient n r M 5 ep.1
          ep.2 target v i q ^ 2) *
        ‖(EuclideanSpace.equiv (Fin r) ℝ).symm
          (outerWeightNormalCoordinateTuple r
            (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k) i)‖ ^ 2 ≤
          T / 5)
    (hT : 0 < T)
    (hsigmaSq : sigma ^ 2 ≤
      ((outerWeightVariance r : ℝ) * (d / D ^ 4) * (1 / 2 : ℝ)) ^ 5 / T ^ 4)
    (hthreshold : 0 ≤
      t + initializationFullEntryHiddenTaylorScoreComparisonEnvelope n r M A W H R V)
    (hsigma : 0 < sigma) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationEnvironmentDependentActualNormalCoordinateAtlasSmallBoxEvent
        n r M target v t) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H)ᶜ +
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
          ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) *
            (t + initializationFullEntryHiddenTaylorScoreComparisonEnvelope
              n r M A W H R V)))) ^ 5 := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let good := initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H
  let ε := initializationFullEntryHiddenTaylorScoreComparisonEnvelope n r M A W H R V
  let actual := initializationEnvironmentDependentActualNormalCoordinateAtlasSmallBoxEvent
    n r M target v t
  let candidate :=
    initializationEnvironmentDependentFrozenCandidateNormalCoordinateAtlasSmallBoxEvent
      n r M target v (t + ε)
  let c : ℝ≥0∞ :=
    (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
      ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) * (t + ε)))) ^ 5
  have hperturb : ∀ z ∈ good,
      ∀ k : Fin (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartCount r), ∀ i,
      |initializationEnvironmentDependentActualHiddenKickScoreFamily n r 5 target v
        (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k) z i -
        initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors
          n r M 5 target v
          (outerWeightNormalCoordinateTuple r
            (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k)) z i| ≤ ε := by
    intro z hz k i
    have hz' : z ∈ initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H := by
      simpa only [good] using hz
    simpa only [ε, initializationEnvironmentDependentActualHiddenKickScoreFamily,
      initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamily,
      initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors,
      initializationCoordinateCovectorFamily_eq_outerWeightNormalCoordinateTuple] using
      (abs_initializationEnvironmentDependentActualHiddenKickScoreFamily_sub_candidate_le
        B A W H R V hcenter hW hR hz' M target v
        (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k)
        htarget hvcont (hresidual z hz') (hsection z hz') i).trans
        (fullEntryEvent_initializationFullEntryHiddenTaylorScoreComparisonError_le
          B A W H R V hA hW hH hR hV z hz'.1 M)
  have hsubset : actual ⊆ goodᶜ ∪ candidate := by
    intro z hz
    by_cases hzgood : z ∈ good
    · apply Or.inr
      intro k hk i
      let a := outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k
      let actualScore :=
        initializationEnvironmentDependentActualHiddenKickScoreFamily n r 5 target v a z i
      let candidateScore :=
        initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors
          n r M 5 target v (outerWeightNormalCoordinateTuple r a) z i
      calc
        |candidateScore| = |actualScore - (actualScore - candidateScore)| := by ring
        _ ≤ |actualScore - 0| + |0 - (actualScore - candidateScore)| :=
          abs_sub_le _ _ _
        _ = |actualScore| + |actualScore - candidateScore| := by
          rw [sub_zero, zero_sub, abs_neg]
        _ ≤ t + ε :=
          add_le_add (by simpa only [a, actualScore] using hz k hk i)
            (by simpa only [a, actualScore, candidateScore] using hperturb z hzgood k i)
    · exact Or.inl hzgood
  have hcandidate : μ candidate ≤ c := by
    simpa only [μ, candidate, c] using
      (measure_envFrozenCandidate_normalCoordinateAtlasBox_le_of_coeff_det_trace
        n r M v htarget hvcont hvmeas hrank hd hdet htrace hD henergy hT hsigmaSq
        (by simpa only [ε] using hthreshold) hsigma)
  calc
    μ actual ≤ μ goodᶜ + μ candidate :=
      (measure_mono hsubset).trans (measure_union_le _ _)
    _ ≤ μ goodᶜ + c := add_le_add le_rfl hcandidate
    _ = (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H)ᶜ +
          (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
            ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) *
              (t + initializationFullEntryHiddenTaylorScoreComparisonEnvelope
                n r M A W H R V)))) ^ 5 := by
      rfl

/-- A small ball for the full `r`-coordinate score energy forces the actual
normal-coordinate atlas box, even though its five coordinates vary from one
exposed-environment stratum to another. -/
theorem measure_sum_sq_le_of_envActual_normalCoordinateAtlasBox
    {n r M : ℕ} (target : ℝ → ℝ)
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (F : (InitializationCoordinate n r → ℝ) → Fin r → ℝ)
    (hscore : ∀ z (a : Fin 5 → Fin r) i,
      initializationEnvironmentDependentActualHiddenKickScoreFamily n r 5 target v a z i =
        F z (a i))
    {t : ℝ} (ht : 0 ≤ t) {c : ℝ≥0∞}
    (hbox :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationEnvironmentDependentActualNormalCoordinateAtlasSmallBoxEvent
          n r M target v t) ≤ c) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∑ i, (F z i) ^ 2 ≤ t ^ 2} ≤ c := by
  apply (measure_mono ?_).trans hbox
  intro z henergy k _ i
  let a := outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k
  have hselected := finiteFiveAbsBoxEvent_selected_rows_of_sum_sq_le F a ht henergy
  rw [hscore z a i]
  exact hselected i

/-- The preceding adaptive detector specializes to the literal diagonal-aware
compactified chord score. -/
theorem measure_initialHiddenKickCompactifiedChordScore_sum_sq_le_of_normalCoordinateAtlas
    {n r M : ℕ} (target : ℝ → ℝ) (x y : ℝ) {t : ℝ} (ht : 0 ≤ t) {c : ℝ≥0∞}
    (hbox :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationEnvironmentDependentActualNormalCoordinateAtlasSmallBoxEvent n r M target
          (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y) t) ≤ c) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∑ i, (initialHiddenKickCompactifiedChordScore
        (nonAmplitudeEnvironmentTuple n r z) target
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y i) ^ 2 ≤
          t ^ 2} ≤ c := by
  apply measure_sum_sq_le_of_envActual_normalCoordinateAtlasBox
    target (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
    (fun z i ↦ initialHiddenKickCompactifiedChordScore
      (nonAmplitudeEnvironmentTuple n r z) target
      (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y i)
  · intro z a i
    exact initializationEnvironmentDependentActualScore_eq_compactifiedChordScore target x y a z i
  · exact ht
  · exact hbox

end

end MMNNTrain
