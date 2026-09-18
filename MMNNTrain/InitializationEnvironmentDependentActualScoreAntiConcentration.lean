import MMNNTrain.InitializationEnvironmentDependentCompactifiedChordSection
import MMNNTrain.InitializationEnvironmentDependentFrozenHiddenTaylorEigenfamilySmallBall
import MMNNTrain.InitializationSelectedScoreEnergyAntiConcentration

/-!
Transfer of environment-selected frozen-candidate small balls to the exact
initialized hidden score.

The deterministic factorial comparison works pointwise after the selected
environment is fixed.  This file packages that fact with the dynamic
conditional candidate tail, and specializes it to the literal compactified
chord score.  A positive uniform five-factor covariance certificate remains a
separate analytic input.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- A small-box estimate for an environment-selected frozen candidate
transfers to the corresponding exact hidden-kick score, paying the factorial
hidden-good-event complement and the explicit Taylor comparison envelope. -/
theorem
    measure_initializationEnvironmentDependentActualScore_finFive_abs_le_of_candidate_bound
    {n r : ℕ} (B A W H R V : ℝ) (M : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (htarget : Continuous target) (hvcont : ∀ e j, Continuous (v e j))
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hR : 0 ≤ R) (hV : 0 ≤ V)
    (hresidual : ∀ z ∈ initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H,
      ∀ y ∈ Icc (-1 : ℝ) 1,
        |initialResidualOffset (nonAmplitudeEnvironmentTuple n r z) target y| ≤ R)
    (hsection : ∀ z ∈ initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H,
      ∀ j : Fin 5, ∀ y ∈ Icc (-1 : ℝ) 1,
        |v (outerWeightMatrixEnvironmentTuple n r z) j y| ≤ V)
    (t : ℝ) {c : ℝ≥0∞}
    (hcandidate :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | ∀ i,
          |initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamily
            n r M 5 target v a z i| ≤
            t + initializationFullEntryHiddenTaylorScoreComparisonEnvelope n r M A W H R V} ≤ c) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∀ i,
        |initializationEnvironmentDependentActualHiddenKickScoreFamily n r 5 target v a z i| ≤ t} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H)ᶜ + c := by
  let good := initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H
  let ε := initializationFullEntryHiddenTaylorScoreComparisonEnvelope n r M A W H R V
  have hperturb : ∀ z ∈ good, ∀ i,
      |initializationEnvironmentDependentActualHiddenKickScoreFamily n r 5 target v a z i -
        initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamily
          n r M 5 target v a z i| ≤ ε := by
    intro z hz i
    exact
      (abs_initializationEnvironmentDependentActualHiddenKickScoreFamily_sub_candidate_le
        B A W H R V hcenter hW hR hz M target v a htarget hvcont (hresidual z hz)
        (hsection z hz) i).trans
        (fullEntryEvent_initializationFullEntryHiddenTaylorScoreComparisonError_le
          B A W H R V hA hW hH hR hV z hz.1 M)
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | ∀ i,
          |initializationEnvironmentDependentActualHiddenKickScoreFamily n r 5 target v a z i| ≤
            t} ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) goodᶜ +
          (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
            {z | ∀ i,
              |initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamily
                n r M 5 target v a z i| ≤ t + ε} :=
      measure_finiteFiveAbsBoxEvent_le_measure_compl_add
        (initializationProbabilitySpace n r) good
        (initializationEnvironmentDependentActualHiddenKickScoreFamily n r 5 target v a)
        (initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamily
          n r M 5 target v a) hperturb
    _ ≤ (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) goodᶜ +
          c :=
      add_le_add_right (by simpa only [good, ε] using hcandidate) _
    _ = (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H)ᶜ + c := by
      rfl

/-- The perturbative transfer also preserves a candidate estimate restricted
to the factorial good event.  This lets a covariance chart be supplied by a
raw determinant failure on that event, without a second full-entry charge. -/
theorem
    measure_initializationEnvironmentDependentActualScore_finFive_abs_le_of_candidate_bound_inter
    {n r : ℕ} (B A W H R V : ℝ) (M : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (htarget : Continuous target) (hvcont : ∀ e j, Continuous (v e j))
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hR : 0 ≤ R) (hV : 0 ≤ V)
    (hresidual : ∀ z ∈ initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H,
      ∀ y ∈ Icc (-1 : ℝ) 1,
        |initialResidualOffset (nonAmplitudeEnvironmentTuple n r z) target y| ≤ R)
    (hsection : ∀ z ∈ initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H,
      ∀ j : Fin 5, ∀ y ∈ Icc (-1 : ℝ) 1,
        |v (outerWeightMatrixEnvironmentTuple n r z) j y| ≤ V)
    (t : ℝ) {c : ℝ≥0∞}
    (hcandidate :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        ({z | ∀ i,
          |initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamily
            n r M 5 target v a z i| ≤
            t + initializationFullEntryHiddenTaylorScoreComparisonEnvelope n r M A W H R V} ∩
          initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H) ≤ c) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∀ i,
        |initializationEnvironmentDependentActualHiddenKickScoreFamily n r 5 target v a z i| ≤ t} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H)ᶜ + c := by
  let good := initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H
  let ε := initializationFullEntryHiddenTaylorScoreComparisonEnvelope n r M A W H R V
  have hperturb : ∀ z ∈ good, ∀ i,
      |initializationEnvironmentDependentActualHiddenKickScoreFamily n r 5 target v a z i -
        initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamily
          n r M 5 target v a z i| ≤ ε := by
    intro z hz i
    exact
      (abs_initializationEnvironmentDependentActualHiddenKickScoreFamily_sub_candidate_le
        B A W H R V hcenter hW hR hz M target v a htarget hvcont (hresidual z hz)
        (hsection z hz) i).trans
        (fullEntryEvent_initializationFullEntryHiddenTaylorScoreComparisonError_le
          B A W H R V hA hW hH hR hV z hz.1 M)
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | ∀ i,
          |initializationEnvironmentDependentActualHiddenKickScoreFamily n r 5 target v a z i| ≤
            t} ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) goodᶜ +
          (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
            ({z | ∀ i,
              |initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamily
                n r M 5 target v a z i| ≤ t + ε} ∩ good) :=
      measure_finiteFiveAbsBoxEvent_le_measure_compl_add_inter
        (initializationProbabilitySpace n r) good
        (initializationEnvironmentDependentActualHiddenKickScoreFamily n r 5 target v a)
        (initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamily
          n r M 5 target v a) hperturb
    _ ≤ (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) goodᶜ +
          c := add_le_add_right (by simpa only [good, ε] using hcandidate) _
    _ = (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H)ᶜ + c := by
      rfl

/-- A dynamic five-factor covariance certificate and a global target envelope
give the exact environment-selected hidden-score small-box bound. -/
theorem
    measure_initializationEnvironmentDependentActualHiddenKickScoreFamily_finFive_abs_le_of_factors
    {n r : ℕ} (B A W H T V : ℝ) (M : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (htarget : Continuous target) (hvcont : ∀ e j, Continuous (v e j))
    (hvmeas : ∀ j,
      Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2))
    (hn : n ≠ 0) (hcenter : 1 ≤ ((n : ℝ) + 1) * H) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hW : 0 ≤ W) (hH : 0 ≤ H) (hT : 0 ≤ T) (hV : 0 ≤ V)
    (htargetBound : ∀ x, |target x| ≤ T)
    (hsection : ∀ z ∈ initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H,
      ∀ j : Fin 5, ∀ y ∈ Icc (-1 : ℝ) 1,
        |v (outerWeightMatrixEnvironmentTuple n r z) j y| ≤ V)
    {s t : ℝ} (hs : 0 < s)
    (hoffDiagonal : ∀ ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ),
      ∀ i j : Fin 5, i ≠ j →
        (∑ k, outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient n r M 5 ep.1
          ep.2 target v i k *
          outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient n r M 5 ep.1
            ep.2 target v j k) = 0 ∨
        inner ℝ
          (outerWeightNormalProjection r
            (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)
            ((EuclideanSpace.equiv (Fin r) ℝ).symm
              (initializationCoordinateCovectorFamily a i)))
          (outerWeightNormalProjection r
            (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)
            ((EuclideanSpace.equiv (Fin r) ℝ).symm
              (initializationCoordinateCovectorFamily a j))) = 0)
    (hdiagonal : ∀ ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ),
      ∀ i : Fin 5,
        s ^ 2 ≤ (outerWeightVariance r : ℝ) *
          (∑ k, outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient n r M 5
            ep.1 ep.2 target v i k ^ 2) *
          ‖outerWeightNormalProjection r
            (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)
            ((EuclideanSpace.equiv (Fin r) ℝ).symm
              (initializationCoordinateCovectorFamily a i))‖ ^ 2) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∀ i,
        |initializationEnvironmentDependentActualHiddenKickScoreFamily n r 5 target v a z i| ≤ t} ≤
      ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H +
        (∑' p : Fin r × {m : ℕ // 0 < m}, factorialCauchyThresholdTail p.2).toReal) +
        (ENNReal.ofReal ((√(2 * Real.pi) * s)⁻¹) * ENNReal.ofReal
          (2 * (t + initializationFullEntryHiddenTaylorScoreComparisonEnvelope
            n r M A W H (B + T) V))) ^ 5 := by
  let ε := initializationFullEntryHiddenTaylorScoreComparisonEnvelope n r M A W H (B + T) V
  let c : ℝ≥0∞ :=
    (ENNReal.ofReal ((√(2 * Real.pi) * s)⁻¹) * ENNReal.ofReal (2 * (t + ε))) ^ 5
  have hcandidate :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | ∀ i,
          |initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamily
            n r M 5 target v a z i| ≤ t + ε} ≤ c := by
    simpa only [initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamily,
      initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors] using
      (initializationEnvironmentDependentFrozenCandidate_finFive_abs_le
        n r M v htarget hvcont hvmeas (initializationCoordinateCovectorFamily a) hs
        hoffDiagonal hdiagonal)
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | ∀ i,
          |initializationEnvironmentDependentActualHiddenKickScoreFamily n r 5 target v a z i| ≤
            t} ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H)ᶜ + c :=
      measure_initializationEnvironmentDependentActualScore_finFive_abs_le_of_candidate_bound
        B A W H (B + T) V M v a htarget hvcont hcenter hA hW hH (add_nonneg hB hT) hV
        (fun z hz y _ ↦
          fullEntryEvent_abs_initialResidualOffset_le_target_envelope
            B A W H z hz.1 target htargetBound y)
        hsection t hcandidate
    _ ≤ ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H +
          (∑' p : Fin r × {m : ℕ // 0 < m}, factorialCauchyThresholdTail p.2).toReal) + c :=
      add_le_add_left
        (initialization_fullEntryFactorialCauchyHiddenGoodEvent_compl_measure_le_calibrated
          n r B A W H hn hB hA hW hH) _
    _ = ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H +
          (∑' p : Fin r × {m : ℕ // 0 < m}, factorialCauchyThresholdTail p.2).toReal) +
        (ENNReal.ofReal ((√(2 * Real.pi) * s)⁻¹) * ENNReal.ofReal
          (2 * (t + initializationFullEntryHiddenTaylorScoreComparisonEnvelope
            n r M A W H (B + T) V))) ^ 5 := by
      rfl

/-- The preceding dynamic transfer specializes to the literal compactified
chord score.  It charges no extra section event: on the factorial good event,
the full-entry compact fixed-block support supplies the bound by one. -/
theorem measure_initialHiddenKickCompactifiedChordScore_finFive_abs_le_of_dynamic_factors
    {n r : ℕ} (B A W H T : ℝ) (M : ℕ) {target : ℝ → ℝ} (x y : ℝ)
    (a : Fin 5 → Fin r) (htarget : Continuous target) (hn : n ≠ 0)
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hH : 0 ≤ H) (hT : 0 ≤ T) (htargetBound : ∀ z, |target z| ≤ T)
    {s t : ℝ} (hs : 0 < s)
    (hoffDiagonal : ∀ ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ),
      ∀ i j : Fin 5, i ≠ j →
        (∑ k, outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient n r M 5 ep.1
          ep.2 target (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y) i k *
          outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient n r M 5 ep.1 ep.2
            target (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y) j k) = 0 ∨
        inner ℝ
          (outerWeightNormalProjection r
            (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)
            ((EuclideanSpace.equiv (Fin r) ℝ).symm
              (initializationCoordinateCovectorFamily a i)))
          (outerWeightNormalProjection r
            (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)
            ((EuclideanSpace.equiv (Fin r) ℝ).symm
              (initializationCoordinateCovectorFamily a j))) = 0)
    (hdiagonal : ∀ ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ),
      ∀ i : Fin 5,
        s ^ 2 ≤ (outerWeightVariance r : ℝ) *
          (∑ k, outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient n r M 5
            ep.1 ep.2 target (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
              i k ^ 2) *
          ‖outerWeightNormalProjection r
            (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)
            ((EuclideanSpace.equiv (Fin r) ℝ).symm
              (initializationCoordinateCovectorFamily a i))‖ ^ 2) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∀ i,
        |initialHiddenKickCompactifiedChordScore (nonAmplitudeEnvironmentTuple n r z) target
          (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y (a i)| ≤ t} ≤
      ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H +
        (∑' p : Fin r × {m : ℕ // 0 < m}, factorialCauchyThresholdTail p.2).toReal) +
        (ENNReal.ofReal ((√(2 * Real.pi) * s)⁻¹) * ENNReal.ofReal
          (2 * (t + initializationFullEntryHiddenTaylorScoreComparisonEnvelope
            n r M A W H (B + T) 1))) ^ 5 := by
  have hsection : ∀ z ∈ initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H,
      ∀ j : Fin 5, ∀ u ∈ Icc (-1 : ℝ) 1,
        |outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y
          (outerWeightMatrixEnvironmentTuple n r z) j u| ≤ 1 := by
    intro z hz j u _
    have hfrequency : ∀ k, |(decodeInitialization z).1.innerFrequency k| ≤ 1 := by
      apply decodeInitialization_innerFrequency_abs_le_one_of_mem_allInnerFrequencyUnitEvent z
      apply basicEntryUniformSupportEvent_mem_allInnerFrequencyUnitEvent B A W z
      exact fullEntryEvent_mem_basicEntryUniformSupportEvent B A W H z hz.1
    simp only [outerWeightMatrixEnvironmentCompactifiedChordSectionFamily]
    rw [outerWeightMatrixEnvironmentCompactifiedChordSection_apply x y z]
    exact abs_innerKernelCompactifiedChord_le_one (decodeInitialization z).1 (Nat.pos_of_ne_zero hn)
      hfrequency x y u
  have htail :=
    measure_initializationEnvironmentDependentActualHiddenKickScoreFamily_finFive_abs_le_of_factors
      B A W H T 1 M
      (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y) a htarget
      (fun e j ↦ continuous_outerWeightMatrixEnvironmentCompactifiedChordSectionFamily
        n r 5 x y e j)
      (fun j ↦ measurable_outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y j)
      hn hcenter hB hA hW hH hT (by norm_num) htargetBound hsection hs hoffDiagonal hdiagonal
  simpa only [initializationEnvironmentDependentActualScore_eq_compactifiedChordScore] using htail

/-- A dynamic selected-five compactified-score box estimate bounds the full
hidden compactified-score energy small ball.  This is the deterministic
selected-row detector, kept separate from the analytic covariance certificate
that may supply its box premise. -/
theorem measure_initialHiddenKickCompactifiedChordScore_sum_sq_le_of_dynamic_selected_box
    {n r : ℕ} (target : ℝ → ℝ) (x y : ℝ) (a : Fin 5 → Fin r)
    {t : ℝ} (ht : 0 ≤ t) {c : ℝ≥0∞}
    (hbox :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | ∀ i,
          |initialHiddenKickCompactifiedChordScore (nonAmplitudeEnvironmentTuple n r z) target
            (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y (a i)| ≤
            t} ≤ c) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∑ i, (initialHiddenKickCompactifiedChordScore
        (nonAmplitudeEnvironmentTuple n r z) target
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y i) ^ 2 ≤
          t ^ 2} ≤ c := by
  apply measure_sum_sq_le_of_finiteFiveAbsBoxEvent_selected_rows
    (initializationProbabilitySpace n r)
    (fun z i ↦ initialHiddenKickCompactifiedChordScore
      (nonAmplitudeEnvironmentTuple n r z) target
      (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y i)
    a ht
  simpa only [finiteFiveAbsBoxEvent] using hbox

/-- An eventwise dynamic factor certificate transfers to the exact selected
hidden score after charging the certificate-event complement as well as the
factorial hidden-good-event complement. -/
theorem measure_initializationEnvironmentDependentActualScore_finFive_abs_le_of_factors_on
    {n r : ℕ} (B A W H T V : ℝ) (M : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (htarget : Continuous target) (hvcont : ∀ e j, Continuous (v e j))
    (hvmeas : ∀ j,
      Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2))
    (hn : n ≠ 0) (hcenter : 1 ≤ ((n : ℝ) + 1) * H) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hW : 0 ≤ W) (hH : 0 ≤ H) (hT : 0 ≤ T) (hV : 0 ≤ V)
    (htargetBound : ∀ x, |target x| ≤ T)
    (hsection : ∀ z ∈ initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H,
      ∀ j : Fin 5, ∀ y ∈ Icc (-1 : ℝ) 1,
        |v (outerWeightMatrixEnvironmentTuple n r z) j y| ≤ V)
    (E : Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)))
    (hE : MeasurableSet E) {s t : ℝ} (hs : 0 < s)
    (hfactor : HasEnvironmentDependentFrozenCandidateFiveFactorCertificateOn
      n r M target v (initializationCoordinateCovectorFamily a) s E) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∀ i,
        |initializationEnvironmentDependentActualHiddenKickScoreFamily n r 5 target v a z i| ≤ t} ≤
      ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H +
        (∑' p : Fin r × {m : ℕ // 0 < m}, factorialCauchyThresholdTail p.2).toReal) +
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (fun z ↦
            (outerWeightMatrixEnvironmentTuple n r z,
              (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
                n r M z).fst)) Eᶜ +
        (ENNReal.ofReal ((√(2 * Real.pi) * s)⁻¹) * ENNReal.ofReal
          (2 * (t + initializationFullEntryHiddenTaylorScoreComparisonEnvelope
            n r M A W H (B + T) V))) ^ 5 := by
  let ε := initializationFullEntryHiddenTaylorScoreComparisonEnvelope n r M A W H (B + T) V
  let c : ℝ≥0∞ :=
    (ENNReal.ofReal ((√(2 * Real.pi) * s)⁻¹) * ENNReal.ofReal (2 * (t + ε))) ^ 5
  let X := fun z : InitializationCoordinate n r → ℝ ↦
    (outerWeightMatrixEnvironmentTuple n r z,
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
        n r M z).fst)
  have hcandidate :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | ∀ i,
          |initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamily
            n r M 5 target v a z i| ≤ t + ε} ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map X Eᶜ +
          c := by
    simpa only [X, initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamily,
      initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors] using
      (initializationEnvironmentDependentFrozenCandidate_finFive_abs_le_of_factors_on
        n r M v htarget hvcont hvmeas (initializationCoordinateCovectorFamily a) E hE hs hfactor)
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | ∀ i,
          |initializationEnvironmentDependentActualHiddenKickScoreFamily n r 5 target v a z i| ≤
            t} ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H)ᶜ +
          ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
            X Eᶜ + c) :=
      measure_initializationEnvironmentDependentActualScore_finFive_abs_le_of_candidate_bound
        B A W H (B + T) V M v a htarget hvcont hcenter hA hW hH (add_nonneg hB hT) hV
        (fun z hz y _ ↦
          fullEntryEvent_abs_initialResidualOffset_le_target_envelope
            B A W H z hz.1 target htargetBound y)
        hsection t hcandidate
    _ ≤ ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H +
          (∑' p : Fin r × {m : ℕ // 0 < m}, factorialCauchyThresholdTail p.2).toReal) +
          ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
            X Eᶜ + c) :=
      add_le_add_right
        (initialization_fullEntryFactorialCauchyHiddenGoodEvent_compl_measure_le_calibrated
          n r B A W H hn hB hA hW hH) _
    _ = ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H +
          (∑' p : Fin r × {m : ℕ // 0 < m}, factorialCauchyThresholdTail p.2).toReal) +
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (fun z ↦
            (outerWeightMatrixEnvironmentTuple n r z,
              (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
                n r M z).fst)) Eᶜ +
        (ENNReal.ofReal ((√(2 * Real.pi) * s)⁻¹) * ENNReal.ofReal
          (2 * (t + initializationFullEntryHiddenTaylorScoreComparisonEnvelope
            n r M A W H (B + T) V))) ^ 5 := by
      simp only [X, ε, c, add_assoc]

/-- A general covariance-eigenfamily certificate transfers through the exact
environment-selected Taylor comparison.  Unlike the factor theorem above,
this route permits the normal projection to create nonzero off-diagonal
covariances. -/
theorem measure_initializationEnvironmentDependentActualScore_finFive_abs_le_of_covariance_on
    {n r : ℕ} (B A W H T V : ℝ) (M : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (htarget : Continuous target) (hvcont : ∀ e j, Continuous (v e j))
    (hvmeas : ∀ j,
      Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2))
    (hn : n ≠ 0) (hcenter : 1 ≤ ((n : ℝ) + 1) * H) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hW : 0 ≤ W) (hH : 0 ≤ H) (hT : 0 ≤ T) (hV : 0 ≤ V)
    (htargetBound : ∀ x, |target x| ≤ T)
    (hsection : ∀ z ∈ initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H,
      ∀ j : Fin 5, ∀ y ∈ Icc (-1 : ℝ) 1,
        |v (outerWeightMatrixEnvironmentTuple n r z) j y| ≤ V)
    (E : Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)))
    (hE : MeasurableSet E) {sigma t : ℝ}
    (hthreshold : 0 ≤ t + initializationFullEntryHiddenTaylorScoreComparisonEnvelope
      n r M A W H (B + T) V)
    (hsigma : 0 < sigma)
    (hcertificate : HasEnvironmentDependentFrozenCandidateFiveCovarianceCertificateOn
      n r M target v htarget hvmeas (initializationCoordinateCovectorFamily a) sigma E) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∀ i,
        |initializationEnvironmentDependentActualHiddenKickScoreFamily n r 5 target v a z i| ≤ t} ≤
      ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H +
        (∑' p : Fin r × {m : ℕ // 0 < m}, factorialCauchyThresholdTail p.2).toReal) +
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (fun z ↦
            (outerWeightMatrixEnvironmentTuple n r z,
              (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
                n r M z).fst)) Eᶜ +
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal
          (2 * (Real.sqrt (5 : ℝ) *
            (t + initializationFullEntryHiddenTaylorScoreComparisonEnvelope
              n r M A W H (B + T) V)))) ^ 5 := by
  let ε := initializationFullEntryHiddenTaylorScoreComparisonEnvelope n r M A W H (B + T) V
  let X := fun z : InitializationCoordinate n r → ℝ ↦
    (outerWeightMatrixEnvironmentTuple n r z,
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
        n r M z).fst)
  let c : ℝ≥0∞ :=
    (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
      ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) * (t + ε)))) ^ 5
  have hcandidate :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | ∀ i,
          |initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamily
            n r M 5 target v a z i| ≤ t + ε} ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map X Eᶜ +
          c := by
    simpa only [X, ε,
      initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamily,
      initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors] using
      (measure_initializationEnvironmentDependentFrozenCandidate_finFive_abs_le_of_covariance
        n r M v htarget hvcont hvmeas (initializationCoordinateCovectorFamily a)
        E hE (by simpa only [ε] using hthreshold) hsigma hcertificate)
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | ∀ i,
          |initializationEnvironmentDependentActualHiddenKickScoreFamily n r 5 target v a z i| ≤
            t} ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H)ᶜ +
          ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
            X Eᶜ + c) :=
      measure_initializationEnvironmentDependentActualScore_finFive_abs_le_of_candidate_bound
        B A W H (B + T) V M v a htarget hvcont hcenter hA hW hH (add_nonneg hB hT) hV
        (fun z hz y _ ↦
          fullEntryEvent_abs_initialResidualOffset_le_target_envelope
            B A W H z hz.1 target htargetBound y)
        hsection t hcandidate
    _ ≤ ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H +
          (∑' p : Fin r × {m : ℕ // 0 < m}, factorialCauchyThresholdTail p.2).toReal) +
          ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
            X Eᶜ + c) :=
      add_le_add_right
        (initialization_fullEntryFactorialCauchyHiddenGoodEvent_compl_measure_le_calibrated
          n r B A W H hn hB hA hW hH) _
    _ = ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H +
          (∑' p : Fin r × {m : ℕ // 0 < m}, factorialCauchyThresholdTail p.2).toReal) +
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (fun z ↦
            (outerWeightMatrixEnvironmentTuple n r z,
              (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
                n r M z).fst)) Eᶜ +
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal
          (2 * (Real.sqrt (5 : ℝ) *
            (t + initializationFullEntryHiddenTaylorScoreComparisonEnvelope
              n r M A W H (B + T) V)))) ^ 5 := by
      simp only [X, ε, c, add_assoc]

/-- On the existing full-entry event, the compactified chord sections and
frozen residual have deterministic envelopes.  Therefore a single displayed
dynamic covariance determinant lower bound puts the compactified candidate in
the determinant-energy chart; no additional residual-section tail is needed. -/
theorem mem_initializationEnvironmentDependentCompactifiedDetEnergyEvent_of_fullEntry
    {n r : ℕ} (hn : n ≠ 0) (B A W H : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (M : ℕ) (target : RealTrigPolynomial) (x y : ℝ) (a : Fin 5 → Fin r)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    {d T : ℝ}
    (hdet : d ≤ (initializationEnvironmentDependentFrozenCandidateCovarianceMatrix n r M
      target.eval (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
      (initializationCoordinateCovectorFamily a)
      (outerWeightMatrixEnvironmentTuple n r z,
        (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M z).fst)).det)
    (htrace : (outerWeightVariance r : ℝ) * (Real.sqrt (n : ℝ) * A) ^ 2 *
      (B + target.coefficientSum + (n : ℝ) * A) ^ 2 ≤ T / 5) :
    (outerWeightMatrixEnvironmentTuple n r z,
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
        n r M z).fst) ∈
      initializationEnvironmentDependentFrozenCandidateDetEnergyEvent n r M target.eval
        (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
        (initializationCoordinateCovectorFamily a) d T := by
  have houtput := fullEntryEvent_decoded_outputBlock_bounds B A W H z hz
  have hstandardizedCap : 0 ≤ Real.sqrt (n : ℝ) * A :=
    mul_nonneg (Real.sqrt_nonneg _) hA
  apply mem_initializationEnvironmentDependentFrozenCandidateDetEnergyEvent_of_envelopes
    hn r M (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
    target.continuous_eval
    (fun e j ↦ continuous_outerWeightMatrixEnvironmentCompactifiedChordSectionFamily
      n r 5 x y e j)
    a _ hdet hstandardizedCap hB target.coefficientSum_nonneg hA (by norm_num)
  · exact le_rfl
  · unfold outerWeightMatrixEnvironmentOutputBias
    change |z (.outputBias : InitializationCoordinate n r)| ≤ B
    rw [decodeInitialization_outputBias]
    exact houtput.1
  · intro u
    simpa only [Real.norm_eq_abs, coefficientSum] using target.norm_eval_le_coefficient_sum u
  · intro k
    unfold outerWeightMatrixEnvironmentOutputAmplitude
    change |z (.outputAmplitude k : InitializationCoordinate n r)| ≤ A
    rw [decodeInitialization_outputAmplitude]
    exact houtput.2 k
  · intro i u hu
    have hfrequency : ∀ k, |(decodeInitialization z).1.innerFrequency k| ≤ 1 := by
      apply decodeInitialization_innerFrequency_abs_le_one_of_mem_allInnerFrequencyUnitEvent z
      apply basicEntryUniformSupportEvent_mem_allInnerFrequencyUnitEvent B A W z
      exact fullEntryEvent_mem_basicEntryUniformSupportEvent B A W H z hz
    simp only [outerWeightMatrixEnvironmentCompactifiedChordSectionFamily]
    rw [outerWeightMatrixEnvironmentCompactifiedChordSection_apply x y z]
    exact abs_innerKernelCompactifiedChord_le_one (decodeInitialization z).1
      (Nat.pos_of_ne_zero hn) hfrequency x y u
  · simpa using htrace

/-- The compactified covariance-chart failure is charged only to full-entry
failure and the literal dynamic covariance determinant lower tail. -/
theorem measure_map_initializationEnvironmentDependentCompactifiedDetEnergyEvent_compl_le
    {n r : ℕ} (hn : n ≠ 0) (B A W H : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (M : ℕ) (target : RealTrigPolynomial) (x y : ℝ) (a : Fin 5 → Fin r)
    {d T : ℝ}
    (htrace : (outerWeightVariance r : ℝ) * (Real.sqrt (n : ℝ) * A) ^ 2 *
      (B + target.coefficientSum + (n : ℝ) * A) ^ 2 ≤ T / 5) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (fun z ↦
          (outerWeightMatrixEnvironmentTuple n r z,
            (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
              n r M z).fst))
        (initializationEnvironmentDependentFrozenCandidateDetEnergyEvent n r M target.eval
          (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
          (initializationCoordinateCovectorFamily a) d T)ᶜ ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (fullEntryEvent n r B A W H)ᶜ +
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | (initializationEnvironmentDependentFrozenCandidateCovarianceMatrix n r M target.eval
          (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
          (initializationCoordinateCovectorFamily a)
          (outerWeightMatrixEnvironmentTuple n r z,
            (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
              n r M z).fst)).det < d} := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := fun z : InitializationCoordinate n r → ℝ ↦
    (outerWeightMatrixEnvironmentTuple n r z,
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
        n r M z).fst)
  let E := initializationEnvironmentDependentFrozenCandidateDetEnergyEvent n r M target.eval
    (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
    (initializationCoordinateCovectorFamily a) d T
  let D : Set (InitializationCoordinate n r → ℝ) := {z |
    (initializationEnvironmentDependentFrozenCandidateCovarianceMatrix n r M target.eval
      (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
      (initializationCoordinateCovectorFamily a) (X z)).det < d}
  have hX : Measurable X :=
    (measurable_outerWeightMatrixEnvironmentTuple n r).prodMk
      (measurable_fst.comp
        (measurable_initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M))
  have hE : MeasurableSet E := by
    simpa only [E] using
      measurableSet_initializationEnvironmentDependentFrozenCandidateDetEnergyEvent
        n r M (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
        target.continuous_eval
        (fun j ↦ measurable_outerWeightMatrixEnvironmentCompactifiedChordSectionFamily
          n r 5 x y j)
        (initializationCoordinateCovectorFamily a) d T
  change μ.map X Eᶜ ≤ μ (fullEntryEvent n r B A W H)ᶜ + μ D
  rw [Measure.map_apply hX hE.compl]
  calc
    μ (X ⁻¹' Eᶜ) ≤ μ ((fullEntryEvent n r B A W H)ᶜ ∪ D) := by
      apply measure_mono
      intro z hz
      change X z ∉ E at hz
      by_cases hfull : z ∈ fullEntryEvent n r B A W H
      · by_cases hdet : d ≤
          (initializationEnvironmentDependentFrozenCandidateCovarianceMatrix n r M target.eval
            (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
            (initializationCoordinateCovectorFamily a) (X z)).det
        · exact False.elim (hz (by
            simpa only [X, E] using
              mem_initializationEnvironmentDependentCompactifiedDetEnergyEvent_of_fullEntry
                hn B A W H hB hA M target x y a z hfull hdet htrace))
        · apply Set.mem_union_right
          exact not_le.mp hdet
      · exact Set.mem_union_left _ hfull
    _ ≤ μ (fullEntryEvent n r B A W H)ᶜ + μ D := measure_union_le _ _

/-- For compactified chord scores, the conditional covariance route can be
localized to the factorial Taylor good event.  The only non-elementary charge
left is the literal dynamic covariance determinant lower tail; the full-entry
failure occurs once, inside the already-calibrated factorial-good-event
budget. -/
theorem measure_initialHiddenKickCompactifiedChordScore_finFive_abs_le_of_dynamic_det_on_fullEntry
    {n r : ℕ} (B A W H : ℝ) (M : ℕ) (target : RealTrigPolynomial) (x y : ℝ)
    (a : Fin 5 → Fin r) {d T sigma t : ℝ}
    (hn : n ≠ 0) (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (htrace : (outerWeightVariance r : ℝ) * (Real.sqrt (n : ℝ) * A) ^ 2 *
      (B + target.coefficientSum + (n : ℝ) * A) ^ 2 ≤ T / 5)
    (hT : 0 < T) (hsigma : 0 < sigma) (hsigmaSq : sigma ^ 2 ≤ d / T ^ 4)
    (hthreshold : 0 ≤ t + initializationFullEntryHiddenTaylorScoreComparisonEnvelope
      n r M A W H (B + target.coefficientSum) 1) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∀ i,
        |initialHiddenKickCompactifiedChordScore (nonAmplitudeEnvironmentTuple n r z) target.eval
          (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y (a i)| ≤ t} ≤
      ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H +
        (∑' p : Fin r × {m : ℕ // 0 < m}, factorialCauchyThresholdTail p.2).toReal) +
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          {z | (initializationEnvironmentDependentFrozenCandidateCovarianceMatrix n r M target.eval
            (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
            (initializationCoordinateCovectorFamily a)
            (outerWeightMatrixEnvironmentTuple n r z,
              (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
                n r M z).fst)).det < d} +
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal
          (2 * (Real.sqrt (5 : ℝ) *
            (t + initializationFullEntryHiddenTaylorScoreComparisonEnvelope
              n r M A W H (B + target.coefficientSum) 1)))) ^ 5 := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let v := outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y
  let u := initializationCoordinateCovectorFamily a
  let good := initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H
  let E := initializationEnvironmentDependentFrozenCandidateDetEnergyEvent
    n r M target.eval v u d T
  let D : Set (InitializationCoordinate n r → ℝ) := {z |
    (initializationEnvironmentDependentFrozenCandidateCovarianceMatrix n r M target.eval v u
      (outerWeightMatrixEnvironmentTuple n r z,
        (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M z).fst)).det < d}
  let ε := initializationFullEntryHiddenTaylorScoreComparisonEnvelope
    n r M A W H (B + target.coefficientSum) 1
  let c : ℝ≥0∞ :=
    (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
      ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) * (t + ε)))) ^ 5
  have hsection : ∀ z ∈ good, ∀ j : Fin 5, ∀ q ∈ Icc (-1 : ℝ) 1,
      |v (outerWeightMatrixEnvironmentTuple n r z) j q| ≤ 1 := by
    intro z hz j q _
    have hfrequency : ∀ k, |(decodeInitialization z).1.innerFrequency k| ≤ 1 := by
      apply decodeInitialization_innerFrequency_abs_le_one_of_mem_allInnerFrequencyUnitEvent z
      apply basicEntryUniformSupportEvent_mem_allInnerFrequencyUnitEvent B A W z
      exact fullEntryEvent_mem_basicEntryUniformSupportEvent B A W H z hz.1
    dsimp only [v]
    rw [outerWeightMatrixEnvironmentCompactifiedChordSection_apply x y z]
    exact abs_innerKernelCompactifiedChord_le_one (decodeInitialization z).1 (Nat.pos_of_ne_zero hn)
      hfrequency x y q
  have hcertificate : HasEnvironmentDependentFrozenCandidateFiveCovarianceCertificateOn
      n r M target.eval v target.continuous_eval
      (fun j ↦ measurable_outerWeightMatrixEnvironmentCompactifiedChordSectionFamily
        n r 5 x y j) u sigma E := by
    exact hasEnvironmentDependentFrozenCandidateFiveCovarianceCertificateOn_of_det_energy_event
      n r M v target.continuous_eval
      (fun j ↦ measurable_outerWeightMatrixEnvironmentCompactifiedChordSectionFamily
        n r 5 x y j) u hT hsigmaSq
  have hcover : ∀ z ∈ good, z ∈ D ∨
      (outerWeightMatrixEnvironmentTuple n r z,
        (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M z).fst) ∈ E := by
    intro z hz
    by_cases hdet : z ∈ D
    · exact Or.inl hdet
    · right
      apply mem_initializationEnvironmentDependentCompactifiedDetEnergyEvent_of_fullEntry
        hn B A W H hB hA M target x y a z hz.1
      · exact le_of_not_gt (by simpa only [D] using hdet)
      · exact htrace
  have hcandidate : μ
      ({z | ∀ i,
        |initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamily
          n r M 5 target.eval v a z i| ≤ t + ε} ∩ good) ≤ μ D + c := by
    simpa only [μ, v, u, good, E, D, ε, c,
      initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamily,
      initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors] using
      (measure_environmentDependentFrozenCandidate_finFive_abs_inter_le_of_covariance
        n r M v target.continuous_eval
        (fun e j ↦ continuous_outerWeightMatrixEnvironmentCompactifiedChordSectionFamily
          n r 5 x y e j)
        (fun j ↦ measurable_outerWeightMatrixEnvironmentCompactifiedChordSectionFamily
          n r 5 x y j)
        u E
        (measurableSet_initializationEnvironmentDependentFrozenCandidateDetEnergyEvent
          n r M v target.continuous_eval
          (fun j ↦ measurable_outerWeightMatrixEnvironmentCompactifiedChordSectionFamily
            n r 5 x y j) u d T)
        hthreshold hsigma hcertificate good D hcover)
  have htail : μ
      {z | ∀ i,
        |initializationEnvironmentDependentActualHiddenKickScoreFamily n r 5 target.eval v a z i| ≤
          t} ≤ μ goodᶜ + (μ D + c) := by
    simpa only [μ, v, good, ε] using
      (measure_initializationEnvironmentDependentActualScore_finFive_abs_le_of_candidate_bound_inter
        B A W H (B + target.coefficientSum) 1 M v a target.continuous_eval
        (fun e j ↦ continuous_outerWeightMatrixEnvironmentCompactifiedChordSectionFamily
          n r 5 x y e j)
        hcenter hA hW hH (add_nonneg hB target.coefficientSum_nonneg) (by norm_num)
        (fun z hz q _ ↦
          fullEntryEvent_abs_initialResidualOffset_le_target_envelope B A W H z hz.1 target
            (fun s ↦ by
              simpa only [Real.norm_eq_abs, coefficientSum] using
                target.norm_eval_le_coefficient_sum s) q)
        hsection t hcandidate)
  have hgood : μ goodᶜ ≤ ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H +
      (∑' p : Fin r × {m : ℕ // 0 < m}, factorialCauchyThresholdTail p.2).toReal) := by
    simpa only [μ, good] using
      initialization_fullEntryFactorialCauchyHiddenGoodEvent_compl_measure_le_calibrated
        n r B A W H hn hB hA hW hH
  have hfinal : μ
      {z | ∀ i,
        |initializationEnvironmentDependentActualHiddenKickScoreFamily n r 5 target.eval v a z i| ≤
          t} ≤ ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H +
        (∑' p : Fin r × {m : ℕ // 0 < m}, factorialCauchyThresholdTail p.2).toReal) +
          μ D + c := by
    calc
      μ {z | ∀ i,
        |initializationEnvironmentDependentActualHiddenKickScoreFamily n r 5 target.eval v a z i| ≤
          t} ≤ μ goodᶜ + (μ D + c) := htail
      _ ≤ ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H +
          (∑' p : Fin r × {m : ℕ // 0 < m}, factorialCauchyThresholdTail p.2).toReal) +
          (μ D + c) := add_le_add_right hgood _
      _ = ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H +
          (∑' p : Fin r × {m : ℕ // 0 < m}, factorialCauchyThresholdTail p.2).toReal) +
          μ D + c := by rw [add_assoc]
  simpa only [μ, v, u, D, c,
    initializationEnvironmentDependentActualScore_eq_compactifiedChordScore] using hfinal

end

end MMNNTrain
