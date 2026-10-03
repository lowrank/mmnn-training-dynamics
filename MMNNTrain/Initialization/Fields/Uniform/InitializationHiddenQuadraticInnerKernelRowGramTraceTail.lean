import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryCompactifiedSectionMesh
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryFactorialCauchyHiddenGoodEventFailure
import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenQuadraticInnerKernelEnergyTraceTail
import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenQuadraticQuantitativeRankMargin

/-!
The linear row-Gram trace charge for point-kernel hidden-kick scores.

The five linear-score rows are not independent: they share the residual
offset, which depends on all initialized outer features.  We therefore do not
apply a rowwise Hoeffding argument.  Instead, full entry bounds every linear
coefficient deterministically, and the already compiled finite Gaussian
full-entry failure bounds the complement of the induced trace event.  This
leaves the row-Gram determinant as a separate, genuinely lower-tail problem.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- The finite row-Gram trace threshold obtained from the pointwise bounds
`|residual offset| ≤ R`, `|outer weight| ≤ W`, and `|inner kernel| ≤ 2`. -/
def sourceInitialHiddenKickQuadraticInnerKernelRowGramTraceBound
    (n : ℕ) (R W : ℝ) : ℝ :=
  ∑ _j : Fin 5, ∑ _k : Fin n,
    ((Real.sqrt (n : ℝ))⁻¹ * (2 * R * W)) ^ 2

private theorem abs_initialHiddenResponseFeature_le_abs_initialOuterWeight_for_rowGramTrace
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (k : Fin n) (i : Fin r) (y : ℝ) :
    |initialHiddenResponseFeature e k i y| ≤ |initialOuterWeightFromEnvironment e k i| := by
  unfold initialHiddenResponseFeature
  rw [abs_mul]
  calc
    |Real.cos (initialOuterPhaseFromEnvironment e k y)| *
        |initialOuterWeightFromEnvironment e k i| ≤
        1 * |initialOuterWeightFromEnvironment e k i| :=
      mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)
    _ = |initialOuterWeightFromEnvironment e k i| := by ring

/-- On full entry, one point-kernel linear score coefficient has the uniform
envelope `2 (B + T) W`. -/
theorem abs_initialHiddenKickScoreLinearCoefficient_innerKernel_le_of_fullEntry
    {n r : ℕ} (hn : n ≠ 0) (fixed : FixedParameters n r) (u : ℝ) (i : Fin r)
    (B A W H : ℝ) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H) (target : ℝ → ℝ) {T : ℝ}
    (hB : 0 ≤ B) (hW : 0 ≤ W) (htargetBound : ∀ y, |target y| ≤ T) (k : Fin n) :
    |initialHiddenKickScoreLinearCoefficient (nonAmplitudeEnvironmentTuple n r z) target
      (innerKernel fixed u) i k| ≤ 2 * (B + T) * W := by
  have hT : 0 ≤ T := (abs_nonneg (target 0)).trans (htargetBound 0)
  have hBT : 0 ≤ B + T := add_nonneg hB hT
  have hresidual (y : ℝ) :
      |initialResidualOffset (nonAmplitudeEnvironmentTuple n r z) target y| ≤ B + T :=
    fullEntryEvent_abs_initialResidualOffset_le_target_envelope
      B A W H z hz target htargetBound y
  have hresponse (y : ℝ) :
      |initialHiddenResponseFeature (nonAmplitudeEnvironmentTuple n r z) k i y| ≤ W := by
    calc
      |initialHiddenResponseFeature (nonAmplitudeEnvironmentTuple n r z) k i y| ≤
          |initialOuterWeightFromEnvironment (nonAmplitudeEnvironmentTuple n r z) k i| :=
        abs_initialHiddenResponseFeature_le_abs_initialOuterWeight_for_rowGramTrace _ _ _ _
      _ = |(decodeInitialization z).1.outerWeight k i| := by
        rw [initialOuterWeightFromEnvironment_nonAmplitudeEnvironmentTuple]
      _ ≤ W := fullEntryEvent_decoded_outerWeight_bounds B A W H z hz k i
  unfold initialHiddenKickScoreLinearCoefficient
  apply abs_integral_normalizedIntervalMeasure_le_of_abs_le
  intro y
  simp only [abs_mul]
  calc
    |initialResidualOffset (nonAmplitudeEnvironmentTuple n r z) target y| *
        |initialHiddenResponseFeature (nonAmplitudeEnvironmentTuple n r z) k i y| *
          |innerKernel fixed u y| =
        |initialResidualOffset (nonAmplitudeEnvironmentTuple n r z) target y| *
          (|initialHiddenResponseFeature (nonAmplitudeEnvironmentTuple n r z) k i y| *
            |innerKernel fixed u y|) := by ring
    _ ≤ (B + T) *
        (|initialHiddenResponseFeature (nonAmplitudeEnvironmentTuple n r z) k i y| *
          |innerKernel fixed u y|) :=
      mul_le_mul_of_nonneg_right (hresidual y)
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ ≤ (B + T) * (W * |innerKernel fixed u y|) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hresponse y) (abs_nonneg _)) hBT
    _ ≤ (B + T) * (W * 2) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (abs_innerKernel_le_two fixed (Nat.pos_of_ne_zero hn) u y) hW) hBT
    _ = 2 * (B + T) * W := by ring

/-- Full entry bounds the trace of the literal five-score point-kernel
linearization.  No determinant lower bound is claimed. -/
theorem sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram_trace_le_of_fullEntry
    {n r : ℕ} (hn : n ≠ 0) (fixed : FixedParameters n r) (x : Fin 5 → ℝ)
    (a : Fin 5 → Fin r) (B A W H : ℝ) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H) (target : ℝ → ℝ) {T : ℝ}
    (hB : 0 ≤ B) (hW : 0 ≤ W) (htargetBound : ∀ y, |target y| ≤ T) :
    (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target
      (fun j ↦ innerKernel fixed (x j)) a (nonAmplitudeEnvironmentTuple n r z)).trace ≤
      sourceInitialHiddenKickQuadraticInnerKernelRowGramTraceBound n (B + T) W := by
  rw [sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram_trace_eq_sum_sq]
  unfold sourceInitialHiddenKickQuadraticInnerKernelRowGramTraceBound
  apply Finset.sum_le_sum
  intro j _
  apply Finset.sum_le_sum
  intro k _
  have hscale : 0 ≤ (Real.sqrt (n : ℝ))⁻¹ :=
    inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hcoefficient :
      |initialHiddenKickScoreLinearCoefficient (nonAmplitudeEnvironmentTuple n r z) target
        (innerKernel fixed (x j)) (a j) k| ≤ 2 * (B + T) * W :=
    abs_initialHiddenKickScoreLinearCoefficient_innerKernel_le_of_fullEntry
      hn fixed (x j) (a j) B A W H z hz target hB hW htargetBound k
  have hentry :
      |sourceInitialHiddenKickQuadraticLiteralLinearizationMatrix target
        (fun j ↦ innerKernel fixed (x j)) a (nonAmplitudeEnvironmentTuple n r z) j k| ≤
        (Real.sqrt (n : ℝ))⁻¹ * (2 * (B + T) * W) := by
    rw [sourceInitialHiddenKickQuadraticLiteralLinearizationMatrix, abs_mul,
      abs_of_nonneg hscale]
    exact mul_le_mul_of_nonneg_left hcoefficient hscale
  calc
    (sourceInitialHiddenKickQuadraticLiteralLinearizationMatrix target
      (fun j ↦ innerKernel fixed (x j)) a (nonAmplitudeEnvironmentTuple n r z) j k) ^ 2 =
        |sourceInitialHiddenKickQuadraticLiteralLinearizationMatrix target
          (fun j ↦ innerKernel fixed (x j)) a (nonAmplitudeEnvironmentTuple n r z) j k| ^ 2 := by
      rw [sq_abs]
    _ ≤ ((Real.sqrt (n : ℝ))⁻¹ * (2 * (B + T) * W)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hentry 2

/-- The point-kernel linear row-Gram trace good event is measurable in the
non-amplitude environment. -/
theorem measurableSet_sourceInitialHiddenKickQuadraticInnerKernelRowGramTraceGoodEvent
    {n r : ℕ} (target : ℝ → ℝ) (fixed : FixedParameters n r) (x : Fin 5 → ℝ)
    (a : Fin 5 → Fin r) (R W : ℝ) (htarget : Measurable target) :
    MeasurableSet {e : NonAmplitudeEnvironment n r |
      (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target
        (fun j ↦ innerKernel fixed (x j)) a e).trace ≤
        sourceInitialHiddenKickQuadraticInnerKernelRowGramTraceBound n R W} := by
  apply measurableSet_le
  have htrace : Measurable (fun e : NonAmplitudeEnvironment n r ↦
      (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target
        (fun j ↦ innerKernel fixed (x j)) a e).trace) := by
    rw [show (fun e : NonAmplitudeEnvironment n r ↦
      (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target
        (fun j ↦ innerKernel fixed (x j)) a e).trace) =
        fun e ↦ ∑ j : Fin 5, ∑ k : Fin n,
          (sourceInitialHiddenKickQuadraticLiteralLinearizationMatrix target
            (fun j ↦ innerKernel fixed (x j)) a e j k) ^ 2 by
      funext e
      exact sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram_trace_eq_sum_sq
        target (fun j ↦ innerKernel fixed (x j)) a e]
    apply Finset.measurable_sum
    intro j _
    apply Finset.measurable_sum
    intro k _
    exact (measurable_sourceInitialHiddenKickQuadraticLiteralLinearizationMatrix_apply
      target (fun j ↦ innerKernel fixed (x j)) a htarget
        (fun j ↦ (continuous_innerKernel_right fixed (x j)).measurable) j k).pow_const 2
  exact htrace
  exact measurable_const

/-- The trace-event failure under the non-amplitude pushforward is contained
in the full-entry failure under the original initialization law. -/
theorem
measureReal_map_sourceInitialHiddenKickQuadraticInnerKernelRowGramTraceGoodEvent_compl_le_fullEntry
    {n r : ℕ} (hn : n ≠ 0) (target : ℝ → ℝ) (fixed : FixedParameters n r)
    (x : Fin 5 → ℝ) (a : Fin 5 → Fin r) (B A W H : ℝ) {T : ℝ}
    (htarget : Continuous target) (hB : 0 ≤ B) (hW : 0 ≤ W)
    (htargetBound : ∀ y, |target y| ≤ T) :
    ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (nonAmplitudeEnvironmentTuple n r)).real
      {e : NonAmplitudeEnvironment n r |
        (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target
          (fun j ↦ innerKernel fixed (x j)) a e).trace ≤
          sourceInitialHiddenKickQuadraticInnerKernelRowGramTraceBound n (B + T) W}ᶜ ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (fullEntryEvent n r B A W H)ᶜ := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let R : Set (NonAmplitudeEnvironment n r) := {e |
    (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target
      (fun j ↦ innerKernel fixed (x j)) a e).trace ≤
        sourceInitialHiddenKickQuadraticInnerKernelRowGramTraceBound n (B + T) W}
  have hEnvironment : Measurable (nonAmplitudeEnvironmentTuple n r) := by
    unfold nonAmplitudeEnvironmentTuple
    exact measurable_pi_lambda _ fun j ↦ measurable_pi_apply (j : InitializationCoordinate n r)
  have hR : MeasurableSet R := by
    dsimp only [R]
    exact measurableSet_sourceInitialHiddenKickQuadraticInnerKernelRowGramTraceGoodEvent
      target fixed x a (B + T) W htarget.measurable
  have hsubset : (nonAmplitudeEnvironmentTuple n r) ⁻¹' Rᶜ ⊆
      (fullEntryEvent n r B A W H)ᶜ := by
    intro z hz
    simp only [Set.mem_preimage, Set.mem_compl_iff] at hz ⊢
    intro hfull
    exact hz
      (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram_trace_le_of_fullEntry
        hn fixed x a B A W H z hfull target hB hW htargetBound)
  change (μ.map (nonAmplitudeEnvironmentTuple n r)).real Rᶜ ≤ μ.real (fullEntryEvent n r B A W H)ᶜ
  change (μ.map (nonAmplitudeEnvironmentTuple n r) Rᶜ).toReal ≤
    (μ (fullEntryEvent n r B A W H)ᶜ).toReal
  rw [Measure.map_apply hEnvironment hR.compl]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsubset)

/-- The preceding trace failure has the existing explicit finite-coordinate
Gaussian full-entry charge. -/
theorem
    measureReal_map_sourceInitialHiddenKickQuadraticInnerKernelRowGramTraceGoodEvent_compl_le
    {n r : ℕ} (hn : n ≠ 0) (target : ℝ → ℝ) (fixed : FixedParameters n r)
    (x : Fin 5 → ℝ) (a : Fin 5 → Fin r) (B A W H : ℝ) {T : ℝ}
    (htarget : Continuous target) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (htargetBound : ∀ y, |target y| ≤ T) :
    ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (nonAmplitudeEnvironmentTuple n r)).real
      {e : NonAmplitudeEnvironment n r |
        (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target
          (fun j ↦ innerKernel fixed (x j)) a e).trace ≤
          sourceInitialHiddenKickQuadraticInnerKernelRowGramTraceBound n (B + T) W}ᶜ ≤
      fullEntryGaussianFailureBudget n r B A W H := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have hmap :=
measureReal_map_sourceInitialHiddenKickQuadraticInnerKernelRowGramTraceGoodEvent_compl_le_fullEntry
      hn target fixed x a B A W H htarget hB hW htargetBound
  have hlower : 1 - fullEntryGaussianFailureBudget n r B A W H ≤
      μ.real (fullEntryEvent n r B A W H) := by
    simpa only [μ] using
      (initialization_fullEntry_measure_lower_bound_calibrated n r hB hA hW hH)
  have hcomplement : μ.real (fullEntryEvent n r B A W H) +
      μ.real (fullEntryEvent n r B A W H)ᶜ = 1 :=
    probReal_add_probReal_compl (measurableSet_fullEntryEvent n r B A W H)
  have htail : μ.real (fullEntryEvent n r B A W H)ᶜ ≤
      fullEntryGaussianFailureBudget n r B A W H := by
    change μ.real (fullEntryEvent n r B A W H)ᶜ ≤ _
    linarith
  exact hmap.trans (by simpa only [μ] using htail)

/-- For point-kernel sections, the concrete-energy event has an explicit
linear trace charge as well as the existing quadratic-energy charge.  The
only remaining non-amplitude probability term is its row-Gram determinant
failure. -/
theorem
    measureReal_map_sourceInitialHiddenKickQuadraticConcreteEnergyEvent_compl_le_of_fullEntryTrace
    {n r : ℕ} (hn : n ≠ 0) (target : ℝ → ℝ) (fixed : FixedParameters n r)
    (x : Fin 5 → ℝ) (a : Fin 5 → Fin r) (d B A W H : ℝ) {T : ℝ}
    (htarget : Continuous target) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (htargetBound : ∀ y, |target y| ≤ T) :
    ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (nonAmplitudeEnvironmentTuple n r)).real
      (sourceInitialHiddenKickQuadraticConcreteEnergyEvent target
        (fun j ↦ innerKernel fixed (x j)) a d
        (sourceInitialHiddenKickQuadraticInnerKernelRowGramTraceBound n (B + T) W)
        (sourceInitialHiddenKickQuadraticInnerKernelEnergyTraceBound n W))ᶜ ≤
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r)).real
        (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGramDetEvent target
          (fun j ↦ innerKernel fixed (x j)) a d)ᶜ +
        fullEntryGaussianFailureBudget n r B A W H +
          ∑ _k : Fin n, ∑ _i : Fin r,
            2 * Real.exp (-W ^ 2 / (2 * (outerWeightVariance r : ℝ))) := by
  have hconcrete := measureReal_map_sourceInitialHiddenKickQuadraticConcreteEnergyEvent_compl_le
    target fixed x a d
      (sourceInitialHiddenKickQuadraticInnerKernelRowGramTraceBound n (B + T) W) hn hW
  have htrace :=
    measureReal_map_sourceInitialHiddenKickQuadraticInnerKernelRowGramTraceGoodEvent_compl_le
      hn target fixed x a B A W H htarget hB hA hW hH htargetBound
  calc
    ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (nonAmplitudeEnvironmentTuple n r)).real
      (sourceInitialHiddenKickQuadraticConcreteEnergyEvent target
        (fun j ↦ innerKernel fixed (x j)) a d
        (sourceInitialHiddenKickQuadraticInnerKernelRowGramTraceBound n (B + T) W)
        (sourceInitialHiddenKickQuadraticInnerKernelEnergyTraceBound n W))ᶜ ≤
        ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (nonAmplitudeEnvironmentTuple n r)).real
          (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGramDetEvent target
            (fun j ↦ innerKernel fixed (x j)) a d)ᶜ +
          ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
            (nonAmplitudeEnvironmentTuple n r)).real
            {e : NonAmplitudeEnvironment n r |
              (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target
                (fun j ↦ innerKernel fixed (x j)) a e).trace ≤
                sourceInitialHiddenKickQuadraticInnerKernelRowGramTraceBound n (B + T) W}ᶜ +
            ∑ _k : Fin n, ∑ _i : Fin r,
              2 * Real.exp (-W ^ 2 / (2 * (outerWeightVariance r : ℝ))) :=
      hconcrete
    _ ≤ ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r)).real
        (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGramDetEvent target
          (fun j ↦ innerKernel fixed (x j)) a d)ᶜ +
        fullEntryGaussianFailureBudget n r B A W H +
          ∑ _k : Fin n, ∑ _i : Fin r,
            2 * Real.exp (-W ^ 2 / (2 * (outerWeightVariance r : ℝ))) := by
      exact add_le_add_left (add_le_add_right htrace _) _

/-- On full entry, the same outer-weight envelope controls both the literal
linear row-Gram trace and the quadratic coefficient-energy trace.  Therefore
the full concrete-event failure has no separate outer-weight-tail charge. -/
theorem
    measureReal_map_sourceInitialHiddenKickQuadraticConcreteEnergyEvent_compl_le_det_add_fullEntry
    {n r : ℕ} (hn : n ≠ 0) (target : ℝ → ℝ) (fixed : FixedParameters n r)
    (x : Fin 5 → ℝ) (a : Fin 5 → Fin r) (d B A W H : ℝ) {T : ℝ}
    (htarget : Continuous target) (hB : 0 ≤ B) (hW : 0 ≤ W)
    (htargetBound : ∀ y, |target y| ≤ T) :
    ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (nonAmplitudeEnvironmentTuple n r)).real
      (sourceInitialHiddenKickQuadraticConcreteEnergyEvent target
        (fun j ↦ innerKernel fixed (x j)) a d
        (sourceInitialHiddenKickQuadraticInnerKernelRowGramTraceBound n (B + T) W)
        (sourceInitialHiddenKickQuadraticInnerKernelEnergyTraceBound n W))ᶜ ≤
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r)).real
        (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGramDetEvent target
          (fun j ↦ innerKernel fixed (x j)) a d)ᶜ +
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          (fullEntryEvent n r B A W H)ᶜ := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let D : Set (NonAmplitudeEnvironment n r) :=
    sourceInitialHiddenKickQuadraticLiteralLinearizationRowGramDetEvent target
      (fun j ↦ innerKernel fixed (x j)) a d
  let E : Set (NonAmplitudeEnvironment n r) :=
    sourceInitialHiddenKickQuadraticConcreteEnergyEvent target
      (fun j ↦ innerKernel fixed (x j)) a d
      (sourceInitialHiddenKickQuadraticInnerKernelRowGramTraceBound n (B + T) W)
      (sourceInitialHiddenKickQuadraticInnerKernelEnergyTraceBound n W)
  have hEnvironment : Measurable (nonAmplitudeEnvironmentTuple n r) := by
    unfold nonAmplitudeEnvironmentTuple
    exact measurable_pi_lambda _ fun j ↦ measurable_pi_apply (j : InitializationCoordinate n r)
  have hD : MeasurableSet D := by
    dsimp only [D]
    exact measurableSet_sourceInitialHiddenKickQuadraticLiteralLinearizationRowGramDetEvent
      target (fun j ↦ innerKernel fixed (x j)) a d htarget.measurable
        (fun j ↦ (continuous_innerKernel_right fixed (x j)).measurable)
  have hE : MeasurableSet E := by
    dsimp only [E]
    exact measurableSet_sourceInitialHiddenKickQuadraticConcreteEnergyEvent
      target (fun j ↦ innerKernel fixed (x j)) a d
        (sourceInitialHiddenKickQuadraticInnerKernelRowGramTraceBound n (B + T) W)
        (sourceInitialHiddenKickQuadraticInnerKernelEnergyTraceBound n W)
        htarget.measurable (fun j ↦ (continuous_innerKernel_right fixed (x j)).measurable)
  have hsubset : (nonAmplitudeEnvironmentTuple n r) ⁻¹' Eᶜ ⊆
      (nonAmplitudeEnvironmentTuple n r) ⁻¹' Dᶜ ∪ (fullEntryEvent n r B A W H)ᶜ := by
    intro z hz
    by_cases hdet : nonAmplitudeEnvironmentTuple n r z ∈ D
    · by_cases hfull : z ∈ fullEntryEvent n r B A W H
      · exfalso
        apply hz
        have htrace :
            (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target
              (fun j ↦ innerKernel fixed (x j)) a (nonAmplitudeEnvironmentTuple n r z)).trace ≤
              sourceInitialHiddenKickQuadraticInnerKernelRowGramTraceBound n (B + T) W :=
          sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram_trace_le_of_fullEntry
            hn fixed x a B A W H z hfull target hB hW htargetBound
        have henergy :
            (sourceInitialHiddenKickQuadraticEnergyMajorantMatrix
              (fun j ↦ innerKernel fixed (x j)) a (nonAmplitudeEnvironmentTuple n r z)).trace ≤
              sourceInitialHiddenKickQuadraticInnerKernelEnergyTraceBound n W := by
          apply
            sourceInitialHiddenKickQuadraticEnergyMajorantMatrix_trace_le_of_innerKernel_outerWeight
            hn fixed x a _ hW
          intro l i
          rw [initialOuterWeightFromEnvironment_nonAmplitudeEnvironmentTuple]
          exact fullEntryEvent_decoded_outerWeight_bounds B A W H z hfull l i
        change nonAmplitudeEnvironmentTuple n r z ∈ E
        change (nonAmplitudeEnvironmentTuple n r z ∈ D ∧ _) ∧ _
        exact ⟨⟨hdet, htrace⟩, henergy⟩
      · exact Or.inr hfull
    · exact Or.inl hdet
  change (μ.map (nonAmplitudeEnvironmentTuple n r) Eᶜ).toReal ≤
    (μ.map (nonAmplitudeEnvironmentTuple n r) Dᶜ).toReal +
      (μ (fullEntryEvent n r B A W H)ᶜ).toReal
  rw [Measure.map_apply hEnvironment hE.compl, Measure.map_apply hEnvironment hD.compl]
  calc
    (μ ((nonAmplitudeEnvironmentTuple n r) ⁻¹' Eᶜ)).toReal ≤
        (μ ((nonAmplitudeEnvironmentTuple n r) ⁻¹' Dᶜ ∪ (fullEntryEvent n r B A W H)ᶜ)).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsubset)
    _ ≤ (μ ((nonAmplitudeEnvironmentTuple n r) ⁻¹' Dᶜ)).toReal +
        (μ (fullEntryEvent n r B A W H)ᶜ).toReal :=
      measureReal_union_le _ _

/-- The concrete five-score point-kernel event is therefore charged only by
the literal row-Gram determinant failure and the finite full-entry budget. -/
theorem
    measureReal_map_sourceInitialHiddenKickQuadraticConcreteEnergyEvent_compl_le_det_add_budget
    {n r : ℕ} (hn : n ≠ 0) (target : ℝ → ℝ) (fixed : FixedParameters n r)
    (x : Fin 5 → ℝ) (a : Fin 5 → Fin r) (d B A W H : ℝ) {T : ℝ}
    (htarget : Continuous target) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (htargetBound : ∀ y, |target y| ≤ T) :
    ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (nonAmplitudeEnvironmentTuple n r)).real
      (sourceInitialHiddenKickQuadraticConcreteEnergyEvent target
        (fun j ↦ innerKernel fixed (x j)) a d
        (sourceInitialHiddenKickQuadraticInnerKernelRowGramTraceBound n (B + T) W)
        (sourceInitialHiddenKickQuadraticInnerKernelEnergyTraceBound n W))ᶜ ≤
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r)).real
        (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGramDetEvent target
          (fun j ↦ innerKernel fixed (x j)) a d)ᶜ +
        fullEntryGaussianFailureBudget n r B A W H := by
  have hfailure :=
    measureReal_map_sourceInitialHiddenKickQuadraticConcreteEnergyEvent_compl_le_det_add_fullEntry
      hn target fixed x a d B A W H htarget hB hW htargetBound
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have hlower : 1 - fullEntryGaussianFailureBudget n r B A W H ≤
      μ.real (fullEntryEvent n r B A W H) := by
    simpa only [μ] using
      (initialization_fullEntry_measure_lower_bound_calibrated n r hB hA hW hH)
  have hcomplement : μ.real (fullEntryEvent n r B A W H) +
      μ.real (fullEntryEvent n r B A W H)ᶜ = 1 :=
    probReal_add_probReal_compl (measurableSet_fullEntryEvent n r B A W H)
  have htail : μ.real (fullEntryEvent n r B A W H)ᶜ ≤
      fullEntryGaussianFailureBudget n r B A W H := by
    linarith
  calc
    _ ≤ ((initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r)).real
          (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGramDetEvent target
            (fun j ↦ innerKernel fixed (x j)) a d)ᶜ +
        μ.real (fullEntryEvent n r B A W H)ᶜ := by
      simpa only [μ] using hfailure
    _ ≤ _ := add_le_add_right htail _

end

end MMNNTrain
