import MMNNTrain.Initialization.EntryEvent.InitializationAllOuterWeightTails
import MMNNTrain.Initialization.EntryKick.Output.InitializationFirstKickQuadraticRemainderBound
import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenQuadraticConcreteEnergyEvent

/-!
The outer-weight charge in the concrete hidden-quadratic energy event.

For five deterministic point-kernel sections, the existing pointwise
quadratic-coefficient estimate turns the coefficient-energy trace into a
finite outer-weight maximum event.  This gives a genuine probability charge
for the third condition of the concrete event.  It does not estimate the
linear row-Gram determinant or its trace, which remain distinct analytic
questions.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- The literal trace threshold obtained by bounding every selected
outer-weight entry by `W`.  Keeping the finite sum unevaluated avoids an
unnecessary cardinality normalization in the probability ledger. -/
def sourceInitialHiddenKickQuadraticInnerKernelEnergyTraceBound (n : ℕ) (W : ℝ) : ℝ :=
  (Real.sqrt (n : ℝ))⁻¹ ^ 2 / 2 *
    (5 * (n : ℝ) + ∑ _j : Fin 5, ∑ _k : Fin n, ∑ _l : Fin n, (2 * W) ^ 2)

/-- A uniform outer-weight envelope bounds the literal coefficient-energy
trace for five point-kernel score sections. -/
theorem sourceInitialHiddenKickQuadraticEnergyMajorantMatrix_trace_le_of_innerKernel_outerWeight
    {n r : ℕ} (hn : n ≠ 0) (fixed : FixedParameters n r) (x : Fin 5 → ℝ)
    (a : Fin 5 → Fin r) (e : NonAmplitudeEnvironment n r) {W : ℝ} (hW : 0 ≤ W)
    (houter : ∀ l i, |initialOuterWeightFromEnvironment e l i| ≤ W) :
    (sourceInitialHiddenKickQuadraticEnergyMajorantMatrix
      (fun j ↦ innerKernel fixed (x j)) a e).trace ≤
      sourceInitialHiddenKickQuadraticInnerKernelEnergyTraceBound n W := by
  rw [sourceInitialHiddenKickQuadraticEnergyMajorantMatrix_trace_eq]
  unfold sourceInitialHiddenKickQuadraticInnerKernelEnergyTraceBound
  apply mul_le_mul_of_nonneg_left
  · refine add_le_add_right ?_ (5 * (n : ℝ))
    apply Finset.sum_le_sum
    intro j _
    apply Finset.sum_le_sum
    intro k _
    apply Finset.sum_le_sum
    intro l _
    rw [show sourceInitialHiddenKickQuadraticCoefficientMatrix
        (fun j ↦ innerKernel fixed (x j)) a e j l k =
          initialHiddenKickScoreQuadraticCoefficient e (innerKernel fixed (x j)) (a j) l k by
      rfl, ← sq_abs]
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (by norm_num) hW)).mpr
    calc
      |initialHiddenKickScoreQuadraticCoefficient e (innerKernel fixed (x j)) (a j) l k| ≤
          2 * |initialOuterWeightFromEnvironment e k (a j)| :=
        abs_initialHiddenKickScoreQuadraticCoefficient_innerKernel_le hn e fixed (x j) (a j) l k
      _ ≤ 2 * W := mul_le_mul_of_nonneg_left (houter k (a j)) (by norm_num)
  · positivity

/-- Outside the finite initialized outer-weight maximum tail, the induced
non-amplitude environment satisfies the point-kernel energy-trace bound. -/
theorem sourceInitialHiddenKickQuadraticEnergyMajorantMatrix_trace_le_of_not_mem_outerWeightTail
    {n r : ℕ} (hn : n ≠ 0) (fixed : FixedParameters n r) (x : Fin 5 → ℝ)
    (a : Fin 5 → Fin r) {W : ℝ} (hW : 0 ≤ W) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∉ outerWeightMatrixAbsTailEvent n r W) :
    (sourceInitialHiddenKickQuadraticEnergyMajorantMatrix
      (fun j ↦ innerKernel fixed (x j)) a (nonAmplitudeEnvironmentTuple n r z)).trace ≤
      sourceInitialHiddenKickQuadraticInnerKernelEnergyTraceBound n W := by
  apply sourceInitialHiddenKickQuadraticEnergyMajorantMatrix_trace_le_of_innerKernel_outerWeight
    hn fixed x a _ hW
  intro l i
  rw [initialOuterWeightFromEnvironment_nonAmplitudeEnvironmentTuple]
  apply (lt_of_not_ge ?_).le
  intro hle
  apply hz
  exact (mem_outerWeightMatrixAbsTailEvent_iff n r W z).mpr ⟨l, i, hle⟩

/-- The point-kernel energy-trace good set is measurable in the exposed
non-amplitude environment. -/
theorem measurableSet_sourceInitialHiddenKickQuadraticInnerKernelEnergyTraceGoodEvent
    {n r : ℕ} (fixed : FixedParameters n r) (x : Fin 5 → ℝ) (a : Fin 5 → Fin r) (W : ℝ) :
    MeasurableSet {e : NonAmplitudeEnvironment n r |
      (sourceInitialHiddenKickQuadraticEnergyMajorantMatrix
        (fun j ↦ innerKernel fixed (x j)) a e).trace ≤
        sourceInitialHiddenKickQuadraticInnerKernelEnergyTraceBound n W} := by
  apply measurableSet_le
  exact measurable_sourceInitialHiddenKickQuadraticEnergyMajorantMatrix_trace
    (fun j ↦ innerKernel fixed (x j)) a
      (fun j ↦ (continuous_innerKernel_right fixed (x j)).measurable)
  exact measurable_const

/-- The complement of the point-kernel energy-trace event is charged by the
already implemented finite outer-weight Gaussian maximum tail. -/
theorem measureReal_map_sourceInitialHiddenKickQuadraticInnerKernelEnergyTraceGoodEvent_compl_le
    {n r : ℕ} (hn : n ≠ 0) (fixed : FixedParameters n r) (x : Fin 5 → ℝ)
    (a : Fin 5 → Fin r) {W : ℝ} (hW : 0 ≤ W) :
    ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (nonAmplitudeEnvironmentTuple n r)).real
      {e : NonAmplitudeEnvironment n r |
        (sourceInitialHiddenKickQuadraticEnergyMajorantMatrix
          (fun j ↦ innerKernel fixed (x j)) a e).trace ≤
          sourceInitialHiddenKickQuadraticInnerKernelEnergyTraceBound n W}ᶜ ≤
      ∑ _k : Fin n, ∑ _i : Fin r,
        2 * Real.exp (-W ^ 2 / (2 * (outerWeightVariance r : ℝ))) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let E : Set (NonAmplitudeEnvironment n r) := {e |
    (sourceInitialHiddenKickQuadraticEnergyMajorantMatrix
      (fun j ↦ innerKernel fixed (x j)) a e).trace ≤
        sourceInitialHiddenKickQuadraticInnerKernelEnergyTraceBound n W}
  let tail : Set (InitializationCoordinate n r → ℝ) := outerWeightMatrixAbsTailEvent n r W
  have hEnvironment : Measurable (nonAmplitudeEnvironmentTuple n r) := by
    unfold nonAmplitudeEnvironmentTuple
    exact measurable_pi_lambda _ fun j ↦ measurable_pi_apply (j : InitializationCoordinate n r)
  have hE : MeasurableSet E := by
    dsimp only [E]
    exact measurableSet_sourceInitialHiddenKickQuadraticInnerKernelEnergyTraceGoodEvent fixed x a W
  have hsubset : (nonAmplitudeEnvironmentTuple n r) ⁻¹' Eᶜ ⊆ tail := by
    intro z hz
    change ¬ (sourceInitialHiddenKickQuadraticEnergyMajorantMatrix
      (fun j ↦ innerKernel fixed (x j)) a (nonAmplitudeEnvironmentTuple n r z)).trace ≤
        sourceInitialHiddenKickQuadraticInnerKernelEnergyTraceBound n W at hz
    by_contra htail
    exact hz
      (sourceInitialHiddenKickQuadraticEnergyMajorantMatrix_trace_le_of_not_mem_outerWeightTail
        hn fixed x a hW z htail)
  change (μ.map (nonAmplitudeEnvironmentTuple n r)).real Eᶜ ≤ _
  change (μ.map (nonAmplitudeEnvironmentTuple n r) Eᶜ).toReal ≤ _
  rw [Measure.map_apply hEnvironment hE.compl]
  calc
    (μ ((nonAmplitudeEnvironmentTuple n r) ⁻¹' Eᶜ)).toReal ≤ (μ tail).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsubset)
    _ ≤ ∑ _k : Fin n, ∑ _i : Fin r,
        2 * Real.exp (-W ^ 2 / (2 * (outerWeightVariance r : ℝ))) := by
      simpa only [μ, tail, Measure.real] using
        initialization_outerWeight_matrix_absTail_measure_le n r hW

/-- For five point-kernel sections, the concrete event's energy failure has
an explicit initialized outer-weight-tail charge.  The determinant and
linear row-Gram trace remain as separate visible charges. -/
theorem measureReal_map_sourceInitialHiddenKickQuadraticConcreteEnergyEvent_compl_le
    {n r : ℕ} (target : ℝ → ℝ) (fixed : FixedParameters n r) (x : Fin 5 → ℝ)
    (a : Fin 5 → Fin r) (d T : ℝ) {W : ℝ} (hn : n ≠ 0) (hW : 0 ≤ W) :
    ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (nonAmplitudeEnvironmentTuple n r)).real
      (sourceInitialHiddenKickQuadraticConcreteEnergyEvent target
        (fun j ↦ innerKernel fixed (x j)) a d T
        (sourceInitialHiddenKickQuadraticInnerKernelEnergyTraceBound n W))ᶜ ≤
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r)).real
        (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGramDetEvent target
          (fun j ↦ innerKernel fixed (x j)) a d)ᶜ +
        ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (nonAmplitudeEnvironmentTuple n r)).real
          {e : NonAmplitudeEnvironment n r |
            (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target
              (fun j ↦ innerKernel fixed (x j)) a e).trace ≤ T}ᶜ +
          ∑ _k : Fin n, ∑ _i : Fin r,
            2 * Real.exp (-W ^ 2 / (2 * (outerWeightVariance r : ℝ))) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let ν : Measure (NonAmplitudeEnvironment n r) := μ.map (nonAmplitudeEnvironmentTuple n r)
  let D : Set (NonAmplitudeEnvironment n r) :=
    sourceInitialHiddenKickQuadraticLiteralLinearizationRowGramDetEvent target
      (fun j ↦ innerKernel fixed (x j)) a d
  let R : Set (NonAmplitudeEnvironment n r) := {e |
    (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target
      (fun j ↦ innerKernel fixed (x j)) a e).trace ≤ T}
  let E : Set (NonAmplitudeEnvironment n r) := {e |
    (sourceInitialHiddenKickQuadraticEnergyMajorantMatrix
      (fun j ↦ innerKernel fixed (x j)) a e).trace ≤
        sourceInitialHiddenKickQuadraticInnerKernelEnergyTraceBound n W}
  have hsubset : (D ∩ R ∩ E)ᶜ ⊆ (Dᶜ ∪ Rᶜ) ∪ Eᶜ := by
    intro e he
    simp only [Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_union] at he ⊢
    tauto
  have henergy : ν.real Eᶜ ≤ ∑ _k : Fin n, ∑ _i : Fin r,
      2 * Real.exp (-W ^ 2 / (2 * (outerWeightVariance r : ℝ))) := by
    simpa only [ν, μ, E] using
      measureReal_map_sourceInitialHiddenKickQuadraticInnerKernelEnergyTraceGoodEvent_compl_le
        hn fixed x a hW
  change ν.real (D ∩ R ∩ E)ᶜ ≤ ν.real Dᶜ + ν.real Rᶜ + _
  calc
    ν.real (D ∩ R ∩ E)ᶜ ≤ ν.real ((Dᶜ ∪ Rᶜ) ∪ Eᶜ) := measureReal_mono hsubset
    _ ≤ ν.real (Dᶜ ∪ Rᶜ) + ν.real Eᶜ := measureReal_union_le _ _
    _ ≤ (ν.real Dᶜ + ν.real Rᶜ) + ν.real Eᶜ := by
      exact add_le_add_left (measureReal_union_le _ _) (ν.real Eᶜ)
    _ ≤ ν.real Dᶜ + ν.real Rᶜ +
        ∑ _k : Fin n, ∑ _i : Fin r,
          2 * Real.exp (-W ^ 2 / (2 * (outerWeightVariance r : ℝ))) := by
      calc
        (ν.real Dᶜ + ν.real Rᶜ) + ν.real Eᶜ =
            ν.real Dᶜ + (ν.real Rᶜ + ν.real Eᶜ) :=
          add_assoc _ _ _
        _ ≤ ν.real Dᶜ + (ν.real Rᶜ +
            ∑ _k : Fin n, ∑ _i : Fin r,
              2 * Real.exp (-W ^ 2 / (2 * (outerWeightVariance r : ℝ)))) :=
          add_le_add_right (add_le_add_right henergy (ν.real Rᶜ)) (ν.real Dᶜ)
        _ = (ν.real Dᶜ + ν.real Rᶜ) +
            ∑ _k : Fin n, ∑ _i : Fin r,
              2 * Real.exp (-W ^ 2 / (2 * (outerWeightVariance r : ℝ))) :=
          (add_assoc _ _ _).symm

end

end MMNNTrain
