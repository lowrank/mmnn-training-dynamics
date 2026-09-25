import MMNNTrain.InitializationPointScoreSampleMeasurability
import MMNNTrain.InitializationHiddenQuadraticPointKernelRowFactorization
import MMNNTrain.InitializationHiddenQuadraticPointKernelDeterminantTail
import MMNNTrain.ConditionalKernelTailIntegrationOnEvent

/-!
# Conditional row-Gram law for the sample-selected point kernel

The inner kernel is selected by the common environment before the complete
outer rows are sampled. This module identifies the exact row-Gram observable
with the complete-row fiber model for that environment-selected kernel.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

/-- A literal linear point-score coefficient remains measurable when its
inner-kernel test is selected by the same raw initialization sample. -/
theorem measurable_initializationSelectedPointScoreLinearCoefficient
    {n r : ℕ} (target : ℝ → ℝ) (htarget : Measurable target)
    (x : ℝ) (i : Fin r) (k : Fin n) :
    Measurable (fun z : InitializationCoordinate n r → ℝ ↦
      initialHiddenKickScoreLinearCoefficient (nonAmplitudeEnvironmentTuple n r z)
        target (innerKernel (decodeInitialization z).1 x) i k) := by
  let _ : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  have he : Measurable (nonAmplitudeEnvironmentTuple n r) := by
    unfold nonAmplitudeEnvironmentTuple
    exact measurable_pi_lambda _ fun j ↦
      measurable_pi_apply (j : InitializationCoordinate n r)
  have hoffset : Measurable (fun zy : (InitializationCoordinate n r → ℝ) × ℝ ↦
      initialResidualOffset (nonAmplitudeEnvironmentTuple n r zy.1) target zy.2) := by
    unfold initialResidualOffset
    exact (measurable_initialOutputBiasFromEnvironment.comp
      (he.comp measurable_fst)).sub (htarget.comp measurable_snd)
  have hresponse : Measurable (fun zy : (InitializationCoordinate n r → ℝ) × ℝ ↦
      initialHiddenResponseFeature (nonAmplitudeEnvironmentTuple n r zy.1) k i zy.2) := by
    simpa only [Function.comp_def] using
      (measurable_uncurry_initialHiddenResponseFeature k i).comp
        ((he.comp measurable_fst).prodMk measurable_snd)
  have hintegrand : Measurable (fun zy : (InitializationCoordinate n r → ℝ) × ℝ ↦
      initialResidualOffset (nonAmplitudeEnvironmentTuple n r zy.1) target zy.2 *
        initialHiddenResponseFeature (nonAmplitudeEnvironmentTuple n r zy.1) k i zy.2 *
          innerKernel (decodeInitialization zy.1).1 x zy.2) :=
    (hoffset.mul hresponse).mul (measurable_initializationPointKernel_joint x)
  change Measurable (fun z : InitializationCoordinate n r → ℝ ↦
    ∫ y, initialResidualOffset (nonAmplitudeEnvironmentTuple n r z) target y *
      initialHiddenResponseFeature (nonAmplitudeEnvironmentTuple n r z) k i y *
        innerKernel (decodeInitialization z).1 x y ∂normalizedIntervalMeasure)
  exact hintegrand.stronglyMeasurable.integral_prod_right'.measurable

/-- The actual sample-selected five-point linearization row Gram. -/
def initializationSelectedPointKernelRowGram {n r : ℕ}
    (target : ℝ → ℝ) (x : Fin 5 → ℝ) (a : Fin 5 → Fin r)
    (z : InitializationCoordinate n r → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target
    (fun j ↦ innerKernel (decodeInitialization z).1 (x j)) a
    (nonAmplitudeEnvironmentTuple n r z)

/-- The sample-selected row Gram is measurable. -/
theorem measurable_initializationSelectedPointKernelRowGram
    {n r : ℕ} (target : ℝ → ℝ) (htarget : Measurable target)
    (x : Fin 5 → ℝ) (a : Fin 5 → Fin r) :
    Measurable (initializationSelectedPointKernelRowGram target x a :
      (InitializationCoordinate n r → ℝ) → Matrix (Fin 5) (Fin 5) ℝ) := by
  have hM : Measurable (fun z : InitializationCoordinate n r → ℝ ↦
      sourceInitialHiddenKickQuadraticLiteralLinearizationMatrix target
        (fun j ↦ innerKernel (decodeInitialization z).1 (x j)) a
        (nonAmplitudeEnvironmentTuple n r z)) := by
    refine measurable_pi_lambda _ fun j ↦ measurable_pi_lambda _ fun k ↦ ?_
    exact measurable_const.mul
      (measurable_initializationSelectedPointScoreLinearCoefficient
        target htarget (x j) (a j) k)
  change Measurable (fun z : InitializationCoordinate n r → ℝ ↦
    (sourceInitialHiddenKickQuadraticLiteralLinearizationMatrix target
      (fun j ↦ innerKernel (decodeInitialization z).1 (x j)) a
      (nonAmplitudeEnvironmentTuple n r z)) *
      (sourceInitialHiddenKickQuadraticLiteralLinearizationMatrix target
        (fun j ↦ innerKernel (decodeInitialization z).1 (x j)) a
        (nonAmplitudeEnvironmentTuple n r z)).transpose)
  exact Measurable.matrix_mul _ _ hM (Measurable.matrix_transpose _ hM)

#print axioms measurable_initializationSelectedPointKernelRowGram

/-- Reassembling complete outer rows identifies the sample-selected kernel
with the common-environment-selected kernel in the existing row factorization. -/
theorem initializationSelectedPointKernelRowGram_reassembly_eq_fiber
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (rows : Fin n → ℝ × (Fin r → ℝ)) (target : ℝ → ℝ)
    (x : Fin 5 → ℝ) (a : Fin 5 → Fin r) :
    initializationSelectedPointKernelRowGram target x a
        (outerFeatureMatrixReassembly n r e rows) =
      outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram
        e target (pointKernelExposedFixed e) x a rows := by
  have hv : (fun j ↦ innerKernel
      (decodeInitialization (outerFeatureMatrixReassembly n r e rows)).1 (x j)) =
      fun j ↦ innerKernel (pointKernelExposedFixed e) (x j) := by
    funext j y
    rw [innerKernel_decoded_eq_pointKernelExposedFixed,
      outerFeatureMatrixEnvironmentTuple_outerFeatureMatrixReassembly]
  unfold initializationSelectedPointKernelRowGram
  rw [hv]
  exact sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram_outerFeatureMatrixReassembly_eq
    e rows target (pointKernelExposedFixed e) x a

/-- The raw selected row Gram is the row-factorized observable at its actual
common environment and complete outer rows. -/
theorem initializationSelectedPointKernelRowGram_eq_fiber
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ)
    (target : ℝ → ℝ) (x : Fin 5 → ℝ) (a : Fin 5 → Fin r) :
    initializationSelectedPointKernelRowGram target x a z =
      outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram
        (outerFeatureMatrixEnvironmentTuple n r z) target
        (pointKernelExposedFixed (outerFeatureMatrixEnvironmentTuple n r z)) x a
        (initializationOuterFeatureMatrix n r z) := by
  rw [← outerFeatureMatrixReassembly_environment_rows_eq z]
  exact initializationSelectedPointKernelRowGram_reassembly_eq_fiber
    (outerFeatureMatrixEnvironmentTuple n r z) (initializationOuterFeatureMatrix n r z)
    target x a

/-- The row-factorized observable with an environment-selected inner kernel
is jointly measurable in the common environment and complete outer rows. -/
theorem measurable_uncurry_selectedPointKernelFiberRowGram
    {n r : ℕ} (target : ℝ → ℝ) (htarget : Measurable target)
    (x : Fin 5 → ℝ) (a : Fin 5 → Fin r) :
    Measurable (fun p : ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) × (Fin n → ℝ × (Fin r → ℝ)) ↦
      outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram
        p.1 target (pointKernelExposedFixed p.1) x a p.2) := by
  have h := (measurable_initializationSelectedPointKernelRowGram target htarget x a).comp
    (measurable_outerFeatureMatrixReassembly n r)
  convert h using 1
  funext p
  exact (initializationSelectedPointKernelRowGram_reassembly_eq_fiber
    p.1 p.2 target x a).symm

/-- The actual sample-selected point-kernel row Gram has the exact
environment-conditional product law of complete outer rows. -/
theorem initializationSelectedPointKernelRowGram_hasCondDistrib
    (n r : ℕ) (target : ℝ → ℝ) (htarget : Measurable target)
    (x : Fin 5 → ℝ) (a : Fin 5 → Fin r) :
    HasCondDistrib (initializationSelectedPointKernelRowGram target x a)
      (outerFeatureMatrixEnvironmentTuple n r)
      ((Kernel.id ×ₖ Kernel.const
        ((Finset.univ \ initializationOuterFeatureCoordinates n r :
          Finset (InitializationCoordinate n r)) → ℝ)
        (outerFeatureMatrixFiberRowMeasure n r)).map
        (fun p ↦ outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram
          p.1 target (pointKernelExposedFixed p.1) x a p.2))
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) := by
  rw [show (initializationSelectedPointKernelRowGram target x a :
      (InitializationCoordinate n r → ℝ) → Matrix (Fin 5) (Fin 5) ℝ) =
      fun z ↦ outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram
        (outerFeatureMatrixEnvironmentTuple n r z) target
        (pointKernelExposedFixed (outerFeatureMatrixEnvironmentTuple n r z)) x a
        (initializationOuterFeatureMatrix n r z) from by
          funext z
          exact initializationSelectedPointKernelRowGram_eq_fiber z target x a]
  unfold outerFeatureMatrixFiberRowMeasure
  rw [← initialization_outerFeatureMatrix_map_eq_pi_rowPair n r]
  exact IndepFun.hasCondDistrib_parametric_map
    (initialization_outerFeatureMatrix_indepFun_environment n r)
    (by
      unfold outerFeatureMatrixEnvironmentTuple
      exact measurable_pi_lambda _ fun q ↦
        measurable_pi_apply (q : InitializationCoordinate n r))
    (measurable_initializationOuterFeatureMatrix n r)
    _ (measurable_uncurry_selectedPointKernelFiberRowGram target htarget x a)

#print axioms initializationSelectedPointKernelRowGram_hasCondDistrib

/-- Evaluation of the selected-kernel conditional law is the product-row law
mapped through the existing factorized row Gram at the selected kernel. -/
theorem selectedPointKernelRowGramConditionalKernel_apply
    (n r : ℕ) (target : ℝ → ℝ) (htarget : Measurable target)
    (x : Fin 5 → ℝ) (a : Fin 5 → Fin r)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) :
    ((Kernel.id ×ₖ Kernel.const
      ((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ)
      (outerFeatureMatrixFiberRowMeasure n r)).map
      (fun p ↦ outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram
        p.1 target (pointKernelExposedFixed p.1) x a p.2)) e =
      (outerFeatureMatrixFiberRowMeasure n r).map
        (fun rows ↦ outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram
          e target (pointKernelExposedFixed e) x a rows) := by
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsProbabilityMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  rw [Kernel.map_apply _
    (measurable_uncurry_selectedPointKernelFiberRowGram target htarget x a),
    Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod]
  have hmk : Measurable (Prod.mk e : (Fin n → ℝ × (Fin r → ℝ)) →
      ((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) × (Fin n → ℝ × (Fin r → ℝ))) :=
    measurable_const.prodMk measurable_id
  rw [Measure.map_map
    (measurable_uncurry_selectedPointKernelFiberRowGram target htarget x a) hmk]
  rfl

#print axioms selectedPointKernelRowGramConditionalKernel_apply

/-- A fiberwise selected-kernel determinant tail transports to the literal
sample-selected row Gram, charging the bad common-environment event once. -/
theorem measure_initializationSelectedPointKernelRowGram_det_lt_le_of_fiber_on
    (n r : ℕ) (target : ℝ → ℝ) (htarget : Measurable target)
    (x : Fin 5 → ℝ) (a : Fin 5 → Fin r) (d : ℝ)
    (E : Set ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)) (hE : MeasurableSet E)
    {failure : ℝ≥0∞}
    (hfiber : ∀ e ∈ E,
      (outerFeatureMatrixFiberRowMeasure n r)
        {rows | (outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram
          e target (pointKernelExposedFixed e) x a rows).det < d} ≤ failure) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | (initializationSelectedPointKernelRowGram target x a z).det < d} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (outerFeatureMatrixEnvironmentTuple n r) Eᶜ + failure := by
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsProbabilityMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  let B : Set (Matrix (Fin 5) (Fin 5) ℝ) := {G | G.det < d}
  have hdet : Measurable (fun G : Matrix (Fin 5) (Fin 5) ℝ ↦ G.det) := by
    simp_rw [Matrix.det_apply']
    apply Finset.measurable_sum
    intro sigma _
    exact measurable_const.mul <|
      Finset.measurable_prod _ fun i _ ↦
        (measurable_pi_apply i).comp (measurable_pi_apply (sigma i))
  have hB : MeasurableSet B := measurableSet_lt hdet measurable_const
  let f := fun p : ((Finset.univ \ initializationOuterFeatureCoordinates n r :
    Finset (InitializationCoordinate n r)) → ℝ) × (Fin n → ℝ × (Fin r → ℝ)) ↦
      outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram
        p.1 target (pointKernelExposedFixed p.1) x a p.2
  have hkernel (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) (he : e ∈ E) :
      ((Kernel.id ×ₖ Kernel.const
        ((Finset.univ \ initializationOuterFeatureCoordinates n r :
          Finset (InitializationCoordinate n r)) → ℝ)
        (outerFeatureMatrixFiberRowMeasure n r)).map f) e B ≤ failure := by
    rw [show ((Kernel.id ×ₖ Kernel.const
        ((Finset.univ \ initializationOuterFeatureCoordinates n r :
          Finset (InitializationCoordinate n r)) → ℝ)
        (outerFeatureMatrixFiberRowMeasure n r)).map f) e =
        (outerFeatureMatrixFiberRowMeasure n r).map
          (fun rows ↦ outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram
            e target (pointKernelExposedFixed e) x a rows) from
      selectedPointKernelRowGramConditionalKernel_apply n r target htarget x a e]
    have hg : Measurable (fun rows : Fin n → ℝ × (Fin r → ℝ) ↦
        outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram
          e target (pointKernelExposedFixed e) x a rows) := by
      simpa only [Function.comp_def, id_eq] using
        (measurable_uncurry_selectedPointKernelFiberRowGram target htarget x a).comp
          (measurable_const.prodMk measurable_id)
    rw [Measure.map_apply hg hB]
    exact hfiber e he
  have hcond := initializationSelectedPointKernelRowGram_hasCondDistrib
    n r target htarget x a
  have htail := HasCondDistrib.measure_preimage_le_measure_map_compl_add_of_forall_on
    hcond hE hB hkernel
  simpa only [B, Set.preimage_ofPred_eq] using htail

#print axioms measure_initializationSelectedPointKernelRowGram_det_lt_le_of_fiber_on

/-- The concrete complete-row Hoeffding estimate applies to the actual
sample-selected point kernel once its truncated fiber mean has a stable
determinant floor on a measurable common-environment event. -/
theorem measure_initializationSelectedPointKernelRowGram_det_lt_le_of_truncatedFiberMargin
    {n r : ℕ} (hn : n ≠ 0) (target : ℝ → ℝ) (htarget : Measurable target)
    (x : Fin 5 → ℝ) (a : Fin 5 → Fin r) (R W rho d : ℝ)
    (E : Set ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ))
    (hE : MeasurableSet E) (hW : 0 ≤ W) (hrho : 0 ≤ rho)
    (hresidual : ∀ e ∈ E, ∀ y,
      |outerFeatureMatrixFiberInitialResidualOffset e target y| ≤ R)
    (hmargin : ∀ e ∈ E, ∀ G : Matrix (Fin 5) (Fin 5) ℝ,
      (∀ i j, |G i j -
        outerFeatureMatrixFiberPointScoreTruncatedMeanMatrix e target
          (pointKernelExposedFixed e) x a W i j| ≤ rho) → d ≤ G.det) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | (initializationSelectedPointKernelRowGram target x a z).det < d} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (outerFeatureMatrixEnvironmentTuple n r) Eᶜ +
        ENNReal.ofReal
          ((∑ _k : Fin n, ∑ _i : Fin r,
            2 * Real.exp (-W ^ 2 / (2 * (outerWeightVariance r : ℝ)))) +
            50 * Real.exp (-rho ^ 2 /
              (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance
                (-outerFeatureMatrixFiberPointScoreGramEntryEnvelope n R W)
                (outerFeatureMatrixFiberPointScoreGramEntryEnvelope n R W)))) := by
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsProbabilityMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  let c : ℝ :=
    (∑ _k : Fin n, ∑ _i : Fin r,
      2 * Real.exp (-W ^ 2 / (2 * (outerWeightVariance r : ℝ)))) +
      50 * Real.exp (-rho ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance
          (-outerFeatureMatrixFiberPointScoreGramEntryEnvelope n R W)
          (outerFeatureMatrixFiberPointScoreGramEntryEnvelope n R W)))
  have hfiber : ∀ e ∈ E,
      (outerFeatureMatrixFiberRowMeasure n r)
        {rows | (outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram
          e target (pointKernelExposedFixed e) x a rows).det < d} ≤ ENNReal.ofReal c := by
    intro e he
    let bad : Set (Fin n → ℝ × (Fin r → ℝ)) := {rows |
      (outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram
        e target (pointKernelExposedFixed e) x a rows).det < d}
    have hsubset : bad ⊆ finiteFiveGramEntryDeviationBadEvent
        (fun rows ↦ outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram
          e target (pointKernelExposedFixed e) x a rows)
        (outerFeatureMatrixFiberPointScoreTruncatedMeanMatrix e target
          (pointKernelExposedFixed e) x a W) rho :=
      finiteFivePointScoreDeterminantBad_subset_truncatedDeviation
        e target (pointKernelExposedFixed e) x a W rho d (hmargin e he)
    have hreal : (outerFeatureMatrixFiberRowMeasure n r).real bad ≤ c := by
      calc
        (outerFeatureMatrixFiberRowMeasure n r).real bad ≤
            (outerFeatureMatrixFiberRowMeasure n r).real
              (finiteFiveGramEntryDeviationBadEvent
                (fun rows ↦ outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram
                  e target (pointKernelExposedFixed e) x a rows)
                (outerFeatureMatrixFiberPointScoreTruncatedMeanMatrix e target
                  (pointKernelExposedFixed e) x a W) rho) :=
          measureReal_mono hsubset (measure_ne_top _ _)
        _ ≤ c := by
          simpa only [c] using
            measureReal_outerFeatureMatrixFiberPointScoreDeviationBadEvent_le
              hn e target (pointKernelExposedFixed e) x a R W rho
              (hresidual e he) hW htarget hrho
    change (outerFeatureMatrixFiberRowMeasure n r) bad ≤ ENNReal.ofReal c
    have hfinite : (outerFeatureMatrixFiberRowMeasure n r) bad ≠ ∞ := measure_ne_top _ _
    rw [← ENNReal.ofReal_toReal hfinite]
    exact ENNReal.ofReal_le_ofReal (by simpa only [Measure.real] using hreal)
  simpa only [c] using
    measure_initializationSelectedPointKernelRowGram_det_lt_le_of_fiber_on
      n r target htarget x a d E hE hfiber

#print axioms
  measure_initializationSelectedPointKernelRowGram_det_lt_le_of_truncatedFiberMargin

end

end MMNNTrain
