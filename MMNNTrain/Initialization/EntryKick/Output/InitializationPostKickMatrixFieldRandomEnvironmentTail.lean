import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickMatrixFieldFixedSiteGaussianTail
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationNonAmplitudeAmplitudeReconstruction
import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenQuadraticPointKernelRowGramConditionalTailTransport

/-!
# Fixed-site initialized matrix-field tail in random outer environments

The complete non-amplitude environment contains the random outer rows and
phases, but is independent of the initialized amplitude vector.  At a
deterministic site and direction, the exact conditional law is therefore the
frozen-environment Gaussian amplitude field.  The fixed-site tail integrates
over any measurable environment event on which its scalar variance proxy is
controlled.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- Outer rows extracted from the complete non-amplitude environment. -/
def postKickMatrixEnvironmentOuterWeight {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (k : Fin n) (i : Fin r) : ℝ :=
  e ⟨.outerWeight k i, by simp [initializationOutputAmplitudeCoordinates]⟩

/-- Outer phases extracted from the same environment. -/
def postKickMatrixEnvironmentOuterBias {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (k : Fin n) : ℝ :=
  e ⟨.outerBias k, by simp [initializationOutputAmplitudeCoordinates]⟩

/-- The frozen-environment matrix-field projection, linear in the physical
initialized output-amplitude vector. -/
def postKickMatrixEnvironmentAmplitudeField {n r : ℕ}
    (site direction : Fin r → ℝ) (e : NonAmplitudeEnvironment n r)
    (a : Fin n → ℝ) : ℝ :=
  postKickAnchoredMatrixFieldQuadratic
    (postKickMatrixEnvironmentOuterWeight e)
    (postKickMatrixEnvironmentOuterBias e) site direction a

theorem measurable_uncurry_postKickMatrixEnvironmentAmplitudeField
    {n r : ℕ} (site direction : Fin r → ℝ) :
    Measurable (fun ea : NonAmplitudeEnvironment n r × (Fin n → ℝ) ↦
      postKickMatrixEnvironmentAmplitudeField site direction ea.1 ea.2) := by
  unfold postKickMatrixEnvironmentAmplitudeField
    postKickAnchoredMatrixFieldQuadratic
    postKickMatrixEnvironmentOuterWeight postKickMatrixEnvironmentOuterBias
  fun_prop

/-- The exact conditional kernel of the fixed-site matrix field given all
non-amplitude initialization coordinates. -/
def postKickMatrixEnvironmentAmplitudeFieldKernel {n r : ℕ}
    (site direction : Fin r → ℝ) : Kernel (NonAmplitudeEnvironment n r) ℝ :=
  ((Kernel.id ×ₖ Kernel.const (NonAmplitudeEnvironment n r)
    ((initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOutputAmplitudeVector n r))).map
      (fun ea : NonAmplitudeEnvironment n r × (Fin n → ℝ) ↦
        postKickMatrixEnvironmentAmplitudeField site direction ea.1 ea.2))

/-- Conditioning on random outer rows and phases leaves the physical
Gaussian amplitude law intact at a deterministic site and direction. -/
theorem postKickMatrixEnvironmentAmplitudeField_hasCondDistrib
    (n r : ℕ) (site direction : Fin r → ℝ) :
    HasCondDistrib
      (fun sample : InitializationCoordinate n r → ℝ ↦
        postKickMatrixEnvironmentAmplitudeField site direction
          (nonAmplitudeEnvironmentTuple n r sample)
          (initializationOutputAmplitudeVector n r sample))
      (nonAmplitudeEnvironmentTuple n r)
      (postKickMatrixEnvironmentAmplitudeFieldKernel site direction)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  have hEnv : Measurable (nonAmplitudeEnvironmentTuple n r) := by
    unfold nonAmplitudeEnvironmentTuple
    exact measurable_pi_lambda _ fun j ↦ measurable_pi_apply _
  have hAmp : Measurable (initializationOutputAmplitudeVector n r) := by
    change Measurable (fun z : InitializationCoordinate n r → ℝ ↦
      fun k ↦ z (.outputAmplitude k))
    exact measurable_pi_lambda _ fun k ↦ measurable_pi_apply _
  simpa only [postKickMatrixEnvironmentAmplitudeFieldKernel] using
    IndepFun.hasCondDistrib_parametric_map
      (initialization_outputAmplitudeVector_indepFun_nonAmplitudeEnvironmentTuple n r)
      hEnv hAmp
      (fun ea : NonAmplitudeEnvironment n r × (Fin n → ℝ) ↦
        postKickMatrixEnvironmentAmplitudeField site direction ea.1 ea.2)
      (measurable_uncurry_postKickMatrixEnvironmentAmplitudeField site direction)

/-- The conditioned field is literally the initialized matrix field with
the sampled outer rows, phases, and output amplitudes. -/
theorem postKickMatrixEnvironmentAmplitudeField_actual_eq
    {n r : ℕ} (site direction : Fin r → ℝ)
    (sample : InitializationCoordinate n r → ℝ) :
    postKickMatrixEnvironmentAmplitudeField site direction
        (nonAmplitudeEnvironmentTuple n r sample)
        (initializationOutputAmplitudeVector n r sample) =
      postKickAnchoredMatrixFieldQuadratic
        (decodeInitialization sample).1.outerWeight
        (decodeInitialization sample).1.outerBias site direction
        (initializationOutputAmplitudeVector n r sample) := by
  rfl

/-- A fixed-site Gaussian tail integrates through the random outer-row and
phase environment.  The only exceptional charge is the complement of the
measurable scalar-variance event; `hproxyTail` is a deterministic bound on
the explicit frozen-environment Gaussian exponent, not a probabilistic
conditional-tail premise. -/
theorem postKickInitializedMatrixField_randomEnvironment_absTail_measure_le
    (n r : ℕ) (site direction : Fin r → ℝ)
    (E : Set (NonAmplitudeEnvironment n r)) (hE : MeasurableSet E)
    (t q : ℝ) (ht : 0 ≤ t) (hq : 0 ≤ q)
    (hproxyTail : ∀ e ∈ E,
      2 * Real.exp (-t ^ 2 /
        (2 * (postKickInitializedMatrixFieldVarianceProxy
          (postKickMatrixEnvironmentOuterWeight e)
          (postKickMatrixEnvironmentOuterBias e) site direction : ℝ))) ≤ q) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
        {sample | t ≤ |postKickAnchoredMatrixFieldQuadratic
          (decodeInitialization sample).1.outerWeight
          (decodeInitialization sample).1.outerBias site direction
          (initializationOutputAmplitudeVector n r sample)|} ≤
      ((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (nonAmplitudeEnvironmentTuple n r)) Eᶜ + ENNReal.ofReal q := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := nonAmplitudeEnvironmentTuple n r
  let Y := initializationOutputAmplitudeVector n r
  let κ : Kernel (NonAmplitudeEnvironment n r) (Fin n → ℝ) :=
    Kernel.const _ (μ.map Y)
  let S : Set (NonAmplitudeEnvironment n r × (Fin n → ℝ)) :=
    {ea | t ≤ |postKickMatrixEnvironmentAmplitudeField site direction ea.1 ea.2|}
  have hS : MeasurableSet S := by
    have hfield : Measurable (fun ea : NonAmplitudeEnvironment n r × (Fin n → ℝ) ↦
        postKickMatrixEnvironmentAmplitudeField site direction ea.1 ea.2) :=
      measurable_uncurry_postKickMatrixEnvironmentAmplitudeField site direction
    exact measurableSet_le measurable_const (continuous_abs.measurable.comp hfield)
  have hAmp : Measurable (initializationOutputAmplitudeVector n r) := by
    change Measurable (fun z : InitializationCoordinate n r → ℝ ↦
      fun k ↦ z (.outputAmplitude k))
    exact measurable_pi_lambda _ fun k ↦ measurable_pi_apply _
  let _ : IsProbabilityMeasure μ := by
    dsimp only [μ]
    infer_instance
  let _ : IsProbabilityMeasure
      (μ.map Y) :=
    Measure.isProbabilityMeasure_map hAmp.aemeasurable
  let _ : IsMarkovKernel κ := by
    dsimp only [κ]
    infer_instance
  let _ : IsSFiniteKernel κ := by infer_instance
  have hcond : HasCondDistrib Y X κ μ := by
    simpa only [Y, X, κ, μ] using
      initialization_outputAmplitudeVector_hasCondDistrib_nonAmplitudeEnvironmentTuple n r
  have hfiber (e : NonAmplitudeEnvironment n r) (he : e ∈ E) :
      κ e {a | (e, a) ∈ S} ≤ ENNReal.ofReal q := by
    let W := postKickMatrixEnvironmentOuterWeight e
    let C := postKickMatrixEnvironmentOuterBias e
    have hfixed := postKickInitializedMatrixField_absTail W C site direction ht
    have htail : (μ.map Y).real {a | (e, a) ∈ S} ≤ q := by
      have hpre : MeasurableSet {a : Fin n → ℝ | (e, a) ∈ S} :=
        hS.preimage (measurable_const.prodMk measurable_id)
      rw [Measure.real, Measure.map_apply hAmp hpre]
      change μ.real {sample | t ≤ |postKickAnchoredMatrixFieldQuadratic
          W C site direction (initializationOutputAmplitudeVector n r sample)|} ≤ q
      exact hfixed.trans (hproxyTail e he)
    change (μ.map Y) {a | (e, a) ∈ S} ≤ ENNReal.ofReal q
    apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal hq]
    exact htail
  have hmeasure :=
    HasCondDistrib.measure_pair_preimage_le_measure_map_compl_add_of_forall_on
      hcond hE hS hfiber
  change μ {sample | (X sample, Y sample) ∈ S} ≤ μ.map X Eᶜ + ENNReal.ofReal q at hmeasure
  simpa only [μ, Y, X, S, Set.mem_ofPred_eq,
    postKickMatrixEnvironmentAmplitudeField_actual_eq] using hmeasure

#print axioms postKickMatrixEnvironmentAmplitudeField_hasCondDistrib
#print axioms postKickInitializedMatrixField_randomEnvironment_absTail_measure_le

end

end MMNNTrain
