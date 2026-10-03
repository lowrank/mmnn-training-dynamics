import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightUniformProjectedEnergySharp
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterRowFourthEnvironmentEvent
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationNonAmplitudeFrequencySupport
import MMNNTrain.Initialization.ProbabilityBounds.InitializationOutputBlockGoodEvent
import MMNNTrain.Model.Network.InitialFeatureEnvironmentMeasurability
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationAmplitudeLinearFields
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationNonAmplitudeLift
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSynthesisBounds
import MMNNTrain.Paper.ExactKick
import MMNNTrain.Model.Target.TargetPopulationBounds

/-!
## Mathematical correspondence

Role: Paper-specific moment, environment, or chord proof step.
Mathematical content: Defines and proves measurability of the non-amplitude environment conditions
needed by the exact-kick moment estimate.
Lean entry: `measurableSet_exactKickUpperAmplitudeMomentGoodSampleEvent`.
Manuscript references (secondary): `lem: exact kick upper`.
A supporting module is not by itself a proof of the full referenced paper statement.
-/

/-!
# Non-amplitude good environments for exact-kick moments

This event contains only conditions on the complementary initialization
environment. In particular, it uses the output-bias cap from the paper
initial-residual event, without importing that event's amplitude-dependent
source-output and energy-shell predicates.
-/

namespace MMNNTrain

open MeasureTheory Set Topology

noncomputable section

/-- The strict output-bias cap needed for the fixed-environment residual
envelope in the exact-kick moment estimate. -/
def exactKickUpperEnvironmentOutputBiasGoodEvent (n r : ℕ) :
    Set (NonAmplitudeEnvironment n r) :=
  {e | |initialOutputBiasFromEnvironment e| < 1}

/-- The finite-net projected outer-weight energy, expressed directly in the
non-amplitude environment. -/
def exactKickUpperEnvironmentProjectedEnergy
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (w : Fin r → ℝ) : ℝ :=
  ∑ k, (∑ i, w i * initialOuterWeightFromEnvironment e k i) ^ 2

/-- The environment version of the bad finite-net covariance event. -/
def exactKickUpperEnvironmentProjectedEnergyFiniteNetBadEvent
    (n r : ℕ) (threshold : ℝ) : Set (NonAmplitudeEnvironment n r) :=
  ⋃ u : finiteUnitSphereGridIndex r,
    {e | threshold ≤ exactKickUpperEnvironmentProjectedEnergy e
      (finiteUnitSphereGridFunction r u)}

/-- The strict bias event is Borel in the finite non-amplitude environment. -/
theorem measurableSet_exactKickUpperEnvironmentOutputBiasGoodEvent
    (n r : ℕ) :
    MeasurableSet (exactKickUpperEnvironmentOutputBiasGoodEvent n r) := by
  exact measurableSet_lt
    (continuous_abs.measurable.comp
      (measurable_initialOutputBiasFromEnvironment (n := n) (r := r)))
    measurable_const

/-- Each environment projected energy is continuous in the environment. -/
private theorem continuous_exactKickUpperEnvironmentProjectedEnergy
    {n r : ℕ} (w : Fin r → ℝ) :
    Continuous (fun e : NonAmplitudeEnvironment n r ↦
      exactKickUpperEnvironmentProjectedEnergy e w) := by
  unfold exactKickUpperEnvironmentProjectedEnergy
  apply continuous_finsetSum
  intro k _
  apply Continuous.pow
  apply continuous_finsetSum
  intro i _
  exact continuous_const.mul (continuous_apply _)

/-- The finite-net projected-energy environment event is Borel. -/
theorem measurableSet_exactKickUpperEnvironmentProjectedEnergyFiniteNetBadEvent
    (n r : ℕ) (threshold : ℝ) :
    MeasurableSet (exactKickUpperEnvironmentProjectedEnergyFiniteNetBadEvent
      n r threshold) := by
  apply MeasurableSet.iUnion
  intro u
  exact measurableSet_Ici.preimage
    (continuous_exactKickUpperEnvironmentProjectedEnergy
      (finiteUnitSphereGridFunction r u)).measurable

/-- Pullback of the environment finite-net event is the existing raw-sample
finite-net event, exactly and pointwise. -/
theorem exactKickUpperEnvironmentProjectedEnergyFiniteNetBadEvent_preimage_eq
    (n r : ℕ) (threshold : ℝ) :
    (nonAmplitudeEnvironmentTuple n r) ⁻¹'
        exactKickUpperEnvironmentProjectedEnergyFiniteNetBadEvent n r threshold =
      initializationOuterWeightProjectedEnergyFiniteNetBadEvent n r threshold := by
  ext z
  simp [exactKickUpperEnvironmentProjectedEnergyFiniteNetBadEvent,
    initializationOuterWeightProjectedEnergyFiniteNetBadEvent,
    exactKickUpperEnvironmentProjectedEnergy, initializationOuterWeightProjectedEnergy,
    initialOuterWeightFromEnvironment_nonAmplitudeEnvironmentTuple,
    decodeInitialization_outerWeight]

/-- Pullback of the strict environment bias cap is the complement of the
existing raw output-bias tail event. -/
theorem exactKickUpperEnvironmentOutputBiasGoodEvent_preimage_eq
    (n r : ℕ) :
    (nonAmplitudeEnvironmentTuple n r) ⁻¹'
        exactKickUpperEnvironmentOutputBiasGoodEvent n r =
      (outputBiasAbsTailEvent n r 1)ᶜ := by
  ext z
  simp [exactKickUpperEnvironmentOutputBiasGoodEvent, outputBiasAbsTailEvent,
    initialOutputBiasFromEnvironment_nonAmplitudeEnvironmentTuple,
    decodeInitialization_outputBias]

/-- The unit-frequency support event pulls back to the original raw support
event. -/
theorem nonAmplitudeEnvironmentInnerFrequencyUnitEvent_preimage_eq
    (n r : ℕ) :
    (nonAmplitudeEnvironmentTuple n r) ⁻¹'
        nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r =
      allInnerFrequencyUnitEvent n r := by
  ext z
  exact (mem_nonAmplitudeEnvironmentInnerFrequencyUnitEvent_iff z)

/-- The environment event on which the exact-kick conditional moment inputs
hold: strict output-bias cap, finite-net covariance cap, row-fourth event,
and almost-sure unit-frequency support. -/
def exactKickUpperAmplitudeMomentGoodEnvironment
    (n r : ℕ) (threshold : ℝ) : Set (NonAmplitudeEnvironment n r) :=
  exactKickUpperEnvironmentOutputBiasGoodEvent n r ∩
    (exactKickUpperEnvironmentProjectedEnergyFiniteNetBadEvent n r threshold)ᶜ ∩
    outerRowFourthEnvironmentGoodEvent n r ∩
    nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r

/-- The corresponding raw-sample event, stated in the existing coordinate
events so its probability bounds can be reused directly. -/
def exactKickUpperAmplitudeMomentGoodSampleEvent
    (n r : ℕ) (threshold : ℝ) : Set (InitializationCoordinate n r → ℝ) :=
  (outputBiasAbsTailEvent n r 1)ᶜ ∩
    (initializationOuterWeightProjectedEnergyFiniteNetBadEvent n r threshold)ᶜ ∩
    initializationOuterRowFourthConcreteGoodEvent n r ∩
    allInnerFrequencyUnitEvent n r

/-- The fixed parameter block represented by a non-amplitude environment,
using its canonical raw-coordinate lift. -/
def exactKickUpperEnvironmentFixedParameters {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) : FixedParameters n r :=
  (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1

/-- A good moment environment supplies the complete deterministic hypotheses
for the fixed-environment exact-kick `H^10` moment estimate. The rank and
threshold assumptions are precisely those used to transfer the projected
finite-net event to the row-covariance bound. -/
theorem exactKickUpperAmplitudeMomentGoodEnvironment_bounds
    {n r : ℕ} (hr : 25 ≤ r) (threshold : ℝ)
    (hthreshold : threshold ≤ (n : ℝ) / (2 * (r : ℝ)))
    (e : NonAmplitudeEnvironment n r)
    (he : e ∈ exactKickUpperAmplitudeMomentGoodEnvironment n r threshold)
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1) :
    (2 ≤ 1 + target.coefficientSum) ∧
    (∀ y, |initialResidualOffset e target.eval y| ≤ 1 + target.coefficientSum) ∧
    paperOuterRowCovarianceBound
      (fun k i ↦ initialOuterWeightFromEnvironment e k i) ∧
    exactKickOuterRowFourthBound
      (fun k i ↦ initialOuterWeightFromEnvironment e k i) ∧
    (∀ j, |(exactKickUpperEnvironmentFixedParameters e).innerFrequency j| ≤ 1) := by
  have hparts :
      e ∈ exactKickUpperEnvironmentOutputBiasGoodEvent n r ∧
      e ∉ exactKickUpperEnvironmentProjectedEnergyFiniteNetBadEvent n r threshold ∧
      e ∈ outerRowFourthEnvironmentGoodEvent n r ∧
      e ∈ nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r := by
    simpa only [exactKickUpperAmplitudeMomentGoodEnvironment,
      Set.mem_inter_iff, Set.mem_compl_iff, and_assoc] using he
  have hcoeffSq : (1 : ℝ) ≤ target.coefficientSum ^ 2 := by
    rw [← htarget]
    simpa only [RealTrigPolynomial.coefficientSum] using
      target.populationNormSq_eval_le_coefficient_sum_sq
  have hcoeffNonneg : 0 ≤ target.coefficientSum := target.coefficientSum_nonneg
  have hcoeff : 1 ≤ target.coefficientSum := by
    nlinarith [sq_nonneg (target.coefficientSum - 1)]
  have hR : 2 ≤ 1 + target.coefficientSum := by linarith
  have hresidual : ∀ y, |initialResidualOffset e target.eval y| ≤
      1 + target.coefficientSum := by
    intro y
    have hbiasStrict : |initialOutputBiasFromEnvironment e| < 1 := by
      simpa only [exactKickUpperEnvironmentOutputBiasGoodEvent, Set.mem_setOf_eq] using hparts.1
    have hbias : |initialOutputBiasFromEnvironment e| ≤ 1 := hbiasStrict.le
    have htargetEval : |target.eval y| ≤ target.coefficientSum := by
      simpa only [Real.norm_eq_abs, RealTrigPolynomial.coefficientSum] using
        target.norm_eval_le_coefficient_sum y
    rw [initialResidualOffset]
    calc
      |initialOutputBiasFromEnvironment e - target.eval y| ≤
          |initialOutputBiasFromEnvironment e - 0| + |0 - target.eval y| :=
        abs_sub_le _ _ _
      _ = |initialOutputBiasFromEnvironment e| + |target.eval y| := by simp
      _ ≤ 1 + target.coefficientSum := add_le_add hbias htargetEval
  have hrawCovarianceNotBad :
      nonAmplitudeEnvironmentLift n r e ∉
        initializationOuterWeightProjectedEnergyFiniteNetBadEvent n r threshold := by
    rw [← exactKickUpperEnvironmentProjectedEnergyFiniteNetBadEvent_preimage_eq
      n r threshold]
    change nonAmplitudeEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e) ∉
      exactKickUpperEnvironmentProjectedEnergyFiniteNetBadEvent n r threshold
    rw [nonAmplitudeEnvironmentTuple_nonAmplitudeEnvironmentLift]
    exact hparts.2.1
  have hcovarianceRaw := paperOuterRowCovarianceBound_of_not_projectedEnergyFiniteNetBadEvent
    hr (nonAmplitudeEnvironmentLift n r e) hthreshold hrawCovarianceNotBad
  have hweight (k : Fin n) (i : Fin r) :
      initialOuterWeightFromEnvironment e k i =
        nonAmplitudeEnvironmentLift n r e (.outerWeight k i) := by
    calc
      initialOuterWeightFromEnvironment e k i =
          initialOuterWeightFromEnvironment
            (nonAmplitudeEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e)) k i := by
        rw [nonAmplitudeEnvironmentTuple_nonAmplitudeEnvironmentLift]
      _ = (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1.outerWeight k i :=
        (initialOuterWeightFromEnvironment_nonAmplitudeEnvironmentTuple
          (nonAmplitudeEnvironmentLift n r e) k i).symm
      _ = nonAmplitudeEnvironmentLift n r e (.outerWeight k i) :=
        decodeInitialization_outerWeight (nonAmplitudeEnvironmentLift n r e) k i
  have hcovariance : paperOuterRowCovarianceBound
      (fun k i ↦ initialOuterWeightFromEnvironment e k i) := by
    simpa only [hweight] using hcovarianceRaw
  have hrawFourth :
      nonAmplitudeEnvironmentLift n r e ∈ initializationOuterRowFourthConcreteGoodEvent n r := by
    rw [← outerRowFourthEnvironmentGoodEvent_preimage_eq n r]
    change nonAmplitudeEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e) ∈
      outerRowFourthEnvironmentGoodEvent n r
    rw [nonAmplitudeEnvironmentTuple_nonAmplitudeEnvironmentLift]
    exact hparts.2.2.1
  have hfourthRaw := (initializationOuterRowFourthConcreteGoodEvent_bounds
    (nonAmplitudeEnvironmentLift n r e) hrawFourth).2
  have hfourth : exactKickOuterRowFourthBound
      (fun k i ↦ initialOuterWeightFromEnvironment e k i) := by
    intro u
    simpa only [exactKickOuterRowFourthBound, hweight, decodeInitialization_outerWeight] using
      hfourthRaw u
  have hunitEnv := hparts.2.2.2
  have hunitRaw :
      nonAmplitudeEnvironmentLift n r e ∈ allInnerFrequencyUnitEvent n r := by
    change nonAmplitudeEnvironmentLift n r e ∈ allInnerFrequencyUnitEvent n r
      at hunitEnv
    exact hunitEnv
  have hfrequency : ∀ j,
      |(exactKickUpperEnvironmentFixedParameters e).innerFrequency j| ≤ 1 := by
    simpa only [exactKickUpperEnvironmentFixedParameters] using
      decodeInitialization_innerFrequency_abs_le_one_of_mem_allInnerFrequencyUnitEvent
        (nonAmplitudeEnvironmentLift n r e) hunitRaw
  exact ⟨hR, hresidual, hcovariance, hfourth, hfrequency⟩

/-- The non-amplitude moment environment is measurable. -/
private theorem measurable_nonAmplitudeEnvironmentTuple_forExactKick (n r : ℕ) :
    Measurable (nonAmplitudeEnvironmentTuple n r) := by
  unfold nonAmplitudeEnvironmentTuple
  exact measurable_pi_lambda _ fun j ↦ measurable_pi_apply (j : InitializationCoordinate n r)

/-- The composed exact-kick good environment is Borel. -/
theorem measurableSet_exactKickUpperAmplitudeMomentGoodEnvironment
    (n r : ℕ) (threshold : ℝ) :
    MeasurableSet (exactKickUpperAmplitudeMomentGoodEnvironment n r threshold) := by
  exact (((measurableSet_exactKickUpperEnvironmentOutputBiasGoodEvent n r).inter
      (measurableSet_exactKickUpperEnvironmentProjectedEnergyFiniteNetBadEvent
        n r threshold).compl).inter
      (measurableSet_outerRowFourthEnvironmentGoodEvent n r)).inter
      (measurableSet_nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r)

/-- The environment event pulls back exactly to its raw-coordinate
counterpart; the amplitude coordinates do not enter either side. -/
theorem exactKickUpperAmplitudeMomentGoodEnvironment_preimage_eq
    (n r : ℕ) (threshold : ℝ) :
    (nonAmplitudeEnvironmentTuple n r) ⁻¹'
        exactKickUpperAmplitudeMomentGoodEnvironment n r threshold =
      exactKickUpperAmplitudeMomentGoodSampleEvent n r threshold := by
  simp only [exactKickUpperAmplitudeMomentGoodEnvironment,
    exactKickUpperAmplitudeMomentGoodSampleEvent, Set.preimage_inter, Set.preimage_compl,
    exactKickUpperEnvironmentOutputBiasGoodEvent_preimage_eq,
    exactKickUpperEnvironmentProjectedEnergyFiniteNetBadEvent_preimage_eq,
    outerRowFourthEnvironmentGoodEvent_preimage_eq,
    nonAmplitudeEnvironmentInnerFrequencyUnitEvent_preimage_eq]

/-- The raw-sample counterpart is measurable by pulling back the Borel
environment event. -/
theorem measurableSet_exactKickUpperAmplitudeMomentGoodSampleEvent
    (n r : ℕ) (threshold : ℝ) :
    MeasurableSet (exactKickUpperAmplitudeMomentGoodSampleEvent n r threshold) := by
  rw [← exactKickUpperAmplitudeMomentGoodEnvironment_preimage_eq n r threshold]
  exact (measurableSet_exactKickUpperAmplitudeMomentGoodEnvironment n r threshold).preimage
    (measurable_nonAmplitudeEnvironmentTuple_forExactKick n r)

end

end MMNNTrain
