import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetActualFlatChartProjectionBridge

/-!
# Jointly measurable scalar chart energy

The chart `L²` norm can be measured through its scalar integral formula.
This avoids requiring a parameterized `Lp`-valued measurability theorem.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

private abbrev ChordJointInput (n r : ℕ) :=
  (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) ×
    (Fin n → Fin r → ℝ)

/-- One scalar component of the sampled normal chart jet. -/
def chordNodeJointSampledJet (n r M : ℕ) (target : ℝ → ℝ)
    (i : Fin r) (j : Fin 10) (w : ChordJointInput n r) (p : ℝ × ℝ) : ℝ :=
  frozenChordSampledNormalJet (M := M)
    (fixedParametersOfUniformFixedBlock (r := r)
      (uniformFixedBlockFromOuterWeightMatrixEnvironment n r w.1.1))
    w.1.1 w.1.2 target (outerWeightMatrixEuclideanCoordinates n r w.2) i j p

/-- At a fixed chart endpoint, every sampled scalar jet component is jointly
measurable in the exposed phase and normal-matrix input. -/
theorem measurable_chordNode_jointSampledJet_at
    (n r M : ℕ) (target : ℝ → ℝ) (htarget : Continuous target)
    (i : Fin r) (j : Fin 10) (p : ℝ × ℝ) :
    Measurable (fun w : ChordJointInput n r ↦
      chordNodeJointSampledJet n r M target i j w p) := by
  unfold chordNodeJointSampledJet
  have hnormal := measurable_chordNode_jointNormalFlatMap n r M
  have hcoeff (k : Fin n) : Measurable (fun w : ChordJointInput n r ↦
      frozenHiddenTaylorChordCoefficientField (M := M)
        (fixedParametersOfUniformFixedBlock (r := r)
          (uniformFixedBlockFromOuterWeightMatrixEnvironment n r w.1.1))
        w.1.1 w.1.2 target k j p) := by
    have h := measurable_outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient
      n r M 10 (outerWeightMatrixEnvironmentCompactifiedChordEndpointJetTest
        n r p.1 p.2) htarget
      (measurable_uncurry_outerWeightMatrixEnvironmentCompactifiedChordEndpointJetTest
        n r p.1 p.2) j k
    exact h.comp measurable_fst
  change Measurable (fun w : ChordJointInput n r ↦
    ∑ k : Fin n,
      outerWeightNormalFlatMap n r M w.1.1
        (outerWeightMatrixEuclideanCoordinates n r w.2) k i *
      frozenHiddenTaylorChordCoefficientField (M := M)
        (fixedParametersOfUniformFixedBlock (r := r)
          (uniformFixedBlockFromOuterWeightMatrixEnvironment n r w.1.1))
        w.1.1 w.1.2 target k j p)
  apply Finset.measurable_sum
  intro k _
  exact ((measurable_pi_apply i).comp
    ((measurable_pi_apply k).comp hnormal)).mul (hcoeff k)

/-- The scalar sampled jet is continuous in the two chart endpoints, with
the phase and normal matrix fixed. No frequency cap is needed here. -/
theorem continuous_chordNode_sampledJet_chart
    (n r M : ℕ) (w : ChordJointInput n r)
    (target : ℝ → ℝ) (htarget : Continuous target)
    (i : Fin r) (j : Fin 10) :
    Continuous (chordNodeJointSampledJet n r M target i j w) := by
  unfold chordNodeJointSampledJet
  unfold frozenChordSampledNormalJet weightedChordJet
  apply continuous_finsetSum
  intro k _
  exact continuous_const.mul (continuous_frozenHiddenTaylorChordJetCoefficient_chart
    (fixedParametersOfUniformFixedBlock (r := r)
      (uniformFixedBlockFromOuterWeightMatrixEnvironment n r w.1.1))
    w.1.1 w.1.2 target htarget j k)

set_option maxHeartbeats 500000

/-- The sampled scalar field is jointly measurable in parameters and chart
endpoints; separate measurability plus endpoint continuity suffice. -/
theorem measurable_chordNode_jointSampledJet_chart
    (n r M : ℕ) (target : ℝ → ℝ) (htarget : Continuous target)
    (i : Fin r) (j : Fin 10) :
    Measurable (Function.uncurry
      (fun p (w : ChordJointInput n r) ↦
        chordNodeJointSampledJet n r M target i j w p)) := by
  let u : (ℝ × ℝ) → ChordJointInput n r → ℝ :=
    fun p w ↦ chordNodeJointSampledJet n r M target i j w p
  have hc : ∀ w, Continuous (fun p ↦ u p w) := by
    intro w
    exact continuous_chordNode_sampledJet_chart n r M w target htarget i j
  have hm : ∀ p, Measurable (u p) := by
    intro p
    exact measurable_chordNode_jointSampledJet_at n r M target htarget i j p
  have hj : Measurable (Function.uncurry u) :=
    measurable_uncurry_of_continuous_of_measurable
      (α := ChordJointInput n r) (β := ℝ) (ι := ℝ × ℝ) hc hm
  exact hj

/-- The scalar integral chart energy, measurable without an exposed-frequency cap. -/
def chordNodeJointChartEnergy (n r M : ℕ) (target : ℝ → ℝ)
    (w : ChordJointInput n r) : ℝ :=
  ∑ i : Fin r, ∑ j : Fin 10,
    ∫ p : ℝ × ℝ, (chordNodeJointSampledJet n r M target i j w p) ^ 2
      ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure)

theorem measurable_chordNodeJointChartEnergy
    (n r M : ℕ) (target : ℝ → ℝ) (htarget : Continuous target) :
    Measurable (chordNodeJointChartEnergy n r M target) := by
  unfold chordNodeJointChartEnergy
  apply Finset.measurable_sum
  intro i _
  apply Finset.measurable_sum
  intro j _
  have hfield := measurable_chordNode_jointSampledJet_chart n r M target htarget i j
  have hsquare : StronglyMeasurable (Function.uncurry
      (fun p (w : ChordJointInput n r) ↦
        (chordNodeJointSampledJet n r M target i j w p) ^ 2)) :=
    hfield.pow_const 2 |>.stronglyMeasurable
  exact hsquare.integral_prod_left.measurable

/-- On a frequency-capped exposed environment, the scalar integral is exactly
the squared norm of the selected-normal chart synthesis. -/
theorem chordNodeJointChartEnergy_eq_chartSynthesis_norm_sq
    {n r M : ℕ} (hn : 0 < n)
    (w : ChordJointInput n r) (target : ℝ → ℝ) (htarget : Continuous target)
    (hfrequency : ∀ j, |(fixedParametersOfUniformFixedBlock (r := r)
      (uniformFixedBlockFromOuterWeightMatrixEnvironment n r w.1.1)).innerFrequency j| ≤ 1) :
    chordNodeJointChartEnergy n r M target w =
      ‖frozenChordJetChartSynthesis (M := M)
        (fixedParametersOfUniformFixedBlock (r := r)
          (uniformFixedBlockFromOuterWeightMatrixEnvironment n r w.1.1))
        hn hfrequency w.1.1 w.1.2 target htarget
        (chordJetNormalSourceProjection n r M w.1.1
          (outerWeightMatrixEuclideanCoordinates n r w.2))‖ ^ 2 := by
  let fixed := fixedParametersOfUniformFixedBlock (r := r)
    (uniformFixedBlockFromOuterWeightMatrixEnvironment n r w.1.1)
  let x := outerWeightMatrixEuclideanCoordinates n r w.2
  rw [← frozenChordSampledNormalJet_sum_H3Norm_sq_eq_chartSynthesis
    (M := M) fixed hn hfrequency w.1.1 w.1.2 target htarget x]
  unfold chordNodeJointChartEnergy
  apply Finset.sum_congr rfl
  intro i _
  let S := frozenChordJetChartSynthesis (M := M) fixed hn hfrequency
    w.1.1 w.1.2 target htarget
    (outerWeightMatrixEuclideanCoordinates n r (outerWeightNormalFlatMap n r M w.1.1 x))
  let F := frozenChordSampledNormalJet (M := M) fixed w.1.1 w.1.2 target x i
  have hae (j : Fin 10) : (S (j, i) : ℝ × ℝ → ℝ) =ᵐ[
      normalizedIntervalMeasure.prod normalizedIntervalMeasure] F j :=
    frozenChordSampledNormalJet_ae_synthesis (M := M)
      fixed hn hfrequency w.1.1 w.1.2 target htarget x i j
  have hmem (j : Fin 10) :
      MemLp (F j) 2 (normalizedIntervalMeasure.prod normalizedIntervalMeasure) :=
    (memLp_congr_ae (hae j)).mp (Lp.memLp (S (j, i)))
  have hint (j : Fin 10) :
      Integrable (fun p : ℝ × ℝ ↦ ‖F j p‖ ^ 2)
        (normalizedIntervalMeasure.prod normalizedIntervalMeasure) :=
    (hmem j).integrable_norm_pow (by norm_num)
  rw [chordCoefficientJet3MixedH3Norm_sq F _ hint]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Real.norm_eq_abs, sq_abs]
  rfl

/-- The literal scalar-energy chart-bad event is jointly Borel. -/
theorem measurableSet_chordNodeJointChartBad
    (n r M : ℕ) (target : RealTrigPolynomial) (K : ℝ) :
    MeasurableSet {w : ChordJointInput n r |
      6 * K ≤ chordNodeJointChartEnergy n r M target.eval w} :=
  measurableSet_le measurable_const
    (measurable_chordNodeJointChartEnergy n r M target.eval target.continuous_eval)

#print axioms measurable_chordNode_jointSampledJet_chart
#print axioms measurable_chordNodeJointChartEnergy
#print axioms chordNodeJointChartEnergy_eq_chartSynthesis_norm_sq
#print axioms measurableSet_chordNodeJointChartBad

end

end MMNNTrain
