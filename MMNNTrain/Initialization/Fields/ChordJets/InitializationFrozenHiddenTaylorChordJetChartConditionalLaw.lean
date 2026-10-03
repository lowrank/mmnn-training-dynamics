import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetProjectedL2Covariance
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightNormalFlatGaussianLaw
import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetProjectedL2Tail

/-!
# Conditional chart-L² law of the actual frozen normal chord jet

The phase-exposed normal outer-weight matrix is sent through the concrete
finite chart synthesis. Its conditional law is the pushforward of the raw
independent Gaussian source by the environment-selected normal projection.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

instance (r : ℕ) : MeasurableSpace (FrozenChordJetChartL2 r) := borel _
instance (r : ℕ) : BorelSpace (FrozenChordJetChartL2 r) := ⟨rfl⟩

/-- The actual conditional law of the normal-projected ten-component chart
field, represented in the product-chart `L²` Hilbert space. -/
def actualFrozenChordJetChartL2ConditionalLaw
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target) :
    Measure (FrozenChordJetChartL2 r) :=
  (initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel
    n r M (e, A)).map
      (fun B ↦ frozenChordJetChartSynthesis (M := M)
        fixed hn hfrequency e A target htarget
          (outerWeightMatrixEuclideanCoordinates n r B))

/-- The actual conditional chart law is a finite linear image of the
independent flat raw outer-weight Gaussian law. -/
theorem actualFrozenChordJetChartL2ConditionalLaw_eq_flatGaussian_map
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target) :
    actualFrozenChordJetChartL2ConditionalLaw
      (M := M) fixed hn hfrequency e A target htarget =
      ((Measure.pi (fun _ : Fin n × Fin r ↦
        gaussianReal 0 (outerWeightVariance r))).map (WithLp.toLp 2)).map
          (fun x ↦ frozenChordJetChartSynthesis (M := M)
            fixed hn hfrequency e A target htarget
              (chordJetNormalSourceProjection n r M e x)) := by
  let S := frozenChordJetChartSynthesis (M := M)
    fixed hn hfrequency e A target htarget
  let C := outerWeightMatrixEuclideanCoordinates n r
  let N := outerWeightNormalFlatMap n r M e
  let μ := (Measure.pi (fun _ : Fin n × Fin r ↦
    gaussianReal 0 (outerWeightVariance r))).map (WithLp.toLp 2)
  have hSC : Measurable (fun B ↦ S (C B)) := S.measurable.comp C.measurable
  have hN : Measurable N := measurable_outerWeightNormalFlatMap n r M e
  unfold actualFrozenChordJetChartL2ConditionalLaw
  rw [initialization_hiddenTaylorNormalConditionalKernel_eq_flatGaussian_map]
  rw [Measure.map_map hSC hN]
  change μ.map ((fun B ↦ S (C B)) ∘ N) =
    μ.map (fun x ↦ S (chordJetNormalSourceProjection n r M e x))
  congr 1
  funext x
  exact congrArg S (chordJetNormalSourceProjection_eq_normalFlatMap n r M e x).symm

/-- The actual conditional chart-`L²` law is Gaussian because it is a
continuous linear image of the phase-exposed normal matrix law. -/
theorem actualFrozenChordJetChartL2ConditionalLaw_hasGaussianLaw
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target) :
    HasGaussianLaw id
      (actualFrozenChordJetChartL2ConditionalLaw
        (M := M) fixed hn hfrequency e A target htarget) := by
  let S := (frozenChordJetChartSynthesis (M := M)
    fixed hn hfrequency e A target htarget).comp
      (outerWeightMatrixEuclideanCoordinates n r)
  change HasGaussianLaw id
    ((initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel
      n r M (e, A)).map S)
  exact hasGaussianLaw_postcompose_hiddenTaylorNormalConditionalKernel (e, A) S

/-- The actual conditional chart law is the standardized-source law of the
projected chart synthesis. -/
theorem actualFrozenChordJetChartL2ConditionalLaw_eq_scaledSource_map
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n) (hr : 0 < r)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target) :
    actualFrozenChordJetChartL2ConditionalLaw
      (M := M) fixed hn hfrequency e A target htarget =
      (initializationProbabilitySpace (n * r) r :
        Measure (InitializationCoordinate (n * r) r → ℝ)).map
          (fun z ↦ frozenChordJetChartSynthesis (M := M)
            fixed hn hfrequency e A target htarget
              (chordJetNormalSourceProjection n r M e
                (scaledStandardizedAmplitudeFlatVector n r z))) := by
  let S := frozenChordJetChartSynthesis (M := M)
    fixed hn hfrequency e A target htarget
  let P := chordJetNormalSourceProjection n r M e
  let F : EuclideanSpace ℝ (Fin n × Fin r) → FrozenChordJetChartL2 r :=
    fun x ↦ S (P x)
  have hF : Measurable F := S.measurable.comp P.measurable
  have hstd : Measurable
      (initializationStandardizedOutputAmplitudeVector (n * r) r) := by
    exact (initialAmplitudeStandardizationContinuousLinearMap (n * r)).measurable.comp
      (measurable_pi_lambda _ fun k ↦
        measurable_pi_apply (InitializationCoordinate.outputAmplitude k))
  have hsource : Measurable (scaledStandardizedAmplitudeFlatVector n r) := by
    unfold scaledStandardizedAmplitudeFlatVector
    apply (by fun_prop : Measurable (WithLp.toLp 2 :
      (Fin n × Fin r → ℝ) → EuclideanSpace ℝ (Fin n × Fin r))).comp
    exact measurable_pi_lambda _ fun p ↦
      measurable_const.mul ((measurable_pi_apply (finProdFinEquiv p)).comp hstd)
  rw [actualFrozenChordJetChartL2ConditionalLaw_eq_flatGaussian_map]
  rw [← scaledStandardizedAmplitudeFlatVector_map_eq_rawOuterGaussian n r hn hr]
  rw [Measure.map_map hF hsource]
  rfl

/-- The actual phase-exposed normal chart jet obeys the `exp (-r)`
ten-component chart-`L²` norm tail under its integrated coefficient budget. -/
theorem actualFrozenChordJetChartL2ConditionalLaw_norm_sq_tail
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n) (hr : 0 < r)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target)
    {K : ℝ} (hK : 0 < K)
    (henergy : frozenChordJetChartCoefficientEnergy (M := M) fixed e A target ≤ 3 * K) :
    (actualFrozenChordJetChartL2ConditionalLaw
      (M := M) fixed hn hfrequency e A target htarget).real
        {x | 6 * K ≤ ‖x‖ ^ 2} ≤ Real.exp (-(r : ℝ)) := by
  let F : (InitializationCoordinate (n * r) r → ℝ) → FrozenChordJetChartL2 r :=
    fun z ↦ frozenChordJetChartSynthesis (M := M)
      fixed hn hfrequency e A target htarget
        (chordJetNormalSourceProjection n r M e
          (scaledStandardizedAmplitudeFlatVector n r z))
  have hF : Measurable F := by
    have hstd : Measurable
        (initializationStandardizedOutputAmplitudeVector (n * r) r) := by
      exact (initialAmplitudeStandardizationContinuousLinearMap (n * r)).measurable.comp
        (measurable_pi_lambda _ fun k ↦
          measurable_pi_apply (InitializationCoordinate.outputAmplitude k))
    have hsource : Measurable (scaledStandardizedAmplitudeFlatVector n r) := by
      unfold scaledStandardizedAmplitudeFlatVector
      apply (by fun_prop : Measurable (WithLp.toLp 2 :
        (Fin n × Fin r → ℝ) → EuclideanSpace ℝ (Fin n × Fin r))).comp
      exact measurable_pi_lambda _ fun p ↦
        measurable_const.mul ((measurable_pi_apply (finProdFinEquiv p)).comp hstd)
    exact (frozenChordJetChartSynthesis (M := M)
      fixed hn hfrequency e A target htarget).measurable.comp
        ((chordJetNormalSourceProjection n r M e).measurable.comp hsource)
  have hB : MeasurableSet {x : FrozenChordJetChartL2 r | 6 * K ≤ ‖x‖ ^ 2} :=
    measurableSet_le measurable_const (by fun_prop)
  rw [actualFrozenChordJetChartL2ConditionalLaw_eq_scaledSource_map
    fixed hn hr hfrequency e A target htarget]
  change ((Measure.map F (initializationProbabilitySpace (n * r) r))
    {x | 6 * K ≤ ‖x‖ ^ 2}).toReal ≤ _
  rw [Measure.map_apply hF hB]
  change (initializationProbabilitySpace (n * r) r :
    Measure (InitializationCoordinate (n * r) r → ℝ)).real
      {z | 6 * K ≤ ‖frozenChordJetChartSynthesis (M := M)
        fixed hn hfrequency e A target htarget
          (actualNormalTensorProjection n r M n e
            (scaledStandardizedAmplitudeFlatVector n r z))‖ ^ 2} ≤ _
  exact measureReal_frozenChordJetProjectedL2_flatSource_norm_sq_tail
    fixed hn hr hfrequency e A target htarget hK henergy

/-- The same conditional chart tail follows directly from the available
output-amplitude times residual-energy budget. -/
theorem actualFrozenChordJetChartL2ConditionalLaw_norm_sq_tail_of_budget
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n) (hr : 0 < r)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target)
    {K : ℝ} (hK : 0 < K)
    (hbudget : frozenChordJetChartCoefficientBudget (M := M)
      e A target htarget ≤ 3 * K) :
    (actualFrozenChordJetChartL2ConditionalLaw
      (M := M) fixed hn hfrequency e A target htarget).real
        {x | 6 * K ≤ ‖x‖ ^ 2} ≤ Real.exp (-(r : ℝ)) := by
  apply actualFrozenChordJetChartL2ConditionalLaw_norm_sq_tail
    fixed hn hr hfrequency e A target htarget hK
  exact (integral_frozenHiddenTaylorChordJetCoefficient_energy_le_of_frequency
    fixed hn hfrequency e A target htarget).trans hbudget

#print axioms actualFrozenChordJetChartL2ConditionalLaw_eq_flatGaussian_map
#print axioms actualFrozenChordJetChartL2ConditionalLaw_hasGaussianLaw
#print axioms actualFrozenChordJetChartL2ConditionalLaw_norm_sq_tail
#print axioms actualFrozenChordJetChartL2ConditionalLaw_norm_sq_tail_of_budget

end

end MMNNTrain
