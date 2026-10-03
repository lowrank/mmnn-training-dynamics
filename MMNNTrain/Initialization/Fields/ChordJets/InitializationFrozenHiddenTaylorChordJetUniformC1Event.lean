import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetUniformC1
import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetChartConditionalLaw
import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetVectorUniformC1

/-!
# A measurable good event for uniform normal chord-jet control

The conditional chart-Hilbert tail is pulled back to the independent flat
Gaussian source. On its complement, the pathwise rectangle estimate controls
the field and both first chart derivatives at every point and output index.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- The raw flat outer-weight sample has acceptable projected chart-`L²`
energy. This is a measurable event, independent of a choice of chart mesh. -/
def frozenChordJetUniformC1GoodSourceEvent
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target) (K : ℝ) :
    Set (EuclideanSpace ℝ (Fin n × Fin r)) :=
  {x | ‖frozenChordJetChartSynthesis (M := M)
    fixed hn hfrequency e A target htarget
      (chordJetNormalSourceProjection n r M e x)‖ ^ 2 < 6 * K}

theorem measurableSet_frozenChordJetUniformC1GoodSourceEvent
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target) (K : ℝ) :
    MeasurableSet (frozenChordJetUniformC1GoodSourceEvent (M := M)
      fixed hn hfrequency e A target htarget K) := by
  unfold frozenChordJetUniformC1GoodSourceEvent
  exact measurableSet_lt (by fun_prop) measurable_const

/-- The bad source event has conditional Gaussian probability at most
`exp (-r)` whenever the integrated chart coefficient energy is budgeted. -/
theorem frozenChordJetUniformC1GoodSourceEvent_compl_prob_le
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n) (hr : 0 < r)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target)
    {K : ℝ} (hK : 0 < K)
    (hbudget : frozenChordJetChartCoefficientBudget (M := M)
      e A target htarget ≤ 3 * K) :
    ((Measure.pi (fun _ : Fin n × Fin r ↦
      gaussianReal 0 (outerWeightVariance r))).map (WithLp.toLp 2)).real
        (frozenChordJetUniformC1GoodSourceEvent (M := M)
          fixed hn hfrequency e A target htarget K)ᶜ ≤
      Real.exp (-(r : ℝ)) := by
  let F : EuclideanSpace ℝ (Fin n × Fin r) → FrozenChordJetChartL2 r :=
    fun x ↦ frozenChordJetChartSynthesis (M := M)
      fixed hn hfrequency e A target htarget
        (chordJetNormalSourceProjection n r M e x)
  have hF : Measurable F :=
    (frozenChordJetChartSynthesis (M := M)
      fixed hn hfrequency e A target htarget).measurable.comp
        (chordJetNormalSourceProjection n r M e).measurable
  have hB : MeasurableSet {y : FrozenChordJetChartL2 r | 6 * K ≤ ‖y‖ ^ 2} :=
    measurableSet_le measurable_const (by fun_prop)
  have htail := actualFrozenChordJetChartL2ConditionalLaw_norm_sq_tail_of_budget
    fixed hn hr hfrequency e A target htarget hK hbudget
  rw [actualFrozenChordJetChartL2ConditionalLaw_eq_flatGaussian_map] at htail
  change ((Measure.map F
    ((Measure.pi (fun _ : Fin n × Fin r ↦
      gaussianReal 0 (outerWeightVariance r))).map (WithLp.toLp 2)))
        {y | 6 * K ≤ ‖y‖ ^ 2}).toReal ≤ _ at htail
  rw [Measure.map_apply hF hB] at htail
  change (((Measure.pi (fun _ : Fin n × Fin r ↦
      gaussianReal 0 (outerWeightVariance r))).map (WithLp.toLp 2))
        {x | 6 * K ≤ ‖frozenChordJetChartSynthesis (M := M)
          fixed hn hfrequency e A target htarget
            (chordJetNormalSourceProjection n r M e x)‖ ^ 2}).toReal ≤ _ at htail
  have hset : (frozenChordJetUniformC1GoodSourceEvent (M := M)
      fixed hn hfrequency e A target htarget K)ᶜ =
      {x | 6 * K ≤ ‖frozenChordJetChartSynthesis (M := M)
        fixed hn hfrequency e A target htarget
          (chordJetNormalSourceProjection n r M e x)‖ ^ 2} := by
    ext x
    simp [frozenChordJetUniformC1GoodSourceEvent]
  rw [hset]
  exact htail

/-- On the good event, a scalar chart-Hilbert threshold gives a simultaneous
uniform bound on the field and its first two chart derivatives. -/
theorem frozenChordJetUniformC1GoodSourceEvent_controls_field
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target)
    {K L : ℝ} (hK : 0 < K) (hL : 9 * Real.sqrt (6 * K) ≤ L)
    (x : EuclideanSpace ℝ (Fin n × Fin r))
    (hx : x ∈ frozenChordJetUniformC1GoodSourceEvent (M := M)
      fixed hn hfrequency e A target htarget K)
    (i : Fin r) {u v : ℝ}
    (hu : u ∈ Icc (-1 : ℝ) 1) (hv : v ∈ Icc (-1 : ℝ) 1) :
    ‖frozenChordSampledNormalJet (M := M) fixed e A target x i 0 (u, v)‖ ≤ L ∧
    ‖frozenChordSampledNormalJet (M := M) fixed e A target x i 1 (u, v)‖ ≤ L ∧
    ‖frozenChordSampledNormalJet (M := M) fixed e A target x i 2 (u, v)‖ ≤ L := by
  have hnorm : ‖frozenChordJetChartSynthesis (M := M)
      fixed hn hfrequency e A target htarget
        (chordJetNormalSourceProjection n r M e x)‖ ≤ Real.sqrt (6 * K) := by
    have hsq := Real.sq_sqrt (by positivity : 0 ≤ 6 * K)
    have hnonneg := norm_nonneg (frozenChordJetChartSynthesis (M := M)
      fixed hn hfrequency e A target htarget
        (chordJetNormalSourceProjection n r M e x))
    have hroot := Real.sqrt_nonneg (6 * K)
    change ‖frozenChordJetChartSynthesis (M := M)
      fixed hn hfrequency e A target htarget
        (chordJetNormalSourceProjection n r M e x)‖ ^ 2 < 6 * K at hx
    nlinarith
  have hC1 := frozenChordSampledNormalJet_uniformC1_le_chartSynthesis (M := M)
    fixed hn hfrequency e A target htarget x i hu hv
  have hcap : 9 * ‖frozenChordJetChartSynthesis (M := M)
      fixed hn hfrequency e A target htarget
        (chordJetNormalSourceProjection n r M e x)‖ ≤ L :=
    (mul_le_mul_of_nonneg_left hnorm (by norm_num)).trans hL
  exact ⟨hC1.1.trans hcap, hC1.2.1.trans hcap, hC1.2.2.trans hcap⟩

/-- The good event controls the full Euclidean normal-output vector for each
first-order chart jet, with no factor depending on the output width. -/
theorem frozenChordJetUniformC1GoodSourceEvent_controls_vector
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target)
    {K L : ℝ} (hK : 0 < K) (hL : 9 * Real.sqrt (6 * K) ≤ L)
    (x : EuclideanSpace ℝ (Fin n × Fin r))
    (hx : x ∈ frozenChordJetUniformC1GoodSourceEvent (M := M)
      fixed hn hfrequency e A target htarget K)
    {u v : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) (hv : v ∈ Icc (-1 : ℝ) 1)
    (j : Fin 10) (hj : j = 0 ∨ j = 1 ∨ j = 2) :
    ‖(WithLp.toLp 2 (fun i : Fin r ↦
      frozenChordSampledNormalJet (M := M) fixed e A target x i j (u, v)) :
      EuclideanSpace ℝ (Fin r))‖ ≤ L := by
  have hnorm : ‖frozenChordJetChartSynthesis (M := M)
      fixed hn hfrequency e A target htarget
        (chordJetNormalSourceProjection n r M e x)‖ ≤ Real.sqrt (6 * K) := by
    have hsq := Real.sq_sqrt (by positivity : 0 ≤ 6 * K)
    have hnonneg := norm_nonneg (frozenChordJetChartSynthesis (M := M)
      fixed hn hfrequency e A target htarget
        (chordJetNormalSourceProjection n r M e x))
    have hroot := Real.sqrt_nonneg (6 * K)
    change ‖frozenChordJetChartSynthesis (M := M)
      fixed hn hfrequency e A target htarget
        (chordJetNormalSourceProjection n r M e x)‖ ^ 2 < 6 * K at hx
    nlinarith
  exact (frozenChordSampledNormalJet_vector_uniformC1_le_chartSynthesis
    fixed hn hfrequency e A target htarget x hu hv j hj).trans
      ((mul_le_mul_of_nonneg_left hnorm (by norm_num)).trans hL)

#print axioms frozenChordJetUniformC1GoodSourceEvent_compl_prob_le
#print axioms frozenChordJetUniformC1GoodSourceEvent_controls_field
#print axioms frozenChordJetUniformC1GoodSourceEvent_controls_vector

end

end MMNNTrain
