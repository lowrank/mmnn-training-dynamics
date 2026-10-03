import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetVectorInterpolation
import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetUniformC1Event

/-!
# Uniform frozen normal chord margin on the chart good event

The Gaussian chart good event supplies a width-free interpolation modulus.
Fixed-node normal margins therefore extend to the whole compactified chord
chart whenever the mesh error fits in the chosen margin slack.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- On the chart good event, finite-grid normal margins yield a uniform
Euclidean normal margin without any output-width loss. -/
theorem frozenChordSampledNormalJet_vector_uniformLower_on_goodEvent
    {n r M N : ℕ} (fixed : FixedParameters n r) (hn : 0 < n) (hN : 0 < N)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target)
    (x : EuclideanSpace ℝ (Fin n × Fin r))
    {K L lower margin : ℝ} (hK : 0 < K)
    (hgood : x ∈ frozenChordJetUniformC1GoodSourceEvent (M := M)
      fixed hn hfrequency e A target htarget K)
    (hthreshold : 9 * Real.sqrt (6 * K) ≤ L)
    (hgrid : ∀ q ∈ compactifiedChordEndpointGrid N,
      lower ≤ ‖(WithLp.toLp 2 (fun i : Fin r ↦
        frozenChordSampledNormalJet (M := M) fixed e A target x i 0 q) :
        EuclideanSpace ℝ (Fin r))‖)
    (hmesh : L * (4 / N) ≤ lower - margin)
    {p : ℝ × ℝ} (hp₁ : p.1 ∈ Icc (-1 : ℝ) 1)
    (hp₂ : p.2 ∈ Icc (-1 : ℝ) 1) :
    margin ≤ ‖(WithLp.toLp 2 (fun i : Fin r ↦
      frozenChordSampledNormalJet (M := M) fixed e A target x i 0 p) :
      EuclideanSpace ℝ (Fin r))‖ := by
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
        (chordJetNormalSourceProjection n r M e x)‖ ^ 2 < 6 * K at hgood
    nlinarith
  have h9 : 9 * ‖frozenChordJetChartSynthesis (M := M)
      fixed hn hfrequency e A target htarget
        (chordJetNormalSourceProjection n r M e x)‖ ≤ L :=
    (mul_le_mul_of_nonneg_left hnorm (by norm_num)).trans hthreshold
  have hmesh' : 9 * ‖frozenChordJetChartSynthesis (M := M)
      fixed hn hfrequency e A target htarget
        (chordJetNormalSourceProjection n r M e x)‖ * (4 / N) ≤
        lower - margin :=
    (mul_le_mul_of_nonneg_right h9 (by positivity)).trans hmesh
  exact frozenChordSampledNormalJet_vector_uniformLower_of_grid
    fixed hn hN hfrequency e A target htarget x hgrid hmesh' hp₁ hp₂

#print axioms frozenChordSampledNormalJet_vector_uniformLower_on_goodEvent

end

end MMNNTrain
