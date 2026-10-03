import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetSampledNormIdentity
import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetProjectedL2Covariance

/-!
# Uniform first-order chart bound for the actual sampled normal chord jet

The pathwise smooth-core rectangle estimate and the exact `L²` realization
give a dimension-free bound for the sampled field and both first partials.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- One projected chart Hilbert norm bounds the sampled field and both first
chart derivatives, uniformly over output coordinates and chart points. -/
theorem frozenChordSampledNormalJet_uniformC1_le_chartSynthesis
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target)
    (x : EuclideanSpace ℝ (Fin n × Fin r)) (i : Fin r)
    {u v : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) (hv : v ∈ Icc (-1 : ℝ) 1) :
    ‖frozenChordSampledNormalJet (M := M) fixed e A target x i 0 (u, v)‖ ≤
        9 * ‖frozenChordJetChartSynthesis (M := M)
          fixed hn hfrequency e A target htarget
            (chordJetNormalSourceProjection n r M e x)‖ ∧
    ‖frozenChordSampledNormalJet (M := M) fixed e A target x i 1 (u, v)‖ ≤
        9 * ‖frozenChordJetChartSynthesis (M := M)
          fixed hn hfrequency e A target htarget
            (chordJetNormalSourceProjection n r M e x)‖ ∧
    ‖frozenChordSampledNormalJet (M := M) fixed e A target x i 2 (u, v)‖ ≤
        9 * ‖frozenChordJetChartSynthesis (M := M)
          fixed hn hfrequency e A target htarget
            (chordJetNormalSourceProjection n r M e x)‖ := by
  have hC1 := frozenChordSampledNormalJet_H3_to_C1 (M := M)
    fixed hn hfrequency e A target htarget x i hu hv
  have hnorm := frozenChordSampledNormalJet_H3Norm_le_chartSynthesis (M := M)
    fixed hn hfrequency e A target htarget x i
  rw [chordJetNormalSourceProjection_eq_normalFlatMap] 
  exact ⟨hC1.1.trans (mul_le_mul_of_nonneg_left hnorm (by norm_num)),
    hC1.2.1.trans (mul_le_mul_of_nonneg_left hnorm (by norm_num)),
    hC1.2.2.trans (mul_le_mul_of_nonneg_left hnorm (by norm_num))⟩

#print axioms frozenChordSampledNormalJet_uniformC1_le_chartSynthesis

end

end MMNNTrain
