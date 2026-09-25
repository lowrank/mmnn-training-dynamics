import MMNNTrain.InitializationFrozenHiddenTaylorChordJetUniformC1
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Uniform endpoint modulus for the sampled frozen normal chord field

The same projected chart Hilbert norm controls both first endpoint
derivatives. Applying the one-dimensional mean-value theorem twice gives a
pathwise modulus on the entire compactified endpoint square. This estimate
does not assert a probability bound for that Hilbert norm.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- The zeroth sampled normal chord field is Lipschitz in the two endpoints,
with a single pathwise chart-synthesis norm controlling both directions. -/
theorem frozenChordSampledNormalJet_zero_endpoint_modulus
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target)
    (x : EuclideanSpace ℝ (Fin n × Fin r)) (i : Fin r)
    {u u' v v' : ℝ}
    (hu : u ∈ Icc (-1 : ℝ) 1) (hu' : u' ∈ Icc (-1 : ℝ) 1)
    (hv : v ∈ Icc (-1 : ℝ) 1) (hv' : v' ∈ Icc (-1 : ℝ) 1) :
    ‖frozenChordSampledNormalJet (M := M) fixed e A target x i 0 (u', v') -
        frozenChordSampledNormalJet (M := M) fixed e A target x i 0 (u, v)‖ ≤
      9 * ‖frozenChordJetChartSynthesis (M := M)
        fixed hn hfrequency e A target htarget
          (chordJetNormalSourceProjection n r M e x)‖ *
        (‖u' - u‖ + ‖v' - v‖) := by
  let F := frozenChordSampledNormalJet (M := M) fixed e A target x i
  let C := 9 * ‖frozenChordJetChartSynthesis (M := M)
    fixed hn hfrequency e A target htarget
      (chordJetNormalSourceProjection n r M e x)‖
  have hjet := frozenChordSampledNormalJet_jet3Mixed (M := M)
    fixed hn hfrequency e A target htarget x i
  have hleft : ‖F 0 (u', v') - F 0 (u, v')‖ ≤ C * ‖u' - u‖ := by
    apply (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t ↦ F 0 (t, v')) (f' := fun t ↦ F 1 (t, v'))
    · intro t ht
      exact (hjet.jet3.zero_left t v').hasDerivWithinAt
    · intro t ht
      exact (frozenChordSampledNormalJet_uniformC1_le_chartSynthesis (M := M)
        fixed hn hfrequency e A target htarget x i ht hv').2.1
    · exact hu
    · exact hu'
  have hright : ‖F 0 (u, v') - F 0 (u, v)‖ ≤ C * ‖v' - v‖ := by
    apply (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t ↦ F 0 (u, t)) (f' := fun t ↦ F 2 (u, t))
    · intro t ht
      exact (hjet.jet3.zero_right u t).hasDerivWithinAt
    · intro t ht
      exact (frozenChordSampledNormalJet_uniformC1_le_chartSynthesis (M := M)
        fixed hn hfrequency e A target htarget x i hu ht).2.2
    · exact hv
    · exact hv'
  calc
    ‖F 0 (u', v') - F 0 (u, v)‖ ≤
        ‖F 0 (u', v') - F 0 (u, v')‖ + ‖F 0 (u, v') - F 0 (u, v)‖ := by
      convert norm_add_le (F 0 (u', v') - F 0 (u, v'))
        (F 0 (u, v') - F 0 (u, v)) using 1
      abel
    _ ≤ C * ‖u' - u‖ + C * ‖v' - v‖ := add_le_add hleft hright
    _ = C * (‖u' - u‖ + ‖v' - v‖) := by ring

#print axioms frozenChordSampledNormalJet_zero_endpoint_modulus

end

end MMNNTrain
