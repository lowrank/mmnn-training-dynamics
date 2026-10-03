import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetSampledNormIdentity
import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetProjectedL2Covariance

/-!
# Vector-valued sampled normal chord-jet bound

The full chart Hilbert norm controls the Euclidean norm across all output
coordinates. Summing the exact squared slice energies avoids a `sqrt r` loss.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The output slices partition the squared chart synthesis norm exactly. -/
theorem frozenChordSampledNormalJet_sum_H3Norm_sq_eq_chartSynthesis
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target)
    (x : EuclideanSpace ℝ (Fin n × Fin r)) :
    (∑ i : Fin r,
      chordCoefficientJet3MixedH3Norm
        (frozenChordSampledNormalJet (M := M) fixed e A target x i)
        (frozenChordSampledNormalJet_jet3Mixed (M := M)
          fixed hn hfrequency e A target htarget x i) ^ 2) =
      ‖frozenChordJetChartSynthesis (M := M) fixed hn hfrequency e A target htarget
        (chordJetNormalSourceProjection n r M e x)‖ ^ 2 := by
  conv_lhs =>
    arg 2
    ext i
    rw [frozenChordSampledNormalJet_H3Norm_sq_eq_chartSlice
      (M := M) fixed hn hfrequency e A target htarget x i]
  rw [chordJetNormalSourceProjection_eq_normalFlatMap, PiLp.norm_sq_eq_of_L2]
  rw [← Finset.univ_product_univ, Finset.sum_product]
  exact Finset.sum_comm

/-- A single chart Hilbert norm controls the Euclidean output vector of each
of the field and its first chart derivatives, with no width-dependent factor. -/
theorem frozenChordSampledNormalJet_vector_uniformC1_le_chartSynthesis
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target)
    (x : EuclideanSpace ℝ (Fin n × Fin r))
    {u v : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) (hv : v ∈ Icc (-1 : ℝ) 1)
    (j : Fin 10) (hj : j = 0 ∨ j = 1 ∨ j = 2) :
    ‖(WithLp.toLp 2 (fun i : Fin r ↦
        frozenChordSampledNormalJet (M := M) fixed e A target x i j (u, v)) :
        EuclideanSpace ℝ (Fin r))‖ ≤
      9 * ‖frozenChordJetChartSynthesis (M := M)
        fixed hn hfrequency e A target htarget
          (chordJetNormalSourceProjection n r M e x)‖ := by
  let S := frozenChordJetChartSynthesis (M := M) fixed hn hfrequency e A target htarget
    (chordJetNormalSourceProjection n r M e x)
  let H (i : Fin r) := chordCoefficientJet3MixedH3Norm
    (frozenChordSampledNormalJet (M := M) fixed e A target x i)
    (frozenChordSampledNormalJet_jet3Mixed (M := M)
      fixed hn hfrequency e A target htarget x i)
  have hcoordinate (i : Fin r) :
      ‖frozenChordSampledNormalJet (M := M) fixed e A target x i j (u, v)‖ ≤
        9 * H i := by
    have hC1 := frozenChordSampledNormalJet_H3_to_C1 (M := M)
      fixed hn hfrequency e A target htarget x i hu hv
    rcases hj with rfl | rfl | rfl
    · exact hC1.1
    · exact hC1.2.1
    · exact hC1.2.2
  have hnormsq :
      ‖(WithLp.toLp 2 (fun i : Fin r ↦
          frozenChordSampledNormalJet (M := M) fixed e A target x i j (u, v)) :
          EuclideanSpace ℝ (Fin r))‖ ^ 2 ≤ (9 * ‖S‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc
      (∑ i : Fin r,
          ‖frozenChordSampledNormalJet (M := M) fixed e A target x i j (u, v)‖ ^ 2) ≤
          ∑ i : Fin r, (9 * H i) ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).mpr
          (hcoordinate i)
      _ = (9 * ‖S‖) ^ 2 := by
        simp_rw [mul_pow]
        rw [← Finset.mul_sum]
        have hsum := frozenChordSampledNormalJet_sum_H3Norm_sq_eq_chartSynthesis
          (M := M) fixed hn hfrequency e A target htarget x
        change (∑ i : Fin r, H i ^ 2) = ‖S‖ ^ 2 at hsum
        rw [hsum]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).mp
    hnormsq

#print axioms frozenChordSampledNormalJet_sum_H3Norm_sq_eq_chartSynthesis
#print axioms frozenChordSampledNormalJet_vector_uniformC1_le_chartSynthesis

end

end MMNNTrain
