import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetSampledRectangle

/-!
# Sampled chord-jet energy in the actual chart Hilbert space

The smooth pathwise jet and the `L²` Gaussian synthesis represent the same
ten scalar fields.  Consequently the pathwise `H³` energy at one output
coordinate is bounded by the norm of the full chart synthesis.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The smooth sampled jet's `H³` energy is the fixed-output slice of the
actual projected chart Hilbert-space norm. -/
theorem frozenChordSampledNormalJet_H3Norm_sq_eq_chartSlice
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target)
    (x : EuclideanSpace ℝ (Fin n × Fin r)) (i : Fin r) :
    chordCoefficientJet3MixedH3Norm
      (frozenChordSampledNormalJet (M := M) fixed e A target x i)
      (frozenChordSampledNormalJet_jet3Mixed (M := M)
        fixed hn hfrequency e A target htarget x i) ^ 2 =
      ∑ j : Fin 10,
        ‖frozenChordJetChartSynthesis (M := M) fixed hn hfrequency e A target htarget
          (outerWeightMatrixEuclideanCoordinates n r
            (outerWeightNormalFlatMap n r M e x)) (j, i)‖ ^ 2 := by
  let S := frozenChordJetChartSynthesis (M := M) fixed hn hfrequency e A target htarget
    (outerWeightMatrixEuclideanCoordinates n r (outerWeightNormalFlatMap n r M e x))
  let F := frozenChordSampledNormalJet (M := M) fixed e A target x i
  have hae (j : Fin 10) : (S (j, i) : ℝ × ℝ → ℝ) =ᵐ[
      normalizedIntervalMeasure.prod normalizedIntervalMeasure] F j :=
    frozenChordSampledNormalJet_ae_synthesis (M := M)
      fixed hn hfrequency e A target htarget x i j
  have hmem (j : Fin 10) :
      MemLp (F j) 2 (normalizedIntervalMeasure.prod normalizedIntervalMeasure) :=
    (memLp_congr_ae (hae j)).mp (Lp.memLp (S (j, i)))
  have hint (j : Fin 10) :
      Integrable (fun p : ℝ × ℝ ↦ ‖F j p‖ ^ 2)
        (normalizedIntervalMeasure.prod normalizedIntervalMeasure) :=
    (hmem j).integrable_norm_pow (by norm_num)
  rw [chordCoefficientJet3MixedH3Norm_sq F _ hint]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hae j] with p hp
  rw [hp, Real.inner_apply]
  simp only [Real.norm_eq_abs, sq_abs]
  ring

/-- The fixed-output smooth jet energy is bounded by the energy of all
output coordinates in the projected Gaussian chart synthesis. -/
theorem frozenChordSampledNormalJet_H3Norm_sq_le_chartSynthesis
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target)
    (x : EuclideanSpace ℝ (Fin n × Fin r)) (i : Fin r) :
    chordCoefficientJet3MixedH3Norm
      (frozenChordSampledNormalJet (M := M) fixed e A target x i)
      (frozenChordSampledNormalJet_jet3Mixed (M := M)
        fixed hn hfrequency e A target htarget x i) ^ 2 ≤
      ‖frozenChordJetChartSynthesis (M := M) fixed hn hfrequency e A target htarget
        (outerWeightMatrixEuclideanCoordinates n r
          (outerWeightNormalFlatMap n r M e x))‖ ^ 2 := by
  rw [frozenChordSampledNormalJet_H3Norm_sq_eq_chartSlice]
  rw [PiLp.norm_sq_eq_of_L2]
  rw [← Finset.univ_product_univ, Finset.sum_product]
  apply Finset.sum_le_sum
  intro j hj
  exact Finset.single_le_sum
    (fun i' _ ↦ sq_nonneg
      ‖frozenChordJetChartSynthesis (M := M) fixed hn hfrequency e A target htarget
        (outerWeightMatrixEuclideanCoordinates n r
          (outerWeightNormalFlatMap n r M e x)) (j, i')‖)
    (Finset.mem_univ i)

/-- The pathwise sampled `H³` norm is controlled by the actual projected
chart-L² synthesis norm, with no null-set exception in the source sample. -/
theorem frozenChordSampledNormalJet_H3Norm_le_chartSynthesis
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target)
    (x : EuclideanSpace ℝ (Fin n × Fin r)) (i : Fin r) :
    chordCoefficientJet3MixedH3Norm
      (frozenChordSampledNormalJet (M := M) fixed e A target x i)
      (frozenChordSampledNormalJet_jet3Mixed (M := M)
        fixed hn hfrequency e A target htarget x i) ≤
      ‖frozenChordJetChartSynthesis (M := M) fixed hn hfrequency e A target htarget
        (outerWeightMatrixEuclideanCoordinates n r
          (outerWeightNormalFlatMap n r M e x))‖ := by
  have hsq := frozenChordSampledNormalJet_H3Norm_sq_le_chartSynthesis
    (M := M) fixed hn hfrequency e A target htarget x i
  have hleft : 0 ≤ chordCoefficientJet3MixedH3Norm
      (frozenChordSampledNormalJet (M := M) fixed e A target x i)
      (frozenChordSampledNormalJet_jet3Mixed (M := M)
        fixed hn hfrequency e A target htarget x i) := norm_nonneg _
  have hright : 0 ≤ ‖frozenChordJetChartSynthesis (M := M)
      fixed hn hfrequency e A target htarget
      (outerWeightMatrixEuclideanCoordinates n r
        (outerWeightNormalFlatMap n r M e x))‖ := norm_nonneg _
  nlinarith

#print axioms frozenChordSampledNormalJet_H3Norm_sq_eq_chartSlice
#print axioms frozenChordSampledNormalJet_H3Norm_sq_le_chartSynthesis
#print axioms frozenChordSampledNormalJet_H3Norm_le_chartSynthesis

end

end MMNNTrain
