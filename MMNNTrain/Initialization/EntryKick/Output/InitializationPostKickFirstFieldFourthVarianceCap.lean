import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickFirstFieldFixedSite
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterRowFourthEnvironmentEvent
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickMatrixFieldRandomEnvironmentTail

/-!
# First-field Gaussian variance on the concrete row-fourth event

The manuscript's all-unit-direction fourth-moment row event also controls the
quadratic row covariance by finite Cauchy--Schwarz.  This gives a positive
`1/r` variance cap for each initialized first-field projection, without a
separate sample-covariance concentration event.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable section

/-- Finite Cauchy--Schwarz converts the directional fourth moment to a
second-moment bound. -/
private theorem sum_rowProjection_sq_sq_le_card_mul_fourth
    {n r : ℕ} (W : Fin n → Fin r → ℝ) (u : Fin r → ℝ) :
    (∑ k : Fin n, (∑ i, u i * W k i) ^ 2) ^ 2 ≤
      (n : ℝ) * ∑ k : Fin n, (∑ i, u i * W k i) ^ 4 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ : Finset (Fin n))
    (fun k ↦ (∑ i, u i * W k i) ^ 2) (fun _ ↦ (1 : ℝ))
  simpa [← pow_mul, mul_comm] using h

/-- The concrete all-unit row-fourth event gives the positive directional
`1/r` cap on the exact initialized first-field Gaussian variance. -/
theorem postKickInitializedFirstField_variance_le_inv_rank_of_rowFourthEnvironment
    {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (e : NonAmplitudeEnvironment n r)
    (he : e ∈ outerRowFourthEnvironmentGoodEvent n r)
    (z u : Fin r → ℝ) (hu : ∑ i, u i ^ 2 = 1) :
    (postKickInitializedFirstFieldVarianceProxy
      (postKickMatrixEnvironmentOuterWeight e)
      (postKickMatrixEnvironmentOuterBias e) z u : ℝ) ≤ 1 / (r : ℝ) := by
  let W := postKickMatrixEnvironmentOuterWeight e
  let S := ∑ k : Fin n, (∑ i, u i * W k i) ^ 2
  let F := ∑ k : Fin n, (∑ i, u i * W k i) ^ 4
  let x : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 u
  have hxSq : ‖x‖ ^ 2 = ∑ i, u i ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
  have hx : ‖x‖ = 1 := by
    rw [hu] at hxSq
    nlinarith [norm_nonneg x]
  have hW (k : Fin n) (i : Fin r) :
      initialOuterWeightFromEnvironment e k i = W k i := by
    rfl
  have hfourth : F ≤ 2 * (n : ℝ) / (r : ℝ) ^ 2 := by
    have h := he.2 x hx
    simpa only [F, hW] using h
  have hcs : S ^ 2 ≤ (n : ℝ) * F :=
    sum_rowProjection_sq_sq_le_card_mul_fourth W u
  have hSnonneg : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast hn
  have hrreal : 0 < (r : ℝ) := by exact_mod_cast hr
  have hSsq : S ^ 2 ≤ 2 * (n : ℝ) ^ 2 / (r : ℝ) ^ 2 := by
    calc
      S ^ 2 ≤ (n : ℝ) * F := hcs
      _ ≤ (n : ℝ) * (2 * (n : ℝ) / (r : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hfourth hnreal.le
      _ = 2 * (n : ℝ) ^ 2 / (r : ℝ) ^ 2 := by ring
  have hSbound : S ≤ 3 * (n : ℝ) / (r : ℝ) := by
    have htarget : 0 ≤ 3 * (n : ℝ) / (r : ℝ) := by positivity
    have hsq : S ^ 2 ≤ (3 * (n : ℝ) / (r : ℝ)) ^ 2 := by
      calc
        S ^ 2 ≤ 2 * (n : ℝ) ^ 2 / (r : ℝ) ^ 2 := hSsq
        _ ≤ (3 * (n : ℝ) / (r : ℝ)) ^ 2 := by
          have hh : 0 ≤ ((n : ℝ) / (r : ℝ)) ^ 2 := sq_nonneg _
          have hident : 2 * (n : ℝ) ^ 2 / (r : ℝ) ^ 2 =
              2 * ((n : ℝ) / (r : ℝ)) ^ 2 := by ring
          rw [hident]
          have htargetEq : (3 * (n : ℝ) / (r : ℝ)) ^ 2 =
              9 * ((n : ℝ) / (r : ℝ)) ^ 2 := by ring
          rw [htargetEq]
          nlinarith [hh]
    nlinarith
  calc
    (postKickInitializedFirstFieldVarianceProxy W
      (postKickMatrixEnvironmentOuterBias e) z u : ℝ) ≤
        (trainableVariance n : ℝ) * S :=
      postKickInitializedFirstField_variance_le_rowCovariance W
        (postKickMatrixEnvironmentOuterBias e) z u
    _ ≤ (trainableVariance n : ℝ) * (3 * (n : ℝ) / (r : ℝ)) :=
      mul_le_mul_of_nonneg_left hSbound (NNReal.coe_nonneg _)
    _ = 1 / (r : ℝ) := by
      rw [trainableVariance_coe]
      field_simp

private theorem HasSubgaussianMGF.enlargeFirstFieldVariance
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ)
    {c C : ℝ≥0} (h : HasSubgaussianMGF X c μ) (hc : c ≤ C) :
    HasSubgaussianMGF X C μ where
  integrable_exp_mul := h.integrable_exp_mul
  mgf_le t := by
    have hfactor : 0 ≤ t ^ 2 / 2 := by positivity
    have hbound : (c : ℝ) * (t ^ 2 / 2) ≤ (C : ℝ) * (t ^ 2 / 2) :=
      mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hc) hfactor
    exact (h.mgf_le t).trans
      (Real.exp_le_exp.mpr (by convert hbound using 1 <;> ring))

/-- Enlarging the first-field MGF variance before applying the Gaussian tail
avoids Lean's total-division degeneration when the exact variance is zero. -/
theorem postKickInitializedFirstField_absTail_of_variance_le
    {n r : ℕ} (W : Fin n → Fin r → ℝ) (B : Fin n → ℝ)
    (z u : Fin r → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (V : ℝ≥0) (_hV : 0 < V)
    (hproxy : postKickInitializedFirstFieldVarianceProxy W B z u ≤ V) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        {sample | t ≤ |postKickAnchoredResponseProjection W B z u
          (initializationOutputAmplitudeVector n r sample)|} ≤
      2 * Real.exp (-t ^ 2 / (2 * (V : ℝ))) := by
  let X : (InitializationCoordinate n r → ℝ) → ℝ := fun sample ↦
    postKickAnchoredResponseProjection W B z u
      (initializationOutputAmplitudeVector n r sample)
  have hMGF : HasSubgaussianMGF X V (initializationProbabilitySpace n r) :=
    HasSubgaussianMGF.enlargeFirstFieldVariance
      (initializationProbabilitySpace n r) X
      (postKickInitializedFirstField_hasSubgaussianMGF W B z u) hproxy
  have hPos := hMGF.measure_ge_le ht
  have hNeg := hMGF.neg.measure_ge_le ht
  have hset : {sample | t ≤ |X sample|} =
      {sample | t ≤ X sample} ∪ {sample | t ≤ -X sample} := by
    ext sample
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    exact le_abs
  rw [hset]
  have hNeg' : (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        {sample | t ≤ -X sample} ≤
      Real.exp (-t ^ 2 / (2 * (V : ℝ))) := by
    simpa only [Pi.neg_apply] using hNeg
  calc
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        ({sample | t ≤ X sample} ∪ {sample | t ≤ -X sample}) ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real {sample | t ≤ X sample} +
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real {sample | t ≤ -X sample} :=
      measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-t ^ 2 / (2 * (V : ℝ))) := by
      linarith

#print axioms postKickInitializedFirstField_variance_le_inv_rank_of_rowFourthEnvironment
#print axioms postKickInitializedFirstField_absTail_of_variance_le

end

end MMNNTrain
