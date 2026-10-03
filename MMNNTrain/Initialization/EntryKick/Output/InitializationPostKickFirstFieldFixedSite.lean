import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickMatrixFieldFixedSiteGaussianTail

/-!
# Fixed-site initialized first vector field

The manuscript's first field is the cosine-weighted outer-row response.
At a deterministic hidden site and test direction, its initialized amplitude
projection is centered sub-Gaussian.  The basic row-covariance event controls
its exact variance, uniformly in the site and phases.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable section

/-- Exact amplitude-Gaussian variance of a first-field projection. -/
def postKickInitializedFirstFieldVarianceProxy {n r : ℕ}
    (W : Fin n → Fin r → ℝ) (B : Fin n → ℝ)
    (z u : Fin r → ℝ) : ℝ≥0 :=
  ∑ k, NNReal.mk
    (((∑ i, u i * W k i) *
      Real.cos (B k + ∑ i, W k i * z i)) ^ 2) (sq_nonneg _) * trainableVariance n

private theorem coe_postKickInitializedFirstFieldVarianceProxy {n r : ℕ}
    (W : Fin n → Fin r → ℝ) (B : Fin n → ℝ)
    (z u : Fin r → ℝ) :
    (postKickInitializedFirstFieldVarianceProxy W B z u : ℝ) =
      (trainableVariance n : ℝ) *
        ∑ k, ((∑ i, u i * W k i) *
          Real.cos (B k + ∑ i, W k i * z i)) ^ 2 := by
  unfold postKickInitializedFirstFieldVarianceProxy
  simp only [NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_mk]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- The first-field projection is a Gaussian linear form in the initialized
output amplitudes at each deterministic site and direction. -/
theorem postKickInitializedFirstField_hasSubgaussianMGF
    {n r : ℕ} (W : Fin n → Fin r → ℝ) (B : Fin n → ℝ)
    (z u : Fin r → ℝ) :
    HasSubgaussianMGF
      (fun sample : InitializationCoordinate n r → ℝ ↦
        postKickAnchoredResponseProjection W B z u
          (initializationOutputAmplitudeVector n r sample))
      (postKickInitializedFirstFieldVarianceProxy W B z u)
      (initializationProbabilitySpace n r) := by
  let a : Fin n → ℝ := fun k ↦
    (∑ i, u i * W k i) * Real.cos (B k + ∑ i, W k i * z i)
  have hRaw : iIndepFun (fun k (sample : InitializationCoordinate n r → ℝ) ↦
      sample (.outputAmplitude k)) (initializationProbabilitySpace n r) := by
    apply (initialization_iIndepFun n r).precomp
    intro i j hij
    injection hij
  have hScaled : iIndepFun (fun k (sample : InitializationCoordinate n r → ℝ) ↦
      a k * sample (.outputAmplitude k)) (initializationProbabilitySpace n r) := by
    change iIndepFun (fun k ↦ (fun x ↦ a k * x) ∘
      fun sample : InitializationCoordinate n r → ℝ ↦ sample (.outputAmplitude k))
      (initializationProbabilitySpace n r)
    exact hRaw.comp (fun k x ↦ a k * x) (fun k ↦ measurable_const_mul (a k))
  have hSum := HasSubgaussianMGF.sum_of_iIndepFun hScaled (s := Finset.univ)
    (fun k _ ↦ (initialization_outputAmplitude_hasSubgaussianMGF n r k).const_mul (a k))
  change HasSubgaussianMGF
    (fun sample : InitializationCoordinate n r → ℝ ↦
      ∑ k, a k * sample (.outputAmplitude k))
    (∑ k, ⟨a k ^ 2, sq_nonneg _⟩ * trainableVariance n)
    (initializationProbabilitySpace n r)
  exact hSum

/-- The exact first-field projection variance is bounded by the outer-row
covariance quadratic form, uniformly in the hidden site and phases. -/
theorem postKickInitializedFirstField_variance_le_rowCovariance
    {n r : ℕ} (W : Fin n → Fin r → ℝ) (B : Fin n → ℝ)
    (z u : Fin r → ℝ) :
    (postKickInitializedFirstFieldVarianceProxy W B z u : ℝ) ≤
      (trainableVariance n : ℝ) * ∑ k, (∑ i, u i * W k i) ^ 2 := by
  rw [coe_postKickInitializedFirstFieldVarianceProxy]
  apply mul_le_mul_of_nonneg_left _ (NNReal.coe_nonneg _)
  apply Finset.sum_le_sum
  intro k _
  have hcos := Real.cos_sq_le_one (B k + ∑ i, W k i * z i)
  have hq := sq_nonneg (∑ i, u i * W k i)
  nlinarith [mul_nonneg hq (sub_nonneg.mpr hcos)]

/-- On the manuscript's basic row-covariance event, every deterministic-site
first-field projection has variance at most `2/(9r)` times direction energy. -/
theorem postKickInitializedFirstField_variance_le_of_rowCovariance
    {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (W : Fin n → Fin r → ℝ) (B : Fin n → ℝ)
    (z u : Fin r → ℝ)
    (hrow : ∑ k, (∑ i, u i * W k i) ^ 2 ≤
      2 * (n : ℝ) / (3 * (r : ℝ)) * ∑ i, u i ^ 2) :
    (postKickInitializedFirstFieldVarianceProxy W B z u : ℝ) ≤
      2 / (9 * (r : ℝ)) * ∑ i, u i ^ 2 := by
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast hn
  calc
    (postKickInitializedFirstFieldVarianceProxy W B z u : ℝ) ≤
        (trainableVariance n : ℝ) * ∑ k, (∑ i, u i * W k i) ^ 2 :=
      postKickInitializedFirstField_variance_le_rowCovariance W B z u
    _ ≤ (trainableVariance n : ℝ) *
        (2 * (n : ℝ) / (3 * (r : ℝ)) * ∑ i, u i ^ 2) :=
      mul_le_mul_of_nonneg_left hrow (NNReal.coe_nonneg _)
    _ = 2 / (9 * (r : ℝ)) * ∑ i, u i ^ 2 := by
      rw [trainableVariance_coe]
      field_simp
      ring

/-- Two-sided fixed-site Gaussian cancellation for the literal first-field
projection, before any adaptive choice of hidden site. -/
theorem postKickInitializedFirstField_absTail
    {n r : ℕ} (W : Fin n → Fin r → ℝ) (B : Fin n → ℝ)
    (z u : Fin r → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        {sample | t ≤ |postKickAnchoredResponseProjection W B z u
          (initializationOutputAmplitudeVector n r sample)|} ≤
      2 * Real.exp (-t ^ 2 /
        (2 * (postKickInitializedFirstFieldVarianceProxy W B z u : ℝ))) := by
  let X : (InitializationCoordinate n r → ℝ) → ℝ := fun sample ↦
    postKickAnchoredResponseProjection W B z u
      (initializationOutputAmplitudeVector n r sample)
  have hMGF := postKickInitializedFirstField_hasSubgaussianMGF W B z u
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
      Real.exp (-t ^ 2 /
        (2 * (postKickInitializedFirstFieldVarianceProxy W B z u : ℝ))) := by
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
    _ ≤ 2 * Real.exp (-t ^ 2 /
        (2 * (postKickInitializedFirstFieldVarianceProxy W B z u : ℝ))) := by
      linarith

#print axioms postKickInitializedFirstField_variance_le_of_rowCovariance
#print axioms postKickInitializedFirstField_absTail

end

end MMNNTrain
