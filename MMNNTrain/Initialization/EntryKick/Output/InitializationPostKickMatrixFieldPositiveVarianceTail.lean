import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickMatrixFieldFixedSiteGaussianTail

/-!
# Gaussian matrix-field tail at a positive variance upper bound

An exact zero variance proxy gives a vacuous `exp (-t² / 0)` expression in
Lean's total division. Enlarging the sub-Gaussian MGF variance before applying
the tail theorem avoids that degeneracy and is valid for every frozen row
environment, including zero rows.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable section

private theorem HasSubgaussianMGF.enlargeVariance
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ)
    {c C : ℝ≥0} (h : HasSubgaussianMGF X c μ) (hc : c ≤ C) :
    HasSubgaussianMGF X C μ where
  integrable_exp_mul := h.integrable_exp_mul
  mgf_le t := by
    have hfactor : 0 ≤ t ^ 2 / 2 := by positivity
    have hbound : (c : ℝ) * (t ^ 2 / 2) ≤ (C : ℝ) * (t ^ 2 / 2) :=
      mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hc) hfactor
    exact (h.mgf_le t).trans (Real.exp_le_exp.mpr (by convert hbound using 1 <;> ring))

/-- A fixed-site initialized matrix-field tail at any strictly positive
variance upper bound.  Unlike the exact-proxy expression, this remains useful
when the exact variance is zero. -/
theorem postKickInitializedMatrixField_absTail_of_variance_le
    {n r : ℕ} (W : Fin n → Fin r → ℝ) (B : Fin n → ℝ)
    (z u : Fin r → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (V : ℝ≥0) (_hV : 0 < V)
    (hproxy : postKickInitializedMatrixFieldVarianceProxy W B z u ≤ V) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        {sample | t ≤ |postKickAnchoredMatrixFieldQuadratic W B z u
          (initializationOutputAmplitudeVector n r sample)|} ≤
      2 * Real.exp (-t ^ 2 / (2 * (V : ℝ))) := by
  let X : (InitializationCoordinate n r → ℝ) → ℝ := fun sample ↦
    postKickAnchoredMatrixFieldQuadratic W B z u
      (initializationOutputAmplitudeVector n r sample)
  have hMGF : HasSubgaussianMGF X V (initializationProbabilitySpace n r) :=
    HasSubgaussianMGF.enlargeVariance (initializationProbabilitySpace n r) X
      (postKickInitializedMatrixField_hasSubgaussianMGF W B z u) hproxy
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

#print axioms postKickInitializedMatrixField_absTail_of_variance_le

end

end MMNNTrain
