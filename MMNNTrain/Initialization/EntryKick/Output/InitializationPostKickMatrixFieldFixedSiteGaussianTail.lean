import MMNNTrain.Model.Initialization.InitializationIndependence
import MMNNTrain.Initialization.ProbabilityBounds.InitializationTails
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationAmplitudeGaussianVector
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickResponseMatrixPrimitive

/-!
# Fixed-site Gaussian cancellation in the initialized matrix field

Only the initialized output amplitudes are random in this fixed-site lemma.
The outer rows, phases, site, and direction are deterministic. This is the
clean-checkout-safe Gaussian input for a later deterministic site-direction
net; no adaptive substitution or uniform-field assertion is made here.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable section

/-- The exact Gaussian variance proxy of a fixed-site matrix-field
quadratic projection. -/
def postKickInitializedMatrixFieldVarianceProxy {n r : ℕ}
    (W : Fin n → Fin r → ℝ) (B : Fin n → ℝ)
    (z u : Fin r → ℝ) : ℝ≥0 :=
  ∑ k, NNReal.mk
    (((∑ i, u i * W k i) ^ 2 *
      Real.sin (B k + ∑ i, W k i * z i)) ^ 2) (sq_nonneg _) * trainableVariance n

private theorem coe_postKickInitializedMatrixFieldVarianceProxy {n r : ℕ}
    (W : Fin n → Fin r → ℝ) (B : Fin n → ℝ)
    (z u : Fin r → ℝ) :
    (postKickInitializedMatrixFieldVarianceProxy W B z u : ℝ) =
      (trainableVariance n : ℝ) *
        ∑ k, ((∑ i, u i * W k i) ^ 2 *
          Real.sin (B k + ∑ i, W k i * z i)) ^ 2 := by
  unfold postKickInitializedMatrixFieldVarianceProxy
  simp only [NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_mk]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Independence of initialized output amplitudes yields a scalar
sub-Gaussian matrix-field projection with its exact variance. -/
theorem postKickInitializedMatrixField_hasSubgaussianMGF
    {n r : ℕ} (W : Fin n → Fin r → ℝ) (B : Fin n → ℝ)
    (z u : Fin r → ℝ) :
    HasSubgaussianMGF
      (fun sample : InitializationCoordinate n r → ℝ ↦
        postKickAnchoredMatrixFieldQuadratic W B z u
          (initializationOutputAmplitudeVector n r sample))
      (postKickInitializedMatrixFieldVarianceProxy W B z u)
      (initializationProbabilitySpace n r) := by
  let a : Fin n → ℝ := fun k ↦
    (∑ i, u i * W k i) ^ 2 * Real.sin (B k + ∑ i, W k i * z i)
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

/-- Exact fixed-site two-sided Gaussian cancellation tail, with no rowwise
amplitude maximum or coordinate union bound. -/
theorem postKickInitializedMatrixField_absTail
    {n r : ℕ} (W : Fin n → Fin r → ℝ) (B : Fin n → ℝ)
    (z u : Fin r → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      {sample | t ≤ |postKickAnchoredMatrixFieldQuadratic W B z u
        (initializationOutputAmplitudeVector n r sample)|} ≤
      2 * Real.exp (-t ^ 2 /
        (2 * (postKickInitializedMatrixFieldVarianceProxy W B z u : ℝ))) := by
  let X : (InitializationCoordinate n r → ℝ) → ℝ := fun sample ↦
    postKickAnchoredMatrixFieldQuadratic W B z u
      (initializationOutputAmplitudeVector n r sample)
  have hMGF := postKickInitializedMatrixField_hasSubgaussianMGF W B z u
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
        (2 * (postKickInitializedMatrixFieldVarianceProxy W B z u : ℝ))) := by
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
        (2 * (postKickInitializedMatrixFieldVarianceProxy W B z u : ℝ))) := by
      linarith

/-- At every fixed site and direction, the exact Gaussian variance is
bounded by the directional fourth moment of the outer rows. -/
theorem postKickInitializedMatrixField_variance_le_rowFourth
    {n r : ℕ} (W : Fin n → Fin r → ℝ) (B : Fin n → ℝ)
    (z u : Fin r → ℝ) :
    (postKickInitializedMatrixFieldVarianceProxy W B z u : ℝ) ≤
      (trainableVariance n : ℝ) *
        ∑ k, (∑ i, u i * W k i) ^ 4 := by
  rw [coe_postKickInitializedMatrixFieldVarianceProxy]
  apply mul_le_mul_of_nonneg_left _ (NNReal.coe_nonneg _)
  apply Finset.sum_le_sum
  intro k _
  have hs := Real.sin_sq_le_one (B k + ∑ i, W k i * z i)
  have hq := sq_nonneg ((∑ i, u i * W k i) ^ 2)
  nlinarith [mul_nonneg hq (sub_nonneg.mpr hs)]

#print axioms postKickInitializedMatrixField_absTail
#print axioms postKickInitializedMatrixField_variance_le_rowFourth

end

end MMNNTrain
