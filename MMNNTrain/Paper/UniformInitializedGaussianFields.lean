import MMNNTrain.InitializationDeterministicAnalyticCurveNet
import MMNNTrain.InitializationPostKickCombinedFieldGoodEvent

/-!
# Lemma `lem: net`: initialized fields on the manuscript analytic class

The Gaussian event is proved on a deterministic hidden-site ball.  The
analytic-class coefficient budget puts every curve value in that ball, so
the event applies simultaneously to every curve, source point, and unit
direction, even when the curve is selected after initialization.
-/

namespace MMNNTrain

noncomputable section

/-- The manuscript analytic class `‖c‖ + ‖a‖₍F₎ ≤ n⁴` lies in the hidden-site
ball of radius `2n⁵` used by the initialized Gaussian field event. -/
theorem analyticSineCurve_sum_sq_le_initializedFieldRadius_sq
    {n r : ℕ} (hn : 1 ≤ n)
    (c : EuclideanSpace ℝ (Fin r))
    (a : Fin n → EuclideanSpace ℝ (Fin r)) (ω β : Fin n → ℝ)
    (hbudget : ‖c‖ + analyticSineColumnFrobeniusNorm a ≤ (n : ℝ) ^ 4)
    (x : ℝ) :
    (∑ i, (analyticSineCurve c a ω β x i) ^ 2) ≤
      (2 * (n : ℝ) ^ 5) ^ 2 := by
  let z := analyticSineCurve c a ω β x
  have hnorm : ‖z‖ ≤ (n : ℝ) ^ 5 :=
    norm_analyticSineCurve_le_pow_five_of_budget hn c a ω β hbudget x
  have hsq : ‖z‖ ^ 2 ≤ ((n : ℝ) ^ 5) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hnorm
  have hsum : (∑ i, (z i) ^ 2) = ‖z‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp only [Real.norm_eq_abs, sq_abs]
  have hnnonneg : 0 ≤ (n : ℝ) ^ 5 := by positivity
  change (∑ i, (z i) ^ 2) ≤ _
  rw [hsum]
  nlinarith [sq_nonneg ((n : ℝ) ^ 5)]

/-- On the single initialized-field good event, both fields obey their
uniform caps on every analytic curve in `𝔠_an(4)`. This is the deterministic
passage from the value-space net to the curve statement in Lemma `lem: net`. -/
theorem initializedFields_on_analyticSineClass_of_goodEvent
    {n r : ℕ} (hn : 1 ≤ n)
    (sample : InitializationCoordinate n r → ℝ)
    (Tfirst Tmatrix H : ℝ)
    (hgood : sample ∈ initializationPostKickCombinedFieldGoodEvent
      n r (2 * (n : ℝ) ^ 5) Tfirst Tmatrix H)
    (c : EuclideanSpace ℝ (Fin r))
    (a : Fin n → EuclideanSpace ℝ (Fin r)) (ω β : Fin n → ℝ)
    (hbudget : ‖c‖ + analyticSineColumnFrobeniusNorm a ≤ (n : ℝ) ^ 4)
    (x : ℝ) (u : Fin r → ℝ) (hu : ∑ i, u i ^ 2 = 1) :
    |postKickAnchoredResponseProjection
      (decodeInitialization sample).1.outerWeight
      (decodeInitialization sample).1.outerBias
      (fun i ↦ analyticSineCurve c a ω β x i) u
      (initializationOutputAmplitudeVector n r sample)| ≤ Tfirst + H ∧
    |postKickAnchoredMatrixFieldQuadratic
      (decodeInitialization sample).1.outerWeight
      (decodeInitialization sample).1.outerBias
      (fun i ↦ analyticSineCurve c a ω β x i) u
      (initializationOutputAmplitudeVector n r sample)| ≤ Tmatrix + H := by
  exact initializationPostKickCombinedFieldGoodEvent_bounds hgood
    (fun i ↦ analyticSineCurve c a ω β x i) u
    (analyticSineCurve_sum_sq_le_initializedFieldRadius_sq hn c a ω β hbudget x) hu

#print axioms analyticSineCurve_sum_sq_le_initializedFieldRadius_sq
#print axioms initializedFields_on_analyticSineClass_of_goodEvent

end

end MMNNTrain
