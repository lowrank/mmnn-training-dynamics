import MMNNTrain.InitializationDirectTaylorH10ActualComplementC8
import MMNNTrain.InitializationDirectTaylorH10ActualComplementHilbertSchmidt

/-!
Pointwise control by the full direct-Taylor `H^10` source operator.

The conditional Markov tail controls the norm of one assembled `H^10` field.
This file identifies that field with the literal actual source synthesis,
including its Taylor remainder, so the local Sobolev embedding turns the
operator tail into a pointwise derivative-through-order-eight estimate.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The `H^10` jet of the amplitude-weighted direct-Taylor remainder
synthesis is its corresponding coordinate in the assembled remainder field. -/
theorem sourceInitialAmplitudeDirectTaylorRemainderSynthesis_h10Jet_eq
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) (hM : 10 ≤ M)
    (xi : Fin n → ℝ) (q : Option (Fin r)) :
    normalizedIntervalH10JetOfContDiff
      (sourceInitialAmplitudeDirectTaylorRemainderSynthesis e M xi q)
      (sourceInitialAmplitudeDirectTaylorRemainderSynthesis_contDiff e M hM xi q) =
      (sourceInitialAmplitudeDirectTaylorRemainderH10JetLinearMap e M hM xi) q := by
  have hsum := normalizedIntervalH10JetOfContDiff_finset_sum_mul
    (Finset.univ : Finset (Fin n)) xi
    (fun k ↦ sourceInitialAmplitudeDirectTaylorRemainderFunction
      (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
      (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 q k M)
    (fun k ↦ sourceInitialAmplitudeDirectTaylorRemainderContDiff
      (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
      (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 q k M hM)
  rw [sourceInitialAmplitudeDirectTaylorRemainderH10JetLinearMap_apply]
  simp only [sourceInitialAmplitudeDirectTaylorRemainderH10JetFieldColumn]
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  change normalizedIntervalH10JetOfContDiff
      (fun x ↦ ∑ k, xi k * sourceInitialAmplitudeDirectTaylorRemainderFunction
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 q k M x)
      (sourceInitialAmplitudeDirectTaylorRemainderSynthesis_contDiff e M hM xi q) =
    ∑ k, xi k • sourceInitialAmplitudeDirectTaylorRemainderH10JetColumn e q k M hM
  simpa only [sourceInitialAmplitudeDirectTaylorRemainderH10JetColumn,
    sourceInitialAmplitudeDirectTaylorRemainderH10Jet] using hsum

/-- The literal actual source synthesis is smooth through the Sobolev orders
used for its pointwise derivative estimates. -/
theorem sourceInitialAmplitudeActualSynthesis_contDiff
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) (hM : 10 ≤ M)
    (xi : Fin n → ℝ) (q : Option (Fin r)) :
    ContDiff ℝ 10 (sourceInitialAmplitudeActualSynthesis e xi q) := by
  rw [sourceInitialAmplitudeActualSynthesis_eq_directTaylor_add_remainder e M xi q]
  exact (sourceInitialAmplitudeDirectTaylorSynthesis_contDiff e M xi q).add
    (sourceInitialAmplitudeDirectTaylorRemainderSynthesis_contDiff e M hM xi q)

/-- The full direct-plus-remainder `H^10` operator is the actual-source jet
in every output/response component. -/
theorem sourceInitialAmplitudeActualSynthesis_h10Jet_eq_full
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) (hM : 10 ≤ M)
    (xi : Fin n → ℝ) (q : Option (Fin r)) :
    normalizedIntervalH10JetOfContDiff
      (sourceInitialAmplitudeActualSynthesis e xi q)
      (sourceInitialAmplitudeActualSynthesis_contDiff e M hM xi q) =
      (sourceInitialAmplitudeDirectTaylorFullH10JetEuclideanContinuousLinearMap e M hM
        ((EuclideanSpace.equiv (Fin n) ℝ).symm xi)) q := by
  calc
    normalizedIntervalH10JetOfContDiff
        (sourceInitialAmplitudeActualSynthesis e xi q)
        (sourceInitialAmplitudeActualSynthesis_contDiff e M hM xi q) =
        normalizedIntervalH10JetOfContDiff
          (sourceInitialAmplitudeDirectTaylorSynthesis e M xi q +
            sourceInitialAmplitudeDirectTaylorRemainderSynthesis e M xi q)
          ((sourceInitialAmplitudeDirectTaylorSynthesis_contDiff e M xi q).add
            (sourceInitialAmplitudeDirectTaylorRemainderSynthesis_contDiff e M hM xi q)) := by
      congr 1
      exact sourceInitialAmplitudeActualSynthesis_eq_directTaylor_add_remainder e M xi q
    _ = normalizedIntervalH10JetOfContDiff
          (sourceInitialAmplitudeDirectTaylorSynthesis e M xi q)
          (sourceInitialAmplitudeDirectTaylorSynthesis_contDiff e M xi q) +
        normalizedIntervalH10JetOfContDiff
          (sourceInitialAmplitudeDirectTaylorRemainderSynthesis e M xi q)
          (sourceInitialAmplitudeDirectTaylorRemainderSynthesis_contDiff e M hM xi q) :=
      normalizedIntervalH10JetOfContDiff_add _ _ _ _
    _ = (sourceInitialAmplitudeDirectTaylorFullH10JetEuclideanContinuousLinearMap e M hM
        ((EuclideanSpace.equiv (Fin n) ℝ).symm xi)) q := by
      rw [sourceInitialAmplitudeDirectTaylorSynthesis_h10Jet_eq,
        sourceInitialAmplitudeDirectTaylorRemainderSynthesis_h10Jet_eq]
      rfl

/-- Every derivative through order eight of the literal actual source is
bounded by three times the norm of its full assembled `H^10` source field. -/
theorem norm_iteratedDeriv_sourceInitialAmplitudeActualSynthesis_le_three_mul_fullH10
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) (hM : 10 ≤ M)
    (xi : Fin n → ℝ) (q : Option (Fin r)) (j : Fin 9) {x : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) :
    ‖iteratedDeriv j.1 (sourceInitialAmplitudeActualSynthesis e xi q) x‖ ≤
      3 * ‖sourceInitialAmplitudeDirectTaylorFullH10JetEuclideanContinuousLinearMap e M hM
        ((EuclideanSpace.equiv (Fin n) ℝ).symm xi)‖ := by
  calc
    ‖iteratedDeriv j.1 (sourceInitialAmplitudeActualSynthesis e xi q) x‖ ≤
        3 * ‖(sourceInitialAmplitudeDirectTaylorFullH10JetEuclideanContinuousLinearMap e M hM
          ((EuclideanSpace.equiv (Fin n) ℝ).symm xi)) q‖ := by
      calc
        ‖iteratedDeriv j.1 (sourceInitialAmplitudeActualSynthesis e xi q) x‖ ≤
            3 * ‖normalizedIntervalH10JetOfContDiff
              (sourceInitialAmplitudeActualSynthesis e xi q)
              (sourceInitialAmplitudeActualSynthesis_contDiff e M hM xi q)‖ := by
          simpa only [normalizedIntervalH10Norm] using
            (norm_iteratedDeriv_le_three_mul_normalizedIntervalH10Norm
              (sourceInitialAmplitudeActualSynthesis e xi q)
              (sourceInitialAmplitudeActualSynthesis_contDiff e M hM xi q) j hx)
        _ = 3 * ‖(sourceInitialAmplitudeDirectTaylorFullH10JetEuclideanContinuousLinearMap
            e M hM ((EuclideanSpace.equiv (Fin n) ℝ).symm xi)) q‖ := by
          rw [sourceInitialAmplitudeActualSynthesis_h10Jet_eq_full]
    _ ≤ 3 * ‖sourceInitialAmplitudeDirectTaylorFullH10JetEuclideanContinuousLinearMap e M hM
        ((EuclideanSpace.equiv (Fin n) ℝ).symm xi)‖ :=
      mul_le_mul_of_nonneg_left
        (PiLp.norm_apply_le
          (sourceInitialAmplitudeDirectTaylorFullH10JetEuclideanContinuousLinearMap e M hM
            ((EuclideanSpace.equiv (Fin n) ℝ).symm xi)) q)
        (by norm_num)

/-- On the native strict complement, every source derivative through order
eight is bounded by three times the full field norm appearing in the
rank-effective conditional tail. -/
theorem norm_iteratedDeriv_sourceInitialAmplitudeActualSynthesis_strictComplement_le_fullH10
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) (hM : 10 ≤ M)
    (tau : ℝ) (xi : InitialAmplitudeEuclideanSpace n) (q : Option (Fin r))
    (j : Fin 9) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    ‖iteratedDeriv j.1
      (sourceInitialAmplitudeActualSynthesis e
        (EuclideanSpace.equiv (Fin n) ℝ
          ((sourceDirectTaylorH10StrictHighComplementMatrix e M tau).toEuclideanLin xi)) q) x‖ ≤
      3 * ‖sourceInitialAmplitudeDirectTaylorFullH10JetEuclideanContinuousLinearMap e M hM
        ((sourceDirectTaylorH10StrictHighComplementMatrix e M tau).toEuclideanLin xi)‖ := by
  simpa using
    (norm_iteratedDeriv_sourceInitialAmplitudeActualSynthesis_le_three_mul_fullH10
      e M hM
      (EuclideanSpace.equiv (Fin n) ℝ
        ((sourceDirectTaylorH10StrictHighComplementMatrix e M tau).toEuclideanLin xi)) q j hx)

end

end MMNNTrain
