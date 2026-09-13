import MMNNTrain.InitializationFullEntryH10TaylorTail

/-!
Compiled audit certificate for the current coordinatewise full-entry Taylor
envelope. It records the singleton-partition obstruction to extracting a
logarithmic-degree analytic rate from that particular certificate.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The atomic ordered partition alone gives a lower bound for the current
full-entry outer-feature derivative envelope. -/
theorem entryOuterFeatureDerivativeEnvelope_atomic_lower_bound
    (n r : ℕ) {W H : ℝ} (hW : 0 ≤ W) (hH : 0 ≤ H) (m : ℕ) :
    (2 * ((n : ℝ) * (r : ℝ) * W * H)) ^ m ≤
      entryOuterFeatureDerivativeEnvelope n r W H m := by
  unfold entryOuterFeatureDerivativeEnvelope
  calc
    (2 * ((n : ℝ) * (r : ℝ) * W * H)) ^ m =
        ∏ j, entryOuterPhaseDerivativeEnvelope n r W H
          ((OrderedFinpartition.atomic m).partSize j) := by
      simp only [OrderedFinpartition.atomic_partSize]
      unfold entryOuterPhaseDerivativeEnvelope
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [OrderedFinpartition.atomic_length]
      ring
    _ ≤ ∑ c : OrderedFinpartition m, ∏ j,
        entryOuterPhaseDerivativeEnvelope n r W H (c.partSize j) :=
      Finset.single_le_sum (s := (Finset.univ : Finset (OrderedFinpartition m)))
        (f := fun c : OrderedFinpartition m => ∏ j,
          entryOuterPhaseDerivativeEnvelope n r W H (c.partSize j))
        (fun (c : OrderedFinpartition m) _ => Finset.prod_nonneg fun j _ =>
          entryOuterPhaseDerivativeEnvelope_nonneg n r hW hH (c.partSize j))
        (Finset.mem_univ _)

/-- The zeroth derivative inside the current `H^10` envelope retains the
same factorial-normalized atomic obstruction. -/
theorem entryOuterFeatureH10TaylorTailEnvelope_atomic_lower_bound
    (n r : ℕ) {W H : ℝ} (hW : 0 ≤ W) (hH : 0 ≤ H) (M : ℕ) :
    (2 * ((n : ℝ) * (r : ℝ) * W * H)) ^ (M + 1) / M.factorial ≤
      entryOuterFeatureH10TaylorTailEnvelope n r W H M := by
  let E := entryOuterFeatureDerivativeEnvelope n r W H (M + 1)
  have hatomic :
      (2 * ((n : ℝ) * (r : ℝ) * W * H)) ^ (M + 1) ≤ E := by
    exact entryOuterFeatureDerivativeEnvelope_atomic_lower_bound n r hW hH (M + 1)
  have hfactorial : 0 ≤ (M.factorial : ℝ) := by positivity
  have hzero :
      sourceTaylorH10DerivativeEnvelope M E (0 : Fin 11) ^ 2 ≤
        ∑ m : Fin 11, sourceTaylorH10DerivativeEnvelope M E m ^ 2 :=
    Finset.single_le_sum (s := (Finset.univ : Finset (Fin 11)))
      (f := fun m : Fin 11 => sourceTaylorH10DerivativeEnvelope M E m ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  have hsqrt : sourceTaylorH10DerivativeEnvelope M E (0 : Fin 11) ≤
      √(∑ m : Fin 11, sourceTaylorH10DerivativeEnvelope M E m ^ 2) :=
    Real.le_sqrt_of_sq_le hzero
  calc
    (2 * ((n : ℝ) * (r : ℝ) * W * H)) ^ (M + 1) / M.factorial ≤ E / M.factorial :=
      div_le_div_of_nonneg_right hatomic hfactorial
    _ = sourceTaylorH10DerivativeEnvelope M E (0 : Fin 11) := by
      simp [sourceTaylorH10DerivativeEnvelope]
    _ ≤ √(∑ m : Fin 11, sourceTaylorH10DerivativeEnvelope M E m ^ 2) := hsqrt
    _ = entryOuterFeatureH10TaylorTailEnvelope n r W H M := by
      rfl

end

end MMNNTrain
