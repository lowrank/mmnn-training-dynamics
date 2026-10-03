import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryHiddenZeroTaylorBound
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedHiddenTaylorDerivativeGeometricMajorant
import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationFactorialCauchyAllOrderEvent

/-!
The full-entry zeroth-coefficient bound and the factorial all-positive-order
event combine into the actual hidden-coordinate geometric Taylor remainder.
The probability of their intersection remains a separate task.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- On full entry and outside the factorial all-positive-order tail, every
hidden coordinate has its geometric source Taylor remainder. -/
theorem fullEntryEvent_factorialCauchyHidden_abs_sub_taylorWithinEval_le
    {n r : ℕ} (B A W H : ℝ) {z : InitializationCoordinate n r → ℝ}
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hentry : z ∈ fullEntryEvent n r B A W H)
    (hpositive : z ∈
      (initializationUniformFixedBlockHiddenTaylorDerivativeAllPositiveOrderThresholdFamilyAbsTailEvent
        n r factorialCauchyThreshold)ᶜ)
    (i : Fin r) (M : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hqt : (1 / 2 : ℝ) * |t| < 1) :
    |sourceTaylorRescaled (hiddenCoordinate (decodeInitialization z).1
      (decodeInitialization z).2 i) t -
        taylorWithinEval
          (sourceTaylorRescaled (hiddenCoordinate (decodeInitialization z).1
            (decodeInitialization z).2 i)) M (Icc 0 1) 0 t| ≤
      (((n : ℝ) + 1) * H) * ((1 / 2 : ℝ) * |t|) ^ (M + 1) *
        (1 - (1 / 2 : ℝ) * |t|)⁻¹ := by
  have hgood : z ∈
      (initializationUniformFixedBlockHiddenTaylorDerivativeAllPositiveOrderThresholdFamilyAbsTailEvent
        n r (uniformFixedBlockHiddenTaylorCauchyThreshold
          (((n : ℝ) + 1) * H) (1 / 2)))ᶜ := by
    intro hbad
    apply hpositive
    simp only [initializationUniformFixedBlockHiddenTaylorDerivativeAllPositiveOrderThresholdFamilyAbsTailEvent,
      mem_iUnion] at hbad ⊢
    rcases hbad with ⟨p, hp⟩
    refine ⟨p, ?_⟩
    change ((p.2 : ℕ).factorial : ℝ) * (1 / 2 : ℝ) ^ (p.2 : ℕ) ≤
        |iteratedDerivWithin p.2
          (sourceTaylorRescaled (hiddenCoordinate (decodeInitialization z).1
            (decodeInitialization z).2 p.1)) (Icc 0 1) 0|
    change (((n : ℝ) + 1) * H) * ((p.2 : ℕ).factorial : ℝ) *
        (1 / 2 : ℝ) ^ (p.2 : ℕ) ≤ _ at hp
    calc
      ((p.2 : ℕ).factorial : ℝ) * (1 / 2 : ℝ) ^ (p.2 : ℕ) ≤
          (((n : ℝ) + 1) * H) * ((p.2 : ℕ).factorial : ℝ) *
            (1 / 2 : ℝ) ^ (p.2 : ℕ) := by
        calc
          ((p.2 : ℕ).factorial : ℝ) * (1 / 2 : ℝ) ^ (p.2 : ℕ) =
              1 * (((p.2 : ℕ).factorial : ℝ) * (1 / 2 : ℝ) ^ (p.2 : ℕ)) := by ring
          _ ≤ (((n : ℝ) + 1) * H) *
              (((p.2 : ℕ).factorial : ℝ) * (1 / 2 : ℝ) ^ (p.2 : ℕ)) :=
            mul_le_mul_of_nonneg_right hcenter (by positivity)
          _ = _ := by ring
      _ ≤ _ := hp
  exact
    initialization_uniformFixedBlockHiddenTaylorDerivative_abs_sub_taylorWithinEval_le_of_mem_compl
      (A := ((n : ℝ) + 1) * H) (q := (1 / 2 : ℝ)) (by norm_num)
      hgood
      (fullEntryEvent_hidden_zeroTaylorDerivative_norm_le B A W H z hentry i)
      M ht hqt

end

end MMNNTrain
