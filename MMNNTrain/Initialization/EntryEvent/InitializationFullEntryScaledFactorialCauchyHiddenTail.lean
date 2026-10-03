import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryHiddenGeometricTail
import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationFactorialCauchyRescaledTail

/-!
The rescaled all-order factorial-Cauchy event gives the same hidden Taylor
geometric ratio as the original event, with its common amplitude recorded in
the deterministic remainder constant.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- Full entry together with the complement of the rescaled all-positive-order
factorial-Cauchy hidden derivative tail. -/
def initializationFullEntryScaledFactorialCauchyHiddenGoodEvent
    (n r : ℕ) (B A W H L : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  fullEntryEvent n r B A W H ∩
    (initializationUniformFixedBlockHiddenTaylorDerivativeAllPositiveOrderThresholdFamilyAbsTailEvent n r
      (factorialCauchyRescaledThreshold L))ᶜ

/-- On full entry and outside the rescaled factorial-Cauchy all-positive-order
tail, every hidden coordinate has its geometric source Taylor remainder. -/
theorem fullEntryEvent_rescaledFactorialCauchyHidden_abs_sub_taylorWithinEval_le
    {n r : ℕ} (B A W H : ℝ) {L : ℝ} {z : InitializationCoordinate n r → ℝ}
    (hL : 1 ≤ L) (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hentry : z ∈ fullEntryEvent n r B A W H)
    (hpositive : z ∈
      (initializationUniformFixedBlockHiddenTaylorDerivativeAllPositiveOrderThresholdFamilyAbsTailEvent n r
        (factorialCauchyRescaledThreshold L))ᶜ)
    (i : Fin r) (M : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hqt : (1 / 2 : ℝ) * |t| < 1) :
    |sourceTaylorRescaled (hiddenCoordinate (decodeInitialization z).1
      (decodeInitialization z).2 i) t -
        taylorWithinEval
          (sourceTaylorRescaled (hiddenCoordinate (decodeInitialization z).1
            (decodeInitialization z).2 i)) M (Icc 0 1) 0 t| ≤
      (L * (((n : ℝ) + 1) * H)) * ((1 / 2 : ℝ) * |t|) ^ (M + 1) *
        (1 - (1 / 2 : ℝ) * |t|)⁻¹ := by
  let C : ℝ := ((n : ℝ) + 1) * H
  have hC : 1 ≤ C := hcenter
  have hgood : z ∈
      (initializationUniformFixedBlockHiddenTaylorDerivativeAllPositiveOrderThresholdFamilyAbsTailEvent n r
        (uniformFixedBlockHiddenTaylorCauchyThreshold (L * C) (1 / 2)))ᶜ := by
    intro hbad
    apply hpositive
    simp only [initializationUniformFixedBlockHiddenTaylorDerivativeAllPositiveOrderThresholdFamilyAbsTailEvent,
      mem_iUnion] at hbad ⊢
    rcases hbad with ⟨p, hp⟩
    refine ⟨p, ?_⟩
    change L * (((p.2 : ℕ).factorial : ℝ) * (1 / 2 : ℝ) ^ (p.2 : ℕ)) ≤
      |iteratedDerivWithin p.2
        (sourceTaylorRescaled (hiddenCoordinate (decodeInitialization z).1
          (decodeInitialization z).2 p.1)) (Icc 0 1) 0|
    change (L * C) * ((p.2 : ℕ).factorial : ℝ) * (1 / 2 : ℝ) ^ (p.2 : ℕ) ≤ _ at hp
    calc
      L * (((p.2 : ℕ).factorial : ℝ) * (1 / 2 : ℝ) ^ (p.2 : ℕ)) =
          1 * (L * (((p.2 : ℕ).factorial : ℝ) * (1 / 2 : ℝ) ^ (p.2 : ℕ))) := by ring
      _ ≤ C * (L * (((p.2 : ℕ).factorial : ℝ) * (1 / 2 : ℝ) ^ (p.2 : ℕ))) := by
        apply mul_le_mul_of_nonneg_right hC
        positivity
      _ = _ := by ring
      _ ≤ _ := hp
  have hzero : ‖iteratedDerivWithin 0
      (sourceTaylorRescaled (hiddenCoordinate (decodeInitialization z).1
        (decodeInitialization z).2 i)) (Icc 0 1) 0‖ ≤ L * C := by
    calc
      ‖iteratedDerivWithin 0
          (sourceTaylorRescaled (hiddenCoordinate (decodeInitialization z).1
            (decodeInitialization z).2 i)) (Icc 0 1) 0‖ ≤ C :=
        fullEntryEvent_hidden_zeroTaylorDerivative_norm_le B A W H z hentry i
      _ = 1 * C := by ring
      _ ≤ L * C := mul_le_mul_of_nonneg_right hL (by linarith)
  simpa only [C] using
    initialization_uniformFixedBlockHiddenTaylorDerivative_abs_sub_taylorWithinEval_le_of_mem_compl
      (A := L * C) (q := (1 / 2 : ℝ)) (by norm_num)
      hgood hzero M ht hqt

/-- Membership in the rescaled full-entry hidden good event gives the corresponding
geometric Taylor remainder. -/
theorem initializationFullEntryScaledFactorialCauchyHiddenGoodEvent_abs_sub_taylorWithinEval_le
    {n r : ℕ} (B A W H : ℝ) {L : ℝ} {z : InitializationCoordinate n r → ℝ}
    (hL : 1 ≤ L) (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hz : z ∈ initializationFullEntryScaledFactorialCauchyHiddenGoodEvent n r B A W H L)
    (i : Fin r) (M : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hqt : (1 / 2 : ℝ) * |t| < 1) :
    |sourceTaylorRescaled (hiddenCoordinate (decodeInitialization z).1
      (decodeInitialization z).2 i) t -
        taylorWithinEval
          (sourceTaylorRescaled (hiddenCoordinate (decodeInitialization z).1
            (decodeInitialization z).2 i)) M (Icc 0 1) 0 t| ≤
      (L * (((n : ℝ) + 1) * H)) * ((1 / 2 : ℝ) * |t|) ^ (M + 1) *
        (1 - (1 / 2 : ℝ) * |t|)⁻¹ := by
  exact fullEntryEvent_rescaledFactorialCauchyHidden_abs_sub_taylorWithinEval_le
    B A W H hL hcenter hz.1 hz.2 i M ht hqt

end

end MMNNTrain
