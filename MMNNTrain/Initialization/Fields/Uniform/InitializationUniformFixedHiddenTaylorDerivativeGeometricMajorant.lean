import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedHiddenTaylorDerivativeAllOrderTail
import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexHiddenTaylorExpansion

/-!
The complement of the all-positive-order derivative tail supplies a pointwise
Cauchy-scale derivative envelope once the zeroth derivative is bounded
separately.  Combining that envelope with the entire hidden-coordinate
extension yields a deterministic geometric Taylor remainder.  This module
makes no probability, summability, circle, or outer-layer claim.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- The positive-order derivative threshold associated to a Cauchy majorant. -/
def uniformFixedBlockHiddenTaylorCauchyThreshold (A q : ℝ) (m : ℕ) : ℝ :=
  A * (m.factorial : ℝ) * q ^ m

/-- On the complement of the all-positive-order tail, every positive-order
initialized hidden derivative is below its Cauchy threshold. -/
theorem initialization_uniformFixedBlockHiddenTaylorDerivative_le_cauchyThreshold_of_mem_compl
    {n r : ℕ} {A q : ℝ} {z : InitializationCoordinate n r → ℝ} {i : Fin r}
    {m : ℕ} (hm : 0 < m)
    (hgood : z ∈
      (initializationUniformFixedBlockHiddenTaylorDerivativeAllPositiveOrderThresholdFamilyAbsTailEvent
        n r (uniformFixedBlockHiddenTaylorCauchyThreshold A q))ᶜ) :
    ‖iteratedDerivWithin m
      (sourceTaylorRescaled (hiddenCoordinate (decodeInitialization z).1
        (decodeInitialization z).2 i)) (Icc 0 1) 0‖ ≤
      A * (m.factorial : ℝ) * q ^ m := by
  have hnot : ¬ uniformFixedBlockHiddenTaylorCauchyThreshold A q m ≤
      |iteratedDerivWithin m
        (sourceTaylorRescaled (hiddenCoordinate (decodeInitialization z).1
          (decodeInitialization z).2 i)) (Icc 0 1) 0| := by
    intro htail
    apply hgood
    simp only [initializationUniformFixedBlockHiddenTaylorDerivativeAllPositiveOrderThresholdFamilyAbsTailEvent,
      mem_iUnion]
    exact ⟨(i, ⟨m, hm⟩), htail⟩
  exact le_of_lt (by
    simpa only [uniformFixedBlockHiddenTaylorCauchyThreshold, Real.norm_eq_abs] using
      lt_of_not_ge hnot)

/-- A good all-positive-order tail event plus an explicit zeroth-derivative
bound gives the full derivative envelope required by the Taylor majorant. -/
theorem initialization_uniformFixedBlockHiddenTaylorDerivative_envelope_of_mem_compl
    {n r : ℕ} {A q : ℝ} {z : InitializationCoordinate n r → ℝ} {i : Fin r}
    (hgood : z ∈
      (initializationUniformFixedBlockHiddenTaylorDerivativeAllPositiveOrderThresholdFamilyAbsTailEvent
        n r (uniformFixedBlockHiddenTaylorCauchyThreshold A q))ᶜ)
    (hzero : ‖iteratedDerivWithin 0
      (sourceTaylorRescaled (hiddenCoordinate (decodeInitialization z).1
        (decodeInitialization z).2 i)) (Icc 0 1) 0‖ ≤ A) :
    ∀ m : ℕ, ‖iteratedDerivWithin m
      (sourceTaylorRescaled (hiddenCoordinate (decodeInitialization z).1
        (decodeInitialization z).2 i)) (Icc 0 1) 0‖ ≤
        A * (m.factorial : ℝ) * q ^ m := by
  intro m
  rcases m with _ | m
  · simpa using hzero
  · exact
      initialization_uniformFixedBlockHiddenTaylorDerivative_le_cauchyThreshold_of_mem_compl
        (Nat.succ_pos m) hgood

/-- The initialized hidden coordinate has a geometric Taylor remainder on the
source interval whenever its all-positive-order Cauchy tail event is avoided
and its zeroth derivative is bounded. -/
theorem initialization_uniformFixedBlockHiddenTaylorDerivative_abs_sub_taylorWithinEval_le_of_mem_compl
    {n r : ℕ} {A q : ℝ} {z : InitializationCoordinate n r → ℝ} {i : Fin r}
    (hq : 0 ≤ q)
    (hgood : z ∈
      (initializationUniformFixedBlockHiddenTaylorDerivativeAllPositiveOrderThresholdFamilyAbsTailEvent
        n r (uniformFixedBlockHiddenTaylorCauchyThreshold A q))ᶜ)
    (hzero : ‖iteratedDerivWithin 0
      (sourceTaylorRescaled (hiddenCoordinate (decodeInitialization z).1
        (decodeInitialization z).2 i)) (Icc 0 1) 0‖ ≤ A)
    (M : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hqt : q * |t| < 1) :
    |sourceTaylorRescaled (hiddenCoordinate (decodeInitialization z).1
      (decodeInitialization z).2 i) t -
        taylorWithinEval
          (sourceTaylorRescaled (hiddenCoordinate (decodeInitialization z).1
            (decodeInitialization z).2 i)) M (Icc 0 1) 0 t| ≤
      A * (q * |t|) ^ (M + 1) * (1 - q * |t|)⁻¹ := by
  exact abs_sub_taylorWithinEval_le_of_taylor_expansion hq
    (initialization_uniformFixedBlockHiddenTaylorDerivative_envelope_of_mem_compl hgood hzero)
    (hasRescaledTaylorExpansionOn_hiddenCoordinate
      (decodeInitialization z).1 (decodeInitialization z).2 i)
    M ht hqt

end

end MMNNTrain
