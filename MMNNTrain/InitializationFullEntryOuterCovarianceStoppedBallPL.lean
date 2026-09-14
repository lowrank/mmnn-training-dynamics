import MMNNTrain.InitializationFullEntryEvent
import MMNNTrain.OuterCovarianceExplicitStoppedBallPL

namespace MMNNTrain

open MeasureTheory

noncomputable section

theorem fullEntryEvent_productTangentKernelEnergyLowerOnTrainableBall_of_covariance_lower
    {n r : ℕ} (B A W H : ℝ) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (center : TrainableParameters n r) {target : ℝ → ℝ} (htarget : Continuous target)
    (radius κ : ℝ) (hradius : 0 ≤ radius) (hW : 0 ≤ W) (hn : n ≠ 0)
    (hlower : ∀ f : Lp ℝ 2 normalizedIntervalMeasure,
      κ * ‖f‖ ^ 2 ≤
        inner ℝ (normalizedOutputFeatureCovariance (decodeInitialization z).1 center f) f) :
    ProductTangentKernelEnergyLowerOnTrainableBall (decodeInitialization z).1 center target radius
      ((n : ℝ) * (2 * (κ - 2 * ((r : ℝ) * W * ((n : ℝ) + 1) * radius)))) := by
  apply productTangentKernelEnergyLowerOnTrainableBall_of_covariance_lower_and_rowBound
    (decodeInitialization z).1 center htarget radius κ ((r : ℝ) * W) hradius
    (mul_nonneg (Nat.cast_nonneg r) hW) hn
  · intro k
    calc
      ∑ i, |(decodeInitialization z).1.outerWeight k i| ≤ ∑ _i : Fin r, W := by
        apply Finset.sum_le_sum
        intro i _
        exact fullEntryEvent_decoded_outerWeight_bounds B A W H z hz k i
      _ = (r : ℝ) * W := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · exact hlower

end

end MMNNTrain
