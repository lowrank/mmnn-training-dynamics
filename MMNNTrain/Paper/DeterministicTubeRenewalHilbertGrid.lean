import MMNNTrain.InitializationPostKickAnalyticCurveNetGoodEvent
import MMNNTrain.InitializationPostKickMixedAnalyticCurveNetSchedule
import MMNNTrain.InitializationOuterFeatureMatrixConditionalLaw
import MMNNTrain.Paper.DeterministicTubeRenewalHilbertRow

/-!
# Hilbert concentration on the existing analytic Taylor grid

This is the finite-grid concentration interface for `lem: deterministic tube
renewal`. It reuses the project's explicit Taylor coefficient grid and the
three-block actual-mean-centered Hilbert row; no second net construction is
introduced.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

private theorem continuous_postKickAnalyticTaylorCoefficientGrid
    (r d L : ℕ) (R step : ℝ)
    (u : analyticCoefficientGridIndex (r * (d + 1)) L) :
    Continuous (postKickAnalyticTaylorCoefficientGrid r d L R step u) := by
  unfold postKickAnalyticTaylorCoefficientGrid analyticTaylorCoefficientGridCurve
    analyticRawTaylorJetCurve
  fun_prop

private theorem renewal_accuracy_exponent_grid
    {n : ℕ} (hn : 0 < n) :
    postKickMixedRenewalHoeffdingAccuracy n ^ 2 * (n : ℝ) / 2 =
      (n : ℝ) ^ ((1 : ℝ) / 5) / 2 := by
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast hn
  unfold postKickMixedRenewalHoeffdingAccuracy
  rw [← Real.rpow_natCast]
  rw [← Real.rpow_mul hnreal.le]
  rw [show (-(2 : ℝ) / 5) * ((2 : ℕ) : ℝ) = -(4 : ℝ) / 5 by norm_num]
  calc
    (n : ℝ) ^ (-(4 : ℝ) / 5) * (n : ℝ) / 2 =
        ((n : ℝ) ^ (-(4 : ℝ) / 5) * (n : ℝ) ^ (1 : ℝ)) / 2 := by
          rw [Real.rpow_one]
    _ = (n : ℝ) ^ (-(4 : ℝ) / 5 + 1) / 2 := by
      rw [Real.rpow_add hnreal]
    _ = (n : ℝ) ^ ((1 : ℝ) / 5) / 2 := by norm_num

/-- The event that some pair of Taylor-grid centers has a large centered
three-block Hilbert renewal row. -/
def postKickAnalyticTaylorGridHilbertBadEvent
    (n r d L : ℕ) (Rnew Rold step x : ℝ) :
    Set (Fin n → ℝ × (Fin r → ℝ)) :=
  ⋃ ij : analyticCoefficientGridIndex (r * (d + 1)) L ×
      analyticCoefficientGridIndex (r * (d + 1)) L,
    {rows | hilbertBernsteinRadius
        ((n : ℝ) * (128 * (2 * Real.exp (7 / 4)))) 8 x ≤
      ‖∑ k, deterministicTubeRenewalThreeBlockRowL2PairMeanCentered
        k (postKickAnalyticTaylorCoefficientGrid r d L Rnew step ij.1)
        (postKickAnalyticTaylorCoefficientGrid r d L Rold step ij.2)
        (continuous_postKickAnalyticTaylorCoefficientGrid r d L Rnew step ij.1)
        (continuous_postKickAnalyticTaylorCoefficientGrid r d L Rold step ij.2)
        (rows k)‖}

/-- The finite Taylor-grid Hilbert tail is a Borel event in the row array. -/
theorem measurableSet_postKickAnalyticTaylorGridHilbertBadEvent
    {n r d L : ℕ} (Rnew Rold step x : ℝ) :
    MeasurableSet
      (postKickAnalyticTaylorGridHilbertBadEvent n r d L Rnew Rold step x) := by
  unfold postKickAnalyticTaylorGridHilbertBadEvent
  apply MeasurableSet.iUnion
  intro ij
  let Theta := postKickAnalyticTaylorCoefficientGrid r d L Rnew step ij.1
  let Psi := postKickAnalyticTaylorCoefficientGrid r d L Rold step ij.2
  have hTheta : Continuous Theta :=
    continuous_postKickAnalyticTaylorCoefficientGrid r d L Rnew step ij.1
  have hPsi : Continuous Psi :=
    continuous_postKickAnalyticTaylorCoefficientGrid r d L Rold step ij.2
  have hcenter (k : Fin n) : Continuous
      (fun p : ℝ × (Fin r → ℝ) ↦
        deterministicTubeRenewalThreeBlockRowL2PairMeanCentered
          k Theta Psi hTheta hPsi p) := by
    exact (continuous_deterministicTubeRenewalThreeBlockRowL2
      Theta Psi hTheta hPsi).sub continuous_const
  have hsum : Continuous
      (fun rows : Fin n → ℝ × (Fin r → ℝ) ↦
        ∑ k, deterministicTubeRenewalThreeBlockRowL2PairMeanCentered
          k Theta Psi hTheta hPsi (rows k)) := by
    exact continuous_finsetSum Finset.univ fun k _ ↦
      (hcenter k).comp (continuous_apply k)
  have hnorm := continuous_norm.comp hsum
  apply measurableSet_le measurable_const hnorm.measurable

/-- The same finite-grid event pulled back to the literal initialization. -/
def initializationPostKickAnalyticTaylorGridHilbertBadEvent
    (n r d L : ℕ) (Rnew Rold step x : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  initializationOuterFeatureMatrix n r ⁻¹'
    postKickAnalyticTaylorGridHilbertBadEvent n r d L Rnew Rold step x

/-- The existing deterministic Taylor coefficient grid supports the
three-block Hilbert--Bernstein route. Every new/old polynomial-center pair is
union-bounded under the complete product row law, centered by its exact row
mean, without requiring separation at the net centers. -/
theorem measureReal_postKickAnalyticTaylorGrid_deterministicTubeRenewalMeanCentered_le
    {n r d L : ℕ} (hn : n ≠ 0) (hr : r ≠ 0)
    (Rnew Rold step x : ℝ) (hx : 0 < x) :
    let μ : Fin n → Measure (ℝ × (Fin r → ℝ)) := fun k ↦
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k)
    (Measure.pi μ).real
      (⋃ ij : analyticCoefficientGridIndex (r * (d + 1)) L ×
          analyticCoefficientGridIndex (r * (d + 1)) L,
        {rows | hilbertBernsteinRadius
          ((n : ℝ) * (128 * (2 * Real.exp (7 / 4)))) 8 x ≤
            ‖∑ k, deterministicTubeRenewalThreeBlockRowL2PairMeanCentered
              k (postKickAnalyticTaylorCoefficientGrid r d L Rnew step ij.1)
              (postKickAnalyticTaylorCoefficientGrid r d L Rold step ij.2)
              (continuous_postKickAnalyticTaylorCoefficientGrid r d L Rnew step ij.1)
              (continuous_postKickAnalyticTaylorCoefficientGrid r d L Rold step ij.2)
              (rows k)‖}) ≤
      Fintype.card
        (analyticCoefficientGridIndex (r * (d + 1)) L ×
          analyticCoefficientGridIndex (r * (d + 1)) L) *
        (2 * Real.exp (-x)) := by
  dsimp
  let I := analyticCoefficientGridIndex (r * (d + 1)) L
  let μ : Fin n → Measure (ℝ × (Fin r → ℝ)) := fun k ↦
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r k)
  let Theta : I × I → ℝ → Fin r → ℝ := fun ij ↦
    postKickAnalyticTaylorCoefficientGrid r d L Rnew step ij.1
  let Psi : I × I → ℝ → Fin r → ℝ := fun ij ↦
    postKickAnalyticTaylorCoefficientGrid r d L Rold step ij.2
  have hTheta : ∀ ij, Continuous (Theta ij) := by
    intro ij
    exact continuous_postKickAnalyticTaylorCoefficientGrid r d L Rnew step ij.1
  have hPsi : ∀ ij, Continuous (Psi ij) := by
    intro ij
    exact continuous_postKickAnalyticTaylorCoefficientGrid r d L Rold step ij.2
  simpa [Theta, Psi, μ, I, card_analyticCoefficientGridIndex,
    Nat.cast_pow, Nat.cast_add, Nat.cast_one] using
    (measureReal_iUnion_norm_ge_le_deterministicTubeRenewalRowPairMeanCentered_pi
      (n := n) (r := r) (ι := I × I) hn hr Theta Psi hTheta hPsi x hx)

/-- The actual-row Hilbert tail on the manuscript Taylor grid is negligible
at the existing renewal schedule. We reuse its entropy calculation and keep
the source-endpoint mesh factor from the older budget as slack. -/
theorem measureReal_postKickAnalyticTaylorGrid_renewalSchedule_le
    {K M N₀ D r n : ℕ} (hn : 2 ≤ n) (hr : r ≠ 0)
    (hell : 0 < Real.log (Real.log n))
    (hready : MixedAnalyticCurveNetRenewalHoeffdingReadyAtRank
      K M N₀ D r n)
    (Rnew Rold step : ℝ) :
    let d := analyticCurveNetTaylorDegree (K + M + N₀ + D + 2) n
    let L := analyticCurveNetPolynomialGridParameter (K + M + 2) n
    let T := (n : ℝ) ^ ((1 : ℝ) / 5)
    let μ : Fin n → Measure (ℝ × (Fin r → ℝ)) := fun k ↦
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k)
    (Measure.pi μ).real
      (⋃ ij : analyticCoefficientGridIndex (r * (d + 1)) L ×
          analyticCoefficientGridIndex (r * (d + 1)) L,
        {rows | hilbertBernsteinRadius
          ((n : ℝ) * (128 * (2 * Real.exp (7 / 4)))) 8 (T / 2) ≤
            ‖∑ k, deterministicTubeRenewalThreeBlockRowL2PairMeanCentered
              k (postKickAnalyticTaylorCoefficientGrid r d L Rnew step ij.1)
              (postKickAnalyticTaylorCoefficientGrid r d L Rold step ij.2)
              (continuous_postKickAnalyticTaylorCoefficientGrid r d L Rnew step ij.1)
              (continuous_postKickAnalyticTaylorCoefficientGrid r d L Rold step ij.2)
              (rows k)‖}) ≤
      Real.exp (-(T / 4)) := by
  dsimp
  let A : ℕ := K + M + N₀ + D + 2
  let P : ℕ := K + M + 2
  let d : ℕ := analyticCurveNetTaylorDegree A n
  let L : ℕ := analyticCurveNetPolynomialGridParameter P n
  let T : ℝ := (n : ℝ) ^ ((1 : ℝ) / 5)
  let eps : ℝ := postKickMixedRenewalHoeffdingAccuracy n
  have hn0 : n ≠ 0 := by omega
  have hT : 0 < T := by dsimp [T]; positivity
  have hgrid := measureReal_postKickAnalyticTaylorGrid_deterministicTubeRenewalMeanCentered_le
    (n := n) (r := r) (d := d) (L := L) hn0 hr Rnew Rold step (T / 2)
    (by positivity)
  let gridCard : ℝ :=
    (((L + 1) ^ (r * (d + 1)) : ℕ) : ℝ)
  have hgrid' :
      (Measure.pi (fun k : Fin n ↦
          (initializationProbabilitySpace n r :
            Measure (InitializationCoordinate n r → ℝ)).map
              (initializationOuterFeatureRowPair n r k))).real
        (⋃ ij : analyticCoefficientGridIndex (r * (d + 1)) L ×
            analyticCoefficientGridIndex (r * (d + 1)) L,
          {rows | hilbertBernsteinRadius
            ((n : ℝ) * (128 * (2 * Real.exp (7 / 4)))) 8 (T / 2) ≤
              ‖∑ k, deterministicTubeRenewalThreeBlockRowL2PairMeanCentered
                k (postKickAnalyticTaylorCoefficientGrid r d L Rnew step ij.1)
                  (postKickAnalyticTaylorCoefficientGrid r d L Rold step ij.2)
                  (continuous_postKickAnalyticTaylorCoefficientGrid r d L Rnew step ij.1)
                  (continuous_postKickAnalyticTaylorCoefficientGrid r d L Rold step ij.2)
                (rows k)‖}) ≤ gridCard ^ 2 * (2 * Real.exp (-(T / 2))) := by
    calc
      _ ≤ Fintype.card
          (analyticCoefficientGridIndex (r * (d + 1)) L ×
            analyticCoefficientGridIndex (r * (d + 1)) L) *
          (2 * Real.exp (-(T / 2))) := by
        simpa [T] using hgrid
      _ = gridCard ^ 2 * (2 * Real.exp (-(T / 2))) := by
        rw [Fintype.card_prod]
        simp [gridCard]
        ring
  have hacc : eps ^ 2 * (n : ℝ) / 2 = T / 2 := by
    dsimp [eps, T]
    exact renewal_accuracy_exponent_grid (by omega)
  have hbudget := postKickMixedAnalyticCurveNetFailureBudget_renewalSchedule_le_atRank
    K M N₀ D r n hn hell hready
  have hbudget' :
      postKickMixedAnalyticCurveNetFailureBudget n r d L (n ^ 25 - 1) eps ≤
        Real.exp (-(T / 4)) := by
    simpa only [d, L, A, P, eps, T] using hbudget
  have hN : 1 ≤ n ^ 25 - 1 + 1 := by
    have hn1 : 1 ≤ n := by omega
    have hpow : 1 ≤ n ^ 25 := one_le_pow₀ hn1
    omega
  have hmesh : 1 ≤ (((n ^ 25 - 1 + 1) ^ 2 : ℕ) : ℝ) := by
    have hpow : 1 ≤ (n ^ 25 - 1 + 1) ^ 2 := one_le_pow₀ hN
    exact_mod_cast hpow
  have hfactor :
      gridCard ^ 2 * (2 * Real.exp (-(T / 2))) ≤
        gridCard ^ 2 * (((n ^ 25 - 1 + 1) ^ 2 : ℕ) : ℝ) *
          (2 * Real.exp (-(T / 2))) := by
    have hnonneg : 0 ≤ gridCard ^ 2 * (2 * Real.exp (-(T / 2))) := by
      positivity
    calc
      gridCard ^ 2 * (2 * Real.exp (-(T / 2))) =
          (gridCard ^ 2 * (2 * Real.exp (-(T / 2)))) * 1 := by ring
      _ ≤ (gridCard ^ 2 * (2 * Real.exp (-(T / 2)))) *
          (((n ^ 25 - 1 + 1 : ℕ) ^ 2 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hmesh hnonneg
      _ = gridCard ^ 2 * (((n ^ 25 - 1 + 1 : ℕ) ^ 2 : ℕ) : ℝ) *
          (2 * Real.exp (-(T / 2))) := by ring
  calc
    _ ≤ gridCard ^ 2 * (2 * Real.exp (-(T / 2))) := hgrid'
    _ ≤ postKickMixedAnalyticCurveNetFailureBudget n r d L (n ^ 25 - 1) eps := by
      unfold postKickMixedAnalyticCurveNetFailureBudget gridCard
      rw [hacc]
      exact hfactor
    _ ≤ Real.exp (-(T / 4)) := hbudget'

/-- The product row-law tail transports exactly to the full initialized
experiment through the existing law of the complete outer-row array. -/
theorem measureReal_initializationPostKickAnalyticTaylorGridHilbertBadEvent_renewalSchedule_le
    {K M N₀ D r n : ℕ} (hn : 2 ≤ n) (hr : r ≠ 0)
    (hell : 0 < Real.log (Real.log n))
    (hready : MixedAnalyticCurveNetRenewalHoeffdingReadyAtRank
      K M N₀ D r n)
    (Rnew Rold step : ℝ) :
    let d := analyticCurveNetTaylorDegree (K + M + N₀ + D + 2) n
    let L := analyticCurveNetPolynomialGridParameter (K + M + 2) n
    let T := (n : ℝ) ^ ((1 : ℝ) / 5)
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (initializationPostKickAnalyticTaylorGridHilbertBadEvent
        n r d L Rnew Rold step (T / 2)) ≤
      Real.exp (-(T / 4)) := by
  dsimp
  let A : ℕ := K + M + N₀ + D + 2
  let P : ℕ := K + M + 2
  let d : ℕ := analyticCurveNetTaylorDegree A n
  let L : ℕ := analyticCurveNetPolynomialGridParameter P n
  let T : ℝ := (n : ℝ) ^ ((1 : ℝ) / 5)
  have hgrid := measureReal_postKickAnalyticTaylorGrid_renewalSchedule_le
    (n := n) (r := r) hn hr hell hready Rnew Rold step
  unfold initializationPostKickAnalyticTaylorGridHilbertBadEvent
  rw [← map_measureReal_apply]
  · rw [initialization_outerFeatureMatrix_map_eq_pi_rowPair n r]
    simpa [postKickAnalyticTaylorGridHilbertBadEvent, d, L, T] using hgrid
  · exact measurable_initializationOuterFeatureMatrix n r
  · exact measurableSet_postKickAnalyticTaylorGridHilbertBadEvent
      (n := n) (r := r) (d := d) (L := L) Rnew Rold step (T / 2)

end

end MMNNTrain
