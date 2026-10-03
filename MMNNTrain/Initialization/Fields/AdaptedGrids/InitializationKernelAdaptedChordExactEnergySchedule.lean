import MMNNTrain.Initialization.Fields.AdaptedGrids.InitializationKernelAdaptedChordCovarianceRate
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryResidualLogarithmicRadiusBound

/-!
# A compatible quarter-power covariance schedule

At logarithmic hidden rank, the full-entry residual radius grows at most
logarithmically. The quarter-power covariance radius therefore both makes
its Markov charge negligible and fits within the reference-field threshold.
-/

namespace MMNNTrain

open Filter
open scoped ENNReal Real

noncomputable section

/-- The field threshold and the covariance error may spend different
inverse-logarithmic exponents: the first is set by the cubic small ball, while
the second only pays a polynomially small covariance charge. -/
theorem eventually_quarterPower_exactEnergy_compatibility_separateThresholdCharge
    {R D₁ D₂ Dthreshold Dcharge : ℝ} (target : RealTrigPolynomial)
    (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let B := fullEntryGaussianTrainableThreshold n r
        (logarithmicTailTolerance n D₁)
      let L := B + target.coefficientSum + frozenResidualNormLogarithmicRadius n D₂
      let q := logarithmicTailTolerance n Dthreshold
      let u := q / (8 * (1 + L))
      0 < (n : ℝ) ^ (-(1 : ℝ) / 4) ∧
        0 < u ∧
        3 * (u ^ 2 / 6 + (n : ℝ) ^ (-(1 : ℝ) / 4) * L ^ 2) ≤ u ^ 2 ∧
        ENNReal.ofReal
            (((2 / 9 : ℝ) * (n : ℝ)⁻¹) /
              ((n : ℝ) ^ (-(1 : ℝ) / 4)) ^ 2) <
          ENNReal.ofReal (logarithmicTailTolerance n Dcharge) := by
  let C := 3 + target.coefficientSum + D₂
  have hC : 0 ≤ C := by
    dsimp only [C]
    have hcoeff := target.coefficientSum_nonneg
    linarith
  have hLbound := eventually_fullEntryResidualRadius_le_log (R := R) target hD₁ hD₂
  have hbudget := eventually_quarterPower_energyBudget_of_logBound
    (C := C) (D := Dthreshold) hC
  have hcharge :=
    eventually_quarterPower_covarianceCharge_lt_logarithmicTailTolerance Dcharge
  filter_upwards [hLbound, hbudget, hcharge, eventually_gt_atTop 1]
    with n hLbound hbudget hcharge hn
  let r := logarithmicHiddenRank R n
  let B := fullEntryGaussianTrainableThreshold n r
    (logarithmicTailTolerance n D₁)
  let L := B + target.coefficientSum + frozenResidualNormLogarithmicRadius n D₂
  let q := logarithmicTailTolerance n Dthreshold
  let u := q / (8 * (1 + L))
  have hnpos : 0 < n := Nat.zero_lt_of_lt hn
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast hnpos
  have hradius : 0 < (n : ℝ) ^ (-(1 : ℝ) / 4) :=
    Real.rpow_pos_of_pos hnReal _
  have hL : 0 ≤ L := by
    dsimp only [L]
    have hB : 0 ≤ B := Real.sqrt_nonneg _
    have hcoeff := target.coefficientSum_nonneg
    have hres := frozenResidualNormLogarithmicRadius_nonneg n D₂
    linarith
  have hq : 0 < q := logarithmicTailTolerance_pos hn Dthreshold
  have hu : 0 < u := div_pos hq (by positivity)
  have hLbound' : L ≤ C * Real.log (n : ℝ) := by
    simpa only [L, B, r, C] using hLbound
  have hbudget' :
      384 * L ^ 2 * (1 + L) ^ 2 ≤
        (n : ℝ) ^ ((1 : ℝ) / 4) * q ^ 2 :=
    hbudget L hL hLbound'
  have hcompat := quarterPowerRadius_energyCompatibility_of_budget hnpos hL hbudget'
  dsimp only [r, B, L, q, u] at hcompat ⊢
  exact ⟨hradius, hu, hcompat, hcharge⟩

/-- The concrete coefficient-energy threshold `u²/6` is compatible with a
quarter-power covariance radius, and the covariance charge is negligible
at any prescribed inverse-logarithmic rate. -/
theorem eventually_quarterPower_exactEnergy_compatibility
    {R D₁ D₂ D : ℝ} (target : RealTrigPolynomial)
    (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let B := fullEntryGaussianTrainableThreshold n r
        (logarithmicTailTolerance n D₁)
      let L := B + target.coefficientSum + frozenResidualNormLogarithmicRadius n D₂
      let q := logarithmicTailTolerance n D
      let u := q / (8 * (1 + L))
      0 < (n : ℝ) ^ (-(1 : ℝ) / 4) ∧
        0 < u ∧
        3 * (u ^ 2 / 6 + (n : ℝ) ^ (-(1 : ℝ) / 4) * L ^ 2) ≤ u ^ 2 ∧
    ENNReal.ofReal
            (((2 / 9 : ℝ) * (n : ℝ)⁻¹) /
              ((n : ℝ) ^ (-(1 : ℝ) / 4)) ^ 2) <
          ENNReal.ofReal (logarithmicTailTolerance n D) := by
  exact eventually_quarterPower_exactEnergy_compatibility_separateThresholdCharge
    (Dthreshold := D) (Dcharge := D) target hD₁ hD₂

#print axioms eventually_quarterPower_exactEnergy_compatibility_separateThresholdCharge

end

end MMNNTrain
