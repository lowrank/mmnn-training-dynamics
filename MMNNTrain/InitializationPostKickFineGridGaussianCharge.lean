import MMNNTrain.InitializationPostKickFineGridEntropyCalibration

/-!
# Gaussian charge versus explicit fine-grid entropy

The scalar inequality below turns the proved `n^(15r)` paired-grid bound
into an inverse-logarithmic probability budget. It isolates the exact
threshold comparison needed from the fixed-site variance estimate.
-/

namespace MMNNTrain

noncomputable section

/-- An exact scalar Gaussian threshold condition absorbs every fine-grid
node and leaves the prescribed inverse-logarithmic budget. -/
theorem postKickFineGrid_gaussianCharge_le_logarithmicTailTolerance
    {n r : ℕ} {R ε δ D t : ℝ}
    (hn : 16 ≤ n) (hr : r + 1 ≤ n)
    (hR : 0 ≤ R) (hRcap : R ≤ 2 * (n : ℝ) ^ 5)
    (hε : 0 < ε) (hεfloor : 1 / (n : ℝ) ^ 3 ≤ ε)
    (hδ : 0 < δ) (hδfloor : 1 / (n : ℝ) ^ 3 ≤ δ)
    (hlog : 0 < Real.log (n : ℝ))
    (hbudget : Real.log 2 + (15 * (r : ℝ)) * Real.log (n : ℝ) +
        D * Real.log (Real.log (n : ℝ)) ≤
      (3 / 4 : ℝ) * (r : ℝ) ^ 2 * t ^ 2) :
    (Fintype.card (hiddenSiteBallGridIndex r R ε × fineUnitSphereGridIndex r δ) : ℝ) *
        2 * Real.exp (-((3 / 4 : ℝ) * (r : ℝ) ^ 2 * t ^ 2)) ≤
      logarithmicTailTolerance n D := by
  let K := Fintype.card (hiddenSiteBallGridIndex r R ε × fineUnitSphereGridIndex r δ)
  have hcard := postKickMatrixFieldFineGrid_card_le_width_pow hn hr
    hR hRcap hε hεfloor hδ hδfloor
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hpow : ((n : ℝ) ^ (15 * r)) =
      Real.exp ((15 * (r : ℝ)) * Real.log (n : ℝ)) := by
    calc
      ((n : ℝ) ^ (15 * r)) = Real.exp (((15 * r : ℕ) : ℝ) * Real.log (n : ℝ)) := by
        rw [Real.exp_nat_mul, Real.exp_log hnpos]
      _ = _ := by push_cast; ring
  have hcardReal : (K : ℝ) ≤
      Real.exp ((15 * (r : ℝ)) * Real.log (n : ℝ)) := by
    rw [← hpow]
    exact_mod_cast hcard
  have hfactor : 0 ≤ 2 * Real.exp (-((3 / 4 : ℝ) * (r : ℝ) ^ 2 * t ^ 2)) := by
    positivity
  calc
    (K : ℝ) * 2 * Real.exp (-((3 / 4 : ℝ) * (r : ℝ) ^ 2 * t ^ 2)) ≤
        Real.exp ((15 * (r : ℝ)) * Real.log (n : ℝ)) *
          2 * Real.exp (-((3 / 4 : ℝ) * (r : ℝ) ^ 2 * t ^ 2)) := by
      nlinarith [mul_le_mul_of_nonneg_right hcardReal hfactor]
    _ = Real.exp (Real.log 2 + (15 * (r : ℝ)) * Real.log (n : ℝ) -
        (3 / 4 : ℝ) * (r : ℝ) ^ 2 * t ^ 2) := by
      calc
        Real.exp ((15 * (r : ℝ)) * Real.log (n : ℝ)) * 2 *
            Real.exp (-((3 / 4 : ℝ) * (r : ℝ) ^ 2 * t ^ 2)) =
          Real.exp ((15 * (r : ℝ)) * Real.log (n : ℝ)) *
            Real.exp (Real.log 2) *
              Real.exp (-((3 / 4 : ℝ) * (r : ℝ) ^ 2 * t ^ 2)) := by
          rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        _ = Real.exp ((15 * (r : ℝ)) * Real.log (n : ℝ) +
            Real.log 2 + -((3 / 4 : ℝ) * (r : ℝ) ^ 2 * t ^ 2)) := by
          rw [Real.exp_add, Real.exp_add]
        _ = _ := by congr 1; ring
    _ ≤ Real.exp (-(D * Real.log (Real.log (n : ℝ)))) := by
      apply Real.exp_le_exp.mpr
      linarith
    _ = logarithmicTailTolerance n D := by
      unfold logarithmicTailTolerance
      rw [Real.rpow_def_of_pos hlog]
      congr 1
      ring

/-- The manuscript square-root threshold `t ≳ √(log n / r)` suffices as
soon as its Gaussian exponent exceeds `(D+16) r log n`. This is stronger
than the requested `log n / √(r log log n)` envelope for large width. -/
theorem postKickFineGrid_gaussianBudget_of_manuscriptThreshold
    {n r : ℕ} {D t : ℝ} (hn : 16 ≤ n) (hr : 1 ≤ r) (hD : 0 ≤ D)
    (hthreshold : (D + 16) * (r : ℝ) * Real.log (n : ℝ) ≤
      (3 / 4 : ℝ) * (r : ℝ) ^ 2 * t ^ 2) :
    Real.log 2 + (15 * (r : ℝ)) * Real.log (n : ℝ) +
        D * Real.log (Real.log (n : ℝ)) ≤
      (3 / 4 : ℝ) * (r : ℝ) ^ 2 * t ^ 2 := by
  have hnreal : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  have hlog : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hlog2 : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) hnreal
  have hloglog : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) := by
    have := Real.log_le_sub_one_of_pos hlog
    linarith
  have hrreal : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hnonneg : 0 ≤ (D + 1) * ((r : ℝ) - 1) * Real.log (n : ℝ) := by
    positivity
  have hDlog := mul_le_mul_of_nonneg_left hloglog hD
  nlinarith

/-- Direct inverse-logarithmic budget from the explicit cardinality and
the manuscript-scale Gaussian exponent condition. -/
theorem postKickFineGrid_gaussianCharge_le_of_manuscriptThreshold
    {n r : ℕ} {R ε δ D t : ℝ}
    (hn : 16 ≤ n) (hr : 1 ≤ r) (hrn : r + 1 ≤ n)
    (hR : 0 ≤ R) (hRcap : R ≤ 2 * (n : ℝ) ^ 5)
    (hε : 0 < ε) (hεfloor : 1 / (n : ℝ) ^ 3 ≤ ε)
    (hδ : 0 < δ) (hδfloor : 1 / (n : ℝ) ^ 3 ≤ δ)
    (hD : 0 ≤ D)
    (hthreshold : (D + 16) * (r : ℝ) * Real.log (n : ℝ) ≤
      (3 / 4 : ℝ) * (r : ℝ) ^ 2 * t ^ 2) :
    (Fintype.card (hiddenSiteBallGridIndex r R ε × fineUnitSphereGridIndex r δ) : ℝ) *
        2 * Real.exp (-((3 / 4 : ℝ) * (r : ℝ) ^ 2 * t ^ 2)) ≤
      logarithmicTailTolerance n D := by
  have hlog : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  exact postKickFineGrid_gaussianCharge_le_logarithmicTailTolerance
    hn hrn hR hRcap hε hεfloor hδ hδfloor hlog
      (postKickFineGrid_gaussianBudget_of_manuscriptThreshold hn hr hD hthreshold)

#print axioms postKickFineGrid_gaussianCharge_le_logarithmicTailTolerance
#print axioms postKickFineGrid_gaussianCharge_le_of_manuscriptThreshold

end

end MMNNTrain
