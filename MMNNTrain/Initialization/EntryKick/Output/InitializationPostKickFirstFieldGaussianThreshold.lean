import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickFineGridGaussianCharge

/-!
# Gaussian threshold for the initialized first field

The first vector field has variance proxy `1/r`, rather than the matrix
field's `2/(3r²)`.  The same paired-grid entropy estimate is reused after
rescaling its scalar threshold.
-/

namespace MMNNTrain

noncomputable section

/-- A concrete first-field scalar threshold at the manuscript's
`sqrt(log n)` scale. -/
def postKickFirstFieldGaussianGridThreshold (n : ℕ) (D : ℝ) : ℝ :=
  Real.sqrt (2 * (D + 16) * Real.log (n : ℝ))

theorem postKickFirstFieldGaussianGridThreshold_nonneg (n : ℕ) (D : ℝ) :
    0 ≤ postKickFirstFieldGaussianGridThreshold n D := Real.sqrt_nonneg _

/-- The selected threshold pays `(D+16) r log n` under the positive `1/r`
variance proxy. -/
theorem postKickFirstFieldGaussianGridThreshold_budget
    {n r : ℕ} {D : ℝ} (hn : 16 ≤ n) (hr : 1 ≤ r) (hD : 0 ≤ D) :
    (D + 16) * (r : ℝ) * Real.log (n : ℝ) ≤
      postKickFirstFieldGaussianGridThreshold n D ^ 2 /
        (2 * (1 / (r : ℝ))) := by
  have hlog : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have harg : 0 ≤ 2 * (D + 16) * Real.log (n : ℝ) := by positivity
  apply le_of_eq
  rw [postKickFirstFieldGaussianGridThreshold, Real.sq_sqrt harg]
  field_simp
  <;> ring

/-- Rescale the generic paired-grid Gaussian charge to the first-field
variance `1/r`. -/
theorem postKickFineGrid_firstFieldVariance_charge_le
    {n r : ℕ} {R ε δ D t : ℝ}
    (hn : 16 ≤ n) (hr : 1 ≤ r) (hrn : r + 1 ≤ n)
    (hR : 0 ≤ R) (hRcap : R ≤ 2 * (n : ℝ) ^ 5)
    (hε : 0 < ε) (hεfloor : 1 / (n : ℝ) ^ 3 ≤ ε)
    (hδ : 0 < δ) (hδfloor : 1 / (n : ℝ) ^ 3 ≤ δ)
    (hD : 0 ≤ D)
    (hthreshold : (D + 16) * (r : ℝ) * Real.log (n : ℝ) ≤
      t ^ 2 / (2 * (1 / (r : ℝ)))) :
    (Fintype.card (hiddenSiteBallGridIndex r R ε × fineUnitSphereGridIndex r δ) : ℝ) *
        2 * Real.exp (-(t ^ 2 / (2 * (1 / (r : ℝ))))) ≤
      logarithmicTailTolerance n D := by
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  let s := Real.sqrt (2 / (3 * (r : ℝ))) * t
  have harg : 0 ≤ 2 / (3 * (r : ℝ)) := by positivity
  have hexponent : (3 / 4 : ℝ) * (r : ℝ) ^ 2 * s ^ 2 =
      t ^ 2 / (2 * (1 / (r : ℝ))) := by
    dsimp [s]
    rw [mul_pow, Real.sq_sqrt harg]
    field_simp
    <;> ring
  have hbudget : (D + 16) * (r : ℝ) * Real.log (n : ℝ) ≤
      (3 / 4 : ℝ) * (r : ℝ) ^ 2 * s ^ 2 := by
    rw [hexponent]
    exact hthreshold
  have hcharge := postKickFineGrid_gaussianCharge_le_of_manuscriptThreshold
    hn hr hrn hR hRcap hε hεfloor hδ hδfloor hD hbudget
  simpa only [hexponent] using hcharge

/-- At the explicit first-field threshold, the whole paired-grid charge is
within any prescribed inverse-logarithmic tolerance. -/
theorem postKickFineGrid_firstFieldExplicitThreshold_charge_le
    {n r : ℕ} {R ε δ D : ℝ}
    (hn : 16 ≤ n) (hr : 1 ≤ r) (hrn : r + 1 ≤ n)
    (hR : 0 ≤ R) (hRcap : R ≤ 2 * (n : ℝ) ^ 5)
    (hε : 0 < ε) (hεfloor : 1 / (n : ℝ) ^ 3 ≤ ε)
    (hδ : 0 < δ) (hδfloor : 1 / (n : ℝ) ^ 3 ≤ δ)
    (hD : 0 ≤ D) :
    (Fintype.card (hiddenSiteBallGridIndex r R ε × fineUnitSphereGridIndex r δ) : ℝ) *
        2 * Real.exp (-(postKickFirstFieldGaussianGridThreshold n D ^ 2 /
          (2 * (1 / (r : ℝ))))) ≤ logarithmicTailTolerance n D := by
  exact postKickFineGrid_firstFieldVariance_charge_le hn hr hrn
    hR hRcap hε hεfloor hδ hδfloor hD
      (postKickFirstFieldGaussianGridThreshold_budget hn hr hD)

/-- The same first-field threshold leaves a polynomial width-tail charge. -/
theorem postKickFineGrid_firstFieldExplicitThreshold_charge_le_inverseWidthPow
    {n r : ℕ} {R ε δ D : ℝ}
    (hn : 16 ≤ n) (hr : 1 ≤ r) (hrn : r + 1 ≤ n)
    (hR : 0 ≤ R) (hRcap : R ≤ 2 * (n : ℝ) ^ 5)
    (hε : 0 < ε) (hεfloor : 1 / (n : ℝ) ^ 3 ≤ ε)
    (hδ : 0 < δ) (hδfloor : 1 / (n : ℝ) ^ 3 ≤ δ)
    (hD : 0 ≤ D) :
    (Fintype.card (hiddenSiteBallGridIndex r R ε × fineUnitSphereGridIndex r δ) : ℝ) *
        2 * Real.exp (-(postKickFirstFieldGaussianGridThreshold n D ^ 2 /
          (2 * (1 / (r : ℝ))))) ≤ ((n : ℝ) ^ D)⁻¹ := by
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  let s := Real.sqrt (2 / (3 * (r : ℝ))) *
    postKickFirstFieldGaussianGridThreshold n D
  have harg : 0 ≤ 2 / (3 * (r : ℝ)) := by positivity
  have hexponent : (3 / 4 : ℝ) * (r : ℝ) ^ 2 * s ^ 2 =
      postKickFirstFieldGaussianGridThreshold n D ^ 2 /
        (2 * (1 / (r : ℝ))) := by
    dsimp [s]
    rw [mul_pow, Real.sq_sqrt harg]
    field_simp
    <;> ring
  have hbudget : (D + 16) * (r : ℝ) * Real.log (n : ℝ) ≤
      (3 / 4 : ℝ) * (r : ℝ) ^ 2 * s ^ 2 := by
    rw [hexponent]
    exact postKickFirstFieldGaussianGridThreshold_budget hn hr hD
  have hcharge := postKickFineGrid_gaussianCharge_le_inverseWidthPow hn hr hrn
    hR hRcap hε hεfloor hδ hδfloor hD hbudget
  simpa only [hexponent] using hcharge

#print axioms postKickFineGrid_firstFieldExplicitThreshold_charge_le
#print axioms postKickFineGrid_firstFieldExplicitThreshold_charge_le_inverseWidthPow

end

end MMNNTrain
