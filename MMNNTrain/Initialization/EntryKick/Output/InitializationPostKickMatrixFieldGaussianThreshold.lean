import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickFineGridVarianceCharge

/-!
# Explicit Gaussian threshold for the initialized matrix field

The threshold is chosen at the manuscript's square-root-logarithmic scale.
Its squared value exactly pays the finite-grid entropy exponent.
-/

namespace MMNNTrain

noncomputable section

/-- A concrete fixed-grid matrix-field threshold at the Gaussian scale. -/
def postKickMatrixFieldGaussianGridThreshold (n r : ℕ) (D : ℝ) : ℝ :=
  Real.sqrt ((4 / 3 : ℝ) * (D + 16) * Real.log (n : ℝ) / (r : ℝ))

theorem postKickMatrixFieldGaussianGridThreshold_nonneg (n r : ℕ) (D : ℝ) :
    0 ≤ postKickMatrixFieldGaussianGridThreshold n r D := by
  exact Real.sqrt_nonneg _

/-- The explicit threshold closes the exponent hypothesis of the
finite-grid Gaussian charge theorem without a free scalar premise. -/
theorem postKickMatrixFieldGaussianGridThreshold_budget
    {n r : ℕ} {D : ℝ} (hn : 16 ≤ n) (hr : 1 ≤ r) (hD : 0 ≤ D) :
    (D + 16) * (r : ℝ) * Real.log (n : ℝ) ≤
      (3 / 4 : ℝ) * (r : ℝ) ^ 2 *
        postKickMatrixFieldGaussianGridThreshold n r D ^ 2 := by
  have hlog : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have harg : 0 ≤ (4 / 3 : ℝ) * (D + 16) * Real.log (n : ℝ) / (r : ℝ) := by
    positivity
  apply le_of_eq
  rw [postKickMatrixFieldGaussianGridThreshold, Real.sq_sqrt harg]
  field_simp

/-- The explicit threshold pays the whole finite-grid Gaussian charge at the
row-fourth-moment variance cap. -/
theorem postKickFineGrid_explicitThreshold_charge_le
    {n r : ℕ} {R ε δ D : ℝ}
    (hn : 16 ≤ n) (hr : 1 ≤ r) (hrn : r + 1 ≤ n)
    (hR : 0 ≤ R) (hRcap : R ≤ 2 * (n : ℝ) ^ 5)
    (hε : 0 < ε) (hεfloor : 1 / (n : ℝ) ^ 3 ≤ ε)
    (hδ : 0 < δ) (hδfloor : 1 / (n : ℝ) ^ 3 ≤ δ)
    (hD : 0 ≤ D) :
    (Fintype.card (hiddenSiteBallGridIndex r R ε × fineUnitSphereGridIndex r δ) : ℝ) *
        2 * Real.exp (-(postKickMatrixFieldGaussianGridThreshold n r D ^ 2 /
          (2 * (2 / (3 * (r : ℝ) ^ 2))))) ≤
      logarithmicTailTolerance n D := by
  apply postKickFineGrid_manuscriptVariance_charge_le hn hr hrn
    hR hRcap hε hεfloor hδ hδfloor hD
  rw [postKickFineGrid_manuscriptVariance_exponent hr]
  exact postKickMatrixFieldGaussianGridThreshold_budget hn hr hD

/-- The explicit matrix-field threshold leaves a polynomial width-tail
charge after paying the paired-grid entropy. -/
theorem postKickFineGrid_explicitThreshold_charge_le_inverseWidthPow
    {n r : ℕ} {R ε δ D : ℝ}
    (hn : 16 ≤ n) (hr : 1 ≤ r) (hrn : r + 1 ≤ n)
    (hR : 0 ≤ R) (hRcap : R ≤ 2 * (n : ℝ) ^ 5)
    (hε : 0 < ε) (hεfloor : 1 / (n : ℝ) ^ 3 ≤ ε)
    (hδ : 0 < δ) (hδfloor : 1 / (n : ℝ) ^ 3 ≤ δ)
    (hD : 0 ≤ D) :
    (Fintype.card (hiddenSiteBallGridIndex r R ε × fineUnitSphereGridIndex r δ) : ℝ) *
        2 * Real.exp (-(postKickMatrixFieldGaussianGridThreshold n r D ^ 2 /
          (2 * (2 / (3 * (r : ℝ) ^ 2))))) ≤ ((n : ℝ) ^ D)⁻¹ := by
  have hbudget := postKickMatrixFieldGaussianGridThreshold_budget hn hr hD
  have hcharge := postKickFineGrid_gaussianCharge_le_inverseWidthPow hn hr hrn
    hR hRcap hε hεfloor hδ hδfloor hD hbudget
  simpa only [postKickFineGrid_manuscriptVariance_exponent hr] using hcharge

#print axioms postKickMatrixFieldGaussianGridThreshold_budget
#print axioms postKickFineGrid_explicitThreshold_charge_le
#print axioms postKickFineGrid_explicitThreshold_charge_le_inverseWidthPow

end

end MMNNTrain
