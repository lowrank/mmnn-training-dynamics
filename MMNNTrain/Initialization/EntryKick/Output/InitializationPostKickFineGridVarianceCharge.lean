import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickFineGridGaussianCharge

/-!
# Fine-grid Gaussian charge at the manuscript variance

The fixed-site centered quadratic form has variance proxy `2 / (3 * r²)`.
These scalar lemmas translate that variance into the exponent used by the
fine-grid entropy estimate.
-/

namespace MMNNTrain

noncomputable section

/-- The Gaussian exponent for the manuscript variance is exactly the exponent
used in the fine-grid charge theorem. -/
theorem postKickFineGrid_manuscriptVariance_exponent
    {r : ℕ} (hr : 1 ≤ r) (t : ℝ) :
    t ^ 2 / (2 * (2 / (3 * (r : ℝ) ^ 2))) =
      (3 / 4 : ℝ) * (r : ℝ) ^ 2 * t ^ 2 := by
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hrne : (r : ℝ) ≠ 0 := ne_of_gt hrpos
  field_simp
  <;> ring

/-- At variance `2/(3r²)`, the finite paired-grid Gaussian charge is within
the prescribed inverse-logarithmic budget under the explicit scalar threshold. -/
theorem postKickFineGrid_manuscriptVariance_charge_le
    {n r : ℕ} {R ε δ D t : ℝ}
    (hn : 16 ≤ n) (hr : 1 ≤ r) (hrn : r + 1 ≤ n)
    (hR : 0 ≤ R) (hRcap : R ≤ 2 * (n : ℝ) ^ 5)
    (hε : 0 < ε) (hεfloor : 1 / (n : ℝ) ^ 3 ≤ ε)
    (hδ : 0 < δ) (hδfloor : 1 / (n : ℝ) ^ 3 ≤ δ)
    (hD : 0 ≤ D)
    (hthreshold : (D + 16) * (r : ℝ) * Real.log (n : ℝ) ≤
      t ^ 2 / (2 * (2 / (3 * (r : ℝ) ^ 2)))) :
    (Fintype.card (hiddenSiteBallGridIndex r R ε × fineUnitSphereGridIndex r δ) : ℝ) *
        2 * Real.exp (-(t ^ 2 / (2 * (2 / (3 * (r : ℝ) ^ 2))))) ≤
      logarithmicTailTolerance n D := by
  rw [postKickFineGrid_manuscriptVariance_exponent hr t] at hthreshold ⊢
  exact postKickFineGrid_gaussianCharge_le_of_manuscriptThreshold
    hn hr hrn hR hRcap hε hεfloor hδ hδfloor hD hthreshold

#print axioms postKickFineGrid_manuscriptVariance_charge_le

end

end MMNNTrain
