import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
Normalization of a close subspace approximant.

This deterministic lemma turns a projection-tail estimate into the unit-vector
approximation required by the subspace covariance lower-form interface.
-/

namespace MMNNTrain

noncomputable section

/-- If a unit vector is within `epsilon < 1` of a subspace vector, normalizing
that vector gives a unit subspace approximant within `2 * epsilon`. -/
theorem exists_unit_subspace_approximation_of_norm_sub_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Submodule ℝ E) (f : E) (epsilon : ℝ) (hepsilon : epsilon < 1)
    (hf : ‖f‖ = 1) (g : U) (hfg : ‖f - (g : E)‖ ≤ epsilon) :
    ∃ u : U, ‖u‖ = 1 ∧ ‖f - (u : E)‖ ≤ 2 * epsilon := by
  have hgnorm_lower : 1 - epsilon ≤ ‖g‖ := by
    have htriangle : ‖f‖ ≤ ‖f - (g : E)‖ + ‖g‖ := by
      calc
        ‖f‖ = ‖(f - (g : E)) + (g : E)‖ := by rw [sub_add_cancel]
        _ ≤ ‖f - (g : E)‖ + ‖(g : E)‖ := norm_add_le _ _
        _ = ‖f - (g : E)‖ + ‖g‖ := by simp
    rw [hf] at htriangle
    linarith
  have hgnorm_pos : 0 < ‖g‖ := by linarith
  have hgnormAmbient_pos : 0 < ‖(g : E)‖ := by simpa using hgnorm_pos
  have hgnormAmbient_ne : ‖(g : E)‖ ≠ 0 := ne_of_gt hgnormAmbient_pos
  let u : U := ‖(g : E)‖⁻¹ • g
  have huunit : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hgnormAmbient_pos),
      inv_mul_cancel₀ hgnormAmbient_ne]
  refine ⟨u, huunit, ?_⟩
  have hscale : ‖(g : E) - (u : E)‖ = |‖g‖ - 1| := by
    dsimp [u]
    have hfactor : (1 - ‖(g : E)‖⁻¹) * ‖(g : E)‖ = ‖(g : E)‖ - 1 := by field_simp
    calc
      ‖(g : E) - ‖(g : E)‖⁻¹ • (g : E)‖ =
          ‖(1 - ‖(g : E)‖⁻¹) • (g : E)‖ := by
        congr 1
        rw [sub_smul, one_smul]
      _ = |1 - ‖(g : E)‖⁻¹| * ‖(g : E)‖ := by
        rw [norm_smul, Real.norm_eq_abs]
      _ = |(1 - ‖(g : E)‖⁻¹) * ‖(g : E)‖| := by
        rw [abs_mul, abs_of_nonneg (norm_nonneg _)]
      _ = |‖(g : E)‖ - 1| := by rw [hfactor]
  have hnormalize : ‖(g : E) - (u : E)‖ ≤ epsilon := by
    rw [hscale]
    calc
      |‖g‖ - 1| = |‖(g : E)‖ - 1| := by simp
      _ = |1 - ‖(g : E)‖| := abs_sub_comm _ _
      _ = |‖f‖ - ‖(g : E)‖| := by rw [hf]
      _ ≤ ‖f - (g : E)‖ := abs_norm_sub_norm_le _ _
      _ ≤ epsilon := hfg
  calc
    ‖f - (u : E)‖ = ‖(f - (g : E)) + ((g : E) - (u : E))‖ := by
      rw [sub_add_sub_cancel]
    _ ≤ ‖f - (g : E)‖ + ‖(g : E) - (u : E)‖ := norm_add_le _ _
    _ ≤ epsilon + epsilon := add_le_add hfg hnormalize
    _ = 2 * epsilon := by ring

end

end MMNNTrain
