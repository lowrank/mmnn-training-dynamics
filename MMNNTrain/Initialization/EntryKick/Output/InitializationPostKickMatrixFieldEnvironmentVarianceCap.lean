import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterRowFourthEnvironmentEvent
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickMatrixFieldPositiveVarianceTail
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickMatrixFieldRandomEnvironmentTail

/-!
# Uniform positive Gaussian variance cap on the row-good environment

The manuscript fourth-moment event bounds every fixed-site matrix-field
variance by the same positive scalar.  This is the input needed for a finite
conditional Gaussian union even when an individual exact variance vanishes.
-/

namespace MMNNTrain

open MeasureTheory
open scoped NNReal

noncomputable section

/-- The positive variance level implied by the manuscript's `2n/r²`
directional fourth-moment cap. -/
def postKickMatrixFieldManuscriptVariance (r : ℕ) : ℝ≥0 :=
  NNReal.mk (2 / (3 * (r : ℝ) ^ 2)) (by positivity)

theorem postKickMatrixFieldManuscriptVariance_pos
    {r : ℕ} (hr : r ≠ 0) : 0 < postKickMatrixFieldManuscriptVariance r := by
  unfold postKickMatrixFieldManuscriptVariance
  exact NNReal.coe_pos.mp (by simpa only [NNReal.coe_mk] using
    (show 0 < 2 / (3 * (r : ℝ) ^ 2) by positivity))

/-- The same positive variance bounds all sites and all unit directions on
one non-amplitude row-good event; no site is selected probabilistically. -/
theorem postKickMatrixEnvironment_variance_le_manuscript
    {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0)
    (e : NonAmplitudeEnvironment n r)
    (he : e ∈ outerRowFourthEnvironmentGoodEvent n r)
    (z u : Fin r → ℝ) (hu : ∑ i, u i ^ 2 = 1) :
    postKickInitializedMatrixFieldVarianceProxy
      (postKickMatrixEnvironmentOuterWeight e)
      (postKickMatrixEnvironmentOuterBias e) z u ≤
      postKickMatrixFieldManuscriptVariance r := by
  let eu : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 u
  have heu : ‖eu‖ = 1 := by
    have hsq : ‖eu‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simpa [eu] using hu
    nlinarith [norm_nonneg eu]
  have hfourth :
      (∑ k : Fin n,
        (∑ i : Fin r, u i * postKickMatrixEnvironmentOuterWeight e k i) ^ 4) ≤
      2 * (n : ℝ) / (r : ℝ) ^ 2 := by
    have h := he.2 eu heu
    have hW (k : Fin n) (i : Fin r) :
        initialOuterWeightFromEnvironment e k i =
          postKickMatrixEnvironmentOuterWeight e k i := rfl
    simp_rw [hW] at h
    simpa only [eu] using h
  have hvariance := postKickInitializedMatrixField_variance_le_rowFourth
    (postKickMatrixEnvironmentOuterWeight e)
    (postKickMatrixEnvironmentOuterBias e) z u
  have hnreal : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hrreal : (r : ℝ) ≠ 0 := by exact_mod_cast hr
  have hcap :
      (postKickInitializedMatrixFieldVarianceProxy
        (postKickMatrixEnvironmentOuterWeight e)
        (postKickMatrixEnvironmentOuterBias e) z u : ℝ) ≤
      2 / (3 * (r : ℝ) ^ 2) := by
    calc
      _ ≤ (trainableVariance n : ℝ) *
          ∑ k, (∑ i, u i * postKickMatrixEnvironmentOuterWeight e k i) ^ 4 :=
        hvariance
      _ ≤ (trainableVariance n : ℝ) *
          (2 * (n : ℝ) / (r : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hfourth (NNReal.coe_nonneg _)
      _ = 2 / (3 * (r : ℝ) ^ 2) := by
        rw [trainableVariance_coe]
        field_simp
  apply NNReal.coe_le_coe.mp
  simpa only [postKickMatrixFieldManuscriptVariance,
    NNReal.coe_mk] using hcap

#print axioms postKickMatrixEnvironment_variance_le_manuscript

end

end MMNNTrain
