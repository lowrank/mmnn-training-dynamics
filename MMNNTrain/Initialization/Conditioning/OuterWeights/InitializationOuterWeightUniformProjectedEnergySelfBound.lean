import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightUniformProjectedEnergySharp

/-!
# Self-bounded uniform projected outer-row energy

The existing sphere grid is fine enough that its approximation error can be
absorbed into the total matrix energy.  Applying the finite-net estimate to
the coordinate directions first bounds that total energy, so no separate
row-energy truncation or logarithmic row threshold is needed.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The projected energy of a coordinate direction is its column energy. -/
theorem initializationOuterWeightProjectedEnergy_coordinate (n r : ℕ)
    (z : InitializationCoordinate n r → ℝ) (i : Fin r) :
    initializationOuterWeightProjectedEnergy n r (fun j ↦ if j = i then 1 else 0) z =
      ∑ l, z (.outerWeight l i : InitializationCoordinate n r) ^ 2 := by
  unfold initializationOuterWeightProjectedEnergy
  simp

/-- The Frobenius energy is the sum of the coordinate projected energies. -/
theorem initializationOuterWeightTotalEnergy_eq_sum_coordinate (n r : ℕ)
    (z : InitializationCoordinate n r → ℝ) :
    initializationOuterWeightTotalEnergy n r z =
      ∑ i : Fin r, initializationOuterWeightProjectedEnergy n r
        (fun j ↦ if j = i then 1 else 0) z := by
  simp only [initializationOuterWeightProjectedEnergy_coordinate]
  unfold initializationOuterWeightTotalEnergy
  rw [Finset.sum_comm]

/-- The fine net self-bounds the total energy and gives a fourfold uniform
projected-energy bound without any rowwise truncation. -/
theorem initializationOuterWeightProjectedEnergy_le_four_netThreshold
    {n r : ℕ} (hr : 0 < r) (z : InitializationCoordinate n r → ℝ)
    {threshold : ℝ}
    (hfixed : ∀ v ∈ finiteUnitSphereGridFunctions r,
      initializationOuterWeightProjectedEnergy n r v z ≤ threshold)
    (w : Fin r → ℝ) (hw : ∑ i, w i ^ 2 = 1) :
    initializationOuterWeightProjectedEnergy n r w z ≤ 4 * threshold := by
  let total := initializationOuterWeightTotalEnergy n r z
  have hrReal : 0 < (r : ℝ) := by exact_mod_cast hr
  have hnet (u : Fin r → ℝ) (hu : ∑ i, u i ^ 2 = 1) :
      ∃ v, v ∈ finiteUnitSphereGridFunctions r ∧
        ∑ i, (u i - v i) ^ 2 ≤ 1 / (4 * (r : ℝ)) :=
    exists_finiteUnitSphereGridFunctions_cover hr u hu
  have hpre (u : Fin r → ℝ) (hu : ∑ i, u i ^ 2 = 1) :
      initializationOuterWeightProjectedEnergy n r u z ≤
        2 * threshold + 2 * (1 / (4 * (r : ℝ))) * total :=
    initializationOuterWeightProjectedEnergy_le_of_finite_net z
      (finiteUnitSphereGridFunctions r) (by positivity) (le_refl total)
      hnet hfixed u hu
  have hcoordinate (i : Fin r) :
      initializationOuterWeightProjectedEnergy n r
        (fun j ↦ if j = i then 1 else 0) z ≤
          2 * threshold + 2 * (1 / (4 * (r : ℝ))) * total := by
    apply hpre
    simp
  have htotal : total ≤
      (r : ℝ) * (2 * threshold + 2 * (1 / (4 * (r : ℝ))) * total) := by
    calc
      total = ∑ i : Fin r, initializationOuterWeightProjectedEnergy n r
          (fun j ↦ if j = i then 1 else 0) z :=
        initializationOuterWeightTotalEnergy_eq_sum_coordinate n r z
      _ ≤ ∑ _i : Fin r,
          (2 * threshold + 2 * (1 / (4 * (r : ℝ))) * total) := by
            exact Finset.sum_le_sum (fun i _ ↦ hcoordinate i)
      _ = (r : ℝ) * (2 * threshold + 2 * (1 / (4 * (r : ℝ))) * total) := by
        simp [Finset.sum_const, nsmul_eq_mul]
        ring
  have htotalBound : total ≤ 4 * (r : ℝ) * threshold := by
    have hrne : (r : ℝ) ≠ 0 := ne_of_gt hrReal
    field_simp at htotal ⊢
    nlinarith
  calc
    initializationOuterWeightProjectedEnergy n r w z ≤
        2 * threshold + 2 * (1 / (4 * (r : ℝ))) * total := hpre w hw
    _ ≤ 4 * threshold := by
      have hrne : (r : ℝ) ≠ 0 := ne_of_gt hrReal
      field_simp at htotalBound ⊢
      nlinarith

/-- Failure of the fourfold uniform projected-energy bound. -/
def initializationOuterWeightUniformProjectedEnergySelfBoundBadEvent
    (n r : ℕ) (threshold : ℝ) : Set (InitializationCoordinate n r → ℝ) :=
  {z | ∃ w : Fin r → ℝ, (∑ i, w i ^ 2 = 1) ∧
    4 * threshold < initializationOuterWeightProjectedEnergy n r w z}

/-- The uniform projected-energy event costs only the finite-net tail, with
no additional rowwise truncation charge. -/
theorem initializationOuterWeightUniformProjectedEnergySelfBound_badEvent_measureReal_le
    (n r : ℕ) (hr : 0 < r) {δ : ℝ} (hδ : 0 < δ) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      (initializationOuterWeightUniformProjectedEnergySelfBoundBadEvent n r
        (initializationOuterWeightProjectedEnergyNetThreshold n r δ)) ≤ δ := by
  have hsubset :
      initializationOuterWeightUniformProjectedEnergySelfBoundBadEvent n r
        (initializationOuterWeightProjectedEnergyNetThreshold n r δ) ⊆
      initializationOuterWeightProjectedEnergyFiniteNetBadEvent n r
        (initializationOuterWeightProjectedEnergyNetThreshold n r δ) := by
    intro z hz
    by_contra hnot
    have hfixed : ∀ v ∈ finiteUnitSphereGridFunctions r,
        initializationOuterWeightProjectedEnergy n r v z ≤
          initializationOuterWeightProjectedEnergyNetThreshold n r δ := by
      intro v hv
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hv
      have hnot_le :
          ¬ initializationOuterWeightProjectedEnergyNetThreshold n r δ ≤
            initializationOuterWeightProjectedEnergy n r
              (finiteUnitSphereGridFunction r u) z := by
        intro hlarge
        apply hnot
        exact Set.mem_iUnion.mpr ⟨u, hlarge⟩
      exact le_of_lt (lt_of_not_ge hnot_le)
    obtain ⟨w, hw, hlarge⟩ := hz
    exact (not_lt_of_ge
      (initializationOuterWeightProjectedEnergy_le_four_netThreshold hr z hfixed w hw))
      hlarge
  exact (measureReal_mono hsubset).trans
    (initializationOuterWeightProjectedEnergy_finiteNetBadEvent_measureReal_le
      n r hr hδ)

#print axioms initializationOuterWeightProjectedEnergy_le_four_netThreshold
#print axioms initializationOuterWeightUniformProjectedEnergySelfBound_badEvent_measureReal_le

end

end MMNNTrain
