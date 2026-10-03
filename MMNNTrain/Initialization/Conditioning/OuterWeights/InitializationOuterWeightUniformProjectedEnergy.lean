import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightRowEnergyTailCalibration
import Mathlib.Tactic

/-!
# Uniform projected outer-weight energy from the row-energy event

The existing Gaussian row-energy tail gives a cheap direction-uniform
covariance bound by Cauchy--Schwarz.  The result is logarithmically larger
than the desired `n / r` scale: the rowwise event alone retains only the
Frobenius-energy bound.  A separate sample-covariance concentration argument
is required to gain the factor `1 / r`.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The empirical squared projection of the initialized outer-weight rows
onto a deterministic direction `w`. -/
def initializationOuterWeightProjectedEnergy (n r : ℕ)
    (w : Fin r → ℝ) (z : InitializationCoordinate n r → ℝ) : ℝ :=
  ∑ l, (∑ i, w i * z (.outerWeight l i : InitializationCoordinate n r)) ^ 2

/-- The squared Frobenius energy of the initialized outer-weight matrix. -/
def initializationOuterWeightTotalEnergy (n r : ℕ)
    (z : InitializationCoordinate n r → ℝ) : ℝ :=
  ∑ l, ∑ i, z (.outerWeight l i : InitializationCoordinate n r) ^ 2

/-- A deterministic finite-net transfer for projected outer-weight energy.
If a net controls its own projected energies and the matrix has bounded total
Frobenius energy, then every unit direction is controlled, with the usual
quadratic net-radius loss. -/
theorem initializationOuterWeightProjectedEnergy_le_of_finite_net
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ)
    (net : Finset (Fin r → ℝ)) {radiusSquared totalEnergyCap fixedDirectionBound : ℝ}
    (hradius : 0 ≤ radiusSquared)
    (htotal : initializationOuterWeightTotalEnergy n r z ≤ totalEnergyCap)
    (hnet : ∀ w : Fin r → ℝ, (∑ i, w i ^ 2 = 1) →
      ∃ v, v ∈ net ∧ ∑ i, (w i - v i) ^ 2 ≤ radiusSquared)
    (hfixed : ∀ v, v ∈ net →
      initializationOuterWeightProjectedEnergy n r v z ≤ fixedDirectionBound)
    (w : Fin r → ℝ) (hw : ∑ i, w i ^ 2 = 1) :
    initializationOuterWeightProjectedEnergy n r w z ≤
      2 * fixedDirectionBound + 2 * radiusSquared * totalEnergyCap := by
  obtain ⟨v, hv, hdist⟩ := hnet w hw
  have hdiff : initializationOuterWeightProjectedEnergy n r
      (fun i => w i - v i) z ≤ radiusSquared * totalEnergyCap := by
    have hdiffToTotal : initializationOuterWeightProjectedEnergy n r
        (fun i => w i - v i) z ≤ radiusSquared *
          initializationOuterWeightTotalEnergy n r z := by
      unfold initializationOuterWeightProjectedEnergy initializationOuterWeightTotalEnergy
      calc
        ∑ l, (∑ i, (w i - v i) * z (.outerWeight l i : InitializationCoordinate n r)) ^ 2 ≤
            ∑ l, radiusSquared *
              (∑ i, z (.outerWeight l i : InitializationCoordinate n r) ^ 2) := by
          apply Finset.sum_le_sum
          intro l hl
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r))
            (fun i => w i - v i)
            (fun i => z (.outerWeight l i : InitializationCoordinate n r))
          have hrowNonneg : 0 ≤
              ∑ i, z (.outerWeight l i : InitializationCoordinate n r) ^ 2 :=
            Finset.sum_nonneg fun i hi => sq_nonneg _
          calc
            (∑ i, (w i - v i) * z (.outerWeight l i : InitializationCoordinate n r)) ^ 2 ≤
                (∑ i, (w i - v i) ^ 2) *
                  (∑ i, z (.outerWeight l i : InitializationCoordinate n r) ^ 2) := hcs
            _ ≤ radiusSquared *
                (∑ i, z (.outerWeight l i : InitializationCoordinate n r) ^ 2) :=
              mul_le_mul_of_nonneg_right hdist hrowNonneg
        _ = radiusSquared *
            ∑ l, ∑ i, z (.outerWeight l i : InitializationCoordinate n r) ^ 2 := by
          rw [Finset.mul_sum]
    exact hdiffToTotal.trans
      (mul_le_mul_of_nonneg_left htotal hradius)
  have hdecomp (l : Fin n) :
      (∑ i, w i * z (.outerWeight l i : InitializationCoordinate n r)) =
        (∑ i, v i * z (.outerWeight l i : InitializationCoordinate n r)) +
          ∑ i, (w i - v i) * z (.outerWeight l i : InitializationCoordinate n r) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hquadratic : initializationOuterWeightProjectedEnergy n r w z ≤
      2 * initializationOuterWeightProjectedEnergy n r v z +
        2 * initializationOuterWeightProjectedEnergy n r (fun i => w i - v i) z := by
    unfold initializationOuterWeightProjectedEnergy
    calc
      ∑ l, (∑ i, w i * z (.outerWeight l i : InitializationCoordinate n r)) ^ 2 ≤
        ∑ l,
            (2 * (∑ i, v i * z (.outerWeight l i : InitializationCoordinate n r)) ^ 2 +
              2 * (∑ i,
                (w i - v i) * z (.outerWeight l i : InitializationCoordinate n r)) ^ 2) := by
        apply Finset.sum_le_sum
        intro l hl
        rw [hdecomp]
        nlinarith [sq_nonneg
          ((∑ i, v i * z (.outerWeight l i : InitializationCoordinate n r)) -
            (∑ i, (w i - v i) * z (.outerWeight l i : InitializationCoordinate n r)))]
      _ = 2 * (∑ l,
          (∑ i, v i * z (.outerWeight l i : InitializationCoordinate n r)) ^ 2) +
          2 * (∑ l,
            (∑ i, (w i - v i) * z (.outerWeight l i : InitializationCoordinate n r)) ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  calc
    initializationOuterWeightProjectedEnergy n r w z ≤
        2 * initializationOuterWeightProjectedEnergy n r v z +
          2 * initializationOuterWeightProjectedEnergy n r (fun i => w i - v i) z :=
      hquadratic
    _ ≤ 2 * fixedDirectionBound + 2 * radiusSquared * totalEnergyCap := by
      have hvBound := hfixed v hv
      nlinarith

/-- On the complement of the all-row energy tail, the empirical projection
energy is bounded uniformly over every unit direction by the total row
energy. -/
theorem initializationOuterWeightProjectedEnergy_le_n_mul_rowEnergy_of_not_mem
    {n r : ℕ} {τ : ℝ} (z : InitializationCoordinate n r → ℝ)
    (hz : z ∉ allOuterWeightRowEnergyTailEvent n r τ)
    (w : Fin r → ℝ) (hw : ∑ i, w i ^ 2 = 1) :
    initializationOuterWeightProjectedEnergy n r w z ≤ (n : ℝ) * τ := by
  have hrow (l : Fin n) :
      ∑ i, z (.outerWeight l i : InitializationCoordinate n r) ^ 2 ≤ τ := by
    have hnot : ¬ τ ≤ ∑ i, z (.outerWeight l i : InitializationCoordinate n r) ^ 2 := by
      intro h
      apply hz
      exact Set.mem_iUnion.mpr ⟨l, h⟩
    exact le_of_lt (lt_of_not_ge hnot)
  have hprojection (l : Fin n) :
      (∑ i, w i * z (.outerWeight l i : InitializationCoordinate n r)) ^ 2 ≤ τ := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r)) w
      (fun i => z (.outerWeight l i : InitializationCoordinate n r))
    calc
      (∑ i, w i * z (.outerWeight l i : InitializationCoordinate n r)) ^ 2 ≤
          (∑ i, w i ^ 2) *
            (∑ i, z (.outerWeight l i : InitializationCoordinate n r) ^ 2) := hcs
      _ = ∑ i, z (.outerWeight l i : InitializationCoordinate n r) ^ 2 := by
        rw [hw]
        ring
      _ ≤ τ := hrow l
  unfold initializationOuterWeightProjectedEnergy
  calc
    ∑ l, (∑ i, w i * z (.outerWeight l i : InitializationCoordinate n r)) ^ 2 ≤
        ∑ _l : Fin n, τ := by
      apply Finset.sum_le_sum
      intro l hl
      exact hprojection l
    _ = (n : ℝ) * τ := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

/-- The bad event for the uniform unit-direction projected-energy bound. -/
def initializationOuterWeightUniformProjectedEnergyBadEvent
    (n r : ℕ) (τ : ℝ) : Set (InitializationCoordinate n r → ℝ) :=
  {z | ∃ w : Fin r → ℝ, (∑ i, w i ^ 2 = 1) ∧
    (n : ℝ) * τ < initializationOuterWeightProjectedEnergy n r w z}

/-- The uniform unit-direction event inherits the existing calibrated
all-row-energy failure budget.  This yields `n * O(log(n r / δ))`, not the
operator-norm scale `O(n / r)`. -/
theorem initializationOuterWeightUniformProjectedEnergy_badEvent_measureReal_le
    (n r : ℕ) (hn : n ≠ 0) (hr : r ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (hδle : δ ≤ 4 * (n : ℝ) * (r : ℝ)) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (initializationOuterWeightUniformProjectedEnergyBadEvent n r
        (initializationAllOuterWeightRowEnergyThreshold n r δ)) ≤ δ / 2 := by
  calc
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        (initializationOuterWeightUniformProjectedEnergyBadEvent n r
          (initializationAllOuterWeightRowEnergyThreshold n r δ)) ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
          (allOuterWeightRowEnergyTailEvent n r
            (initializationAllOuterWeightRowEnergyThreshold n r δ)) :=
      measureReal_mono (by
        intro z hz
        change ∃ w : Fin r → ℝ, (∑ i, w i ^ 2 = 1) ∧
          (n : ℝ) * initializationAllOuterWeightRowEnergyThreshold n r δ <
            initializationOuterWeightProjectedEnergy n r w z at hz
        rcases hz with ⟨w, hw, hlarge⟩
        by_contra hrow
        exact (not_le_of_gt hlarge)
          (initializationOuterWeightProjectedEnergy_le_n_mul_rowEnergy_of_not_mem
            z hrow w hw))
    _ ≤ δ / 2 :=
      initialization_allOuterWeight_row_energy_tail_measureReal_le_half_failureBudget
        n r hn hr hδ hδle

end

end MMNNTrain
