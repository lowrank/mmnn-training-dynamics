import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickMatrixFieldFineGridTransfer
import MMNNTrain.Dynamics.Schedules.LogarithmicHiddenRankTailRate

/-!
# Scalar entropy budget for the fine matrix-field grid

The fine paired grid is polynomial per hidden coordinate when its mesh is
at least a negative third power of the width, the hidden rank is at most the
width, and the hidden-site radius has the manuscript width-power envelope.
The resulting `n^(15r)` cardinality is compared to a Gaussian charge below.
-/

namespace MMNNTrain

open Filter Topology

noncomputable section

/-- Under width-polynomial radius and mesh bounds, the paired fine grid has
at most `n^(15r)` points. These scalar hypotheses are easy to check at any
fixed logarithmic-rank schedule. -/
theorem postKickMatrixFieldFineGrid_card_le_width_pow
    {n r : ℕ} {R ε δ : ℝ}
    (hn : 16 ≤ n) (hr : r + 1 ≤ n)
    (hR : 0 ≤ R) (hRcap : R ≤ 2 * (n : ℝ) ^ 5)
    (hε : 0 < ε) (hεfloor : 1 / (n : ℝ) ^ 3 ≤ ε)
    (hδ : 0 < δ) (hδfloor : 1 / (n : ℝ) ^ 3 ≤ δ) :
    Fintype.card (hiddenSiteBallGridIndex r R ε × fineUnitSphereGridIndex r δ) ≤
      n ^ (15 * r) := by
  let N : ℝ := n
  have hN : 16 ≤ N := by dsimp [N]; exact_mod_cast hn
  have hNpos : 0 < N := by linarith
  have hNpow : 0 < N ^ 3 := by positivity
  have hrN : (r + 1 : ℝ) ≤ N := by
    have hcast : ((r + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hr
    simpa only [Nat.cast_add, Nat.cast_one, N] using hcast
  have hεinv : ε⁻¹ ≤ N ^ 3 := by
    rw [← one_div]
    apply (div_le_iff₀ hε).2
    have hmul := mul_le_mul_of_nonneg_left hεfloor hNpow.le
    have hident : N ^ 3 * (1 / N ^ 3) = 1 := by field_simp
    nlinarith
  have hδinv : δ⁻¹ ≤ N ^ 3 := by
    rw [← one_div]
    apply (div_le_iff₀ hδ).2
    have hmul := mul_le_mul_of_nonneg_left hδfloor hNpow.le
    have hident : N ^ 3 * (1 / N ^ 3) = 1 := by field_simp
    nlinarith
  have hsiteRaw : 2 * R / hiddenSiteBallGridStep r ε ≤ 4 * N ^ 9 := by
    have hstep : hiddenSiteBallGridStep r ε = ε / (r + 1 : ℝ) := rfl
    rw [hstep]
    have hrr : 0 ≤ (r + 1 : ℝ) := by positivity
    calc
      2 * R / (ε / (r + 1 : ℝ)) = (2 * R) * (r + 1 : ℝ) * ε⁻¹ := by
        field_simp
      _ ≤ (4 * N ^ 5) * N * N ^ 3 := by
        have hR2 : 2 * R ≤ 4 * N ^ 5 := by nlinarith [hRcap]
        have hleft : (2 * R) * (r + 1 : ℝ) ≤ (4 * N ^ 5) * N :=
          mul_le_mul hR2 hrN (by positivity) (by positivity)
        exact mul_le_mul hleft hεinv (by positivity) (by positivity)
      _ = 4 * N ^ 9 := by ring
  have hdirRaw : 2 / hiddenSiteBallGridStep r (δ / 2) ≤ 4 * N ^ 4 := by
    have hstep : hiddenSiteBallGridStep r (δ / 2) =
        (δ / 2) / (r + 1 : ℝ) := rfl
    rw [hstep]
    calc
      2 / ((δ / 2) / (r + 1 : ℝ)) = 4 * (r + 1 : ℝ) * δ⁻¹ := by
        field_simp
        norm_num
      _ ≤ 4 * N * N ^ 3 := by
        have hleft : 4 * (r + 1 : ℝ) ≤ 4 * N := by nlinarith [hrN]
        exact mul_le_mul hleft hδinv (by positivity) (by positivity)
      _ = 4 * N ^ 4 := by ring
  have hsiteResolution :
      hiddenSiteBallGridResolution r R ε + 1 ≤ n ^ 10 := by
    have hceil := Nat.ceil_lt_add_one
      (show 0 ≤ 2 * R / hiddenSiteBallGridStep r ε by
        unfold hiddenSiteBallGridStep
        positivity)
    have hbound :
        ((hiddenSiteBallGridResolution r R ε + 1 : ℕ) : ℝ) < N ^ 10 := by
      dsimp [hiddenSiteBallGridResolution]
      rw [Nat.cast_add, Nat.cast_one]
      have hpow : N ^ 10 = N * N ^ 9 := by ring
      have hN9 : 1 ≤ N ^ 9 := one_le_pow₀ (by linarith : 1 ≤ N)
      rw [hpow]
      nlinarith
    have hbound' : ((hiddenSiteBallGridResolution r R ε + 1 : ℕ) : ℝ) <
        ((n ^ 10 : ℕ) : ℝ) := by simpa [N] using hbound
    exact Nat.le_of_lt (by exact_mod_cast hbound')
  have hdirResolution :
      hiddenSiteBallGridResolution r 1 (δ / 2) + 1 ≤ n ^ 5 := by
    have hceil := Nat.ceil_lt_add_one
      (show 0 ≤ 2 / hiddenSiteBallGridStep r (δ / 2) by
        unfold hiddenSiteBallGridStep
        positivity)
    have hbound :
        ((hiddenSiteBallGridResolution r 1 (δ / 2) + 1 : ℕ) : ℝ) < N ^ 5 := by
      dsimp [hiddenSiteBallGridResolution]
      rw [Nat.cast_add, Nat.cast_one]
      have hpow : N ^ 5 = N * N ^ 4 := by ring
      have hN4 : 1 ≤ N ^ 4 := one_le_pow₀ (by linarith : 1 ≤ N)
      rw [hpow]
      nlinarith
    have hbound' : ((hiddenSiteBallGridResolution r 1 (δ / 2) + 1 : ℕ) : ℝ) <
        ((n ^ 5 : ℕ) : ℝ) := by simpa [N] using hbound
    exact Nat.le_of_lt (by exact_mod_cast hbound')
  calc
    Fintype.card (hiddenSiteBallGridIndex r R ε × fineUnitSphereGridIndex r δ) ≤
        (hiddenSiteBallGridResolution r R ε + 1) ^ r *
          (hiddenSiteBallGridResolution r 1 (δ / 2) + 1) ^ r :=
      postKickMatrixFieldFineGrid_card_le r R ε δ
    _ ≤ (n ^ 10) ^ r * (n ^ 5) ^ r := by gcongr
    _ = n ^ (15 * r) := by
      rw [← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      omega

/-- The calibrated mesh remains polynomially large even when the physical
amplitude energy is allowed to grow as fast as the width. -/
theorem postKickMatrixFieldFineMesh_ge_inv_width_cube_of_energy_le_width
    {n : ℕ} {E H : ℝ} (hn : 16 ≤ n) (hE : E ≤ (n : ℝ))
    (hH : 1 / (n : ℝ) ≤ H) :
    1 / (n : ℝ) ^ 3 ≤ postKickMatrixFieldFineMesh n E H := by
  let N : ℝ := n
  let C := Real.sqrt N * Real.sqrt E
  have hN : 16 ≤ N := by dsimp [N]; exact_mod_cast hn
  have hNpos : 0 < N := by linarith
  have hNpow : 0 < N ^ 3 := by positivity
  have hNone : 1 ≤ N := by linarith
  have hsqrtE : Real.sqrt E ≤ Real.sqrt N := Real.sqrt_le_sqrt hE
  have hC : C ≤ N := by
    dsimp [C]
    calc
      Real.sqrt N * Real.sqrt E ≤ Real.sqrt N * Real.sqrt N :=
        mul_le_mul_of_nonneg_left hsqrtE (Real.sqrt_nonneg _)
      _ = N := Real.mul_self_sqrt hNpos.le
  have hCnonneg : 0 ≤ C := by dsimp [C]; positivity
  have hden : 0 < 3 * (C + 1) := by positivity
  have hdenUpper : 3 * (C + 1) ≤ 9 * N := by nlinarith
  have hfloorOne : 1 / N ^ 3 ≤ 1 :=
    (div_le_iff₀ hNpow).2 (by simpa using (one_le_pow₀ hNone : 1 ≤ N ^ 3))
  have hineq : 9 * N ^ 2 ≤ N ^ 3 := by
    nlinarith [mul_nonneg (show 0 ≤ N - 9 by linarith) (sq_nonneg N)]
  have hnum : 9 * N / N ^ 3 ≤ 1 / N := by
    apply (div_le_div_iff₀ hNpow hNpos).2
    nlinarith [hineq]
  have hfloorDiv : 1 / N ^ 3 ≤ H / (3 * (C + 1)) := by
    apply (le_div_iff₀ hden).2
    calc
      (1 / N ^ 3) * (3 * (C + 1)) ≤ (1 / N ^ 3) * (9 * N) :=
        mul_le_mul_of_nonneg_left hdenUpper (by positivity)
      _ = 9 * N / N ^ 3 := by ring
      _ ≤ 1 / N := hnum
      _ ≤ H := hH
  dsimp [postKickMatrixFieldFineMesh]
  exact le_min hfloorOne hfloorDiv

/-- The calibrated mesh is at least `n⁻³` once the desired off-net
tolerance is at least `n⁻¹` and the physical amplitude energy is at most four.
This discharges the non-geometric mesh hypothesis of the cardinality lemma. -/
theorem postKickMatrixFieldFineMesh_ge_inv_width_cube
    {n : ℕ} {E H : ℝ} (hn : 16 ≤ n) (hE : E ≤ 4)
    (hH : 1 / (n : ℝ) ≤ H) :
    1 / (n : ℝ) ^ 3 ≤ postKickMatrixFieldFineMesh n E H := by
  apply postKickMatrixFieldFineMesh_ge_inv_width_cube_of_energy_le_width hn _ hH
  exact le_trans hE (by exact_mod_cast (show 4 ≤ n by omega))

/-- The same polynomial entropy bound specialized to the actual calibrated
common mesh. -/
theorem postKickMatrixFieldCalibratedFineGrid_card_le_width_pow
    {n r : ℕ} {R E H : ℝ}
    (hn : 16 ≤ n) (hr : r + 1 ≤ n)
    (hR : 0 ≤ R) (hRcap : R ≤ 2 * (n : ℝ) ^ 5)
    (hE : E ≤ 4) (hH : 1 / (n : ℝ) ≤ H) :
    Fintype.card
      (hiddenSiteBallGridIndex r R (postKickMatrixFieldFineMesh n E H) ×
        fineUnitSphereGridIndex r (postKickMatrixFieldFineMesh n E H)) ≤
      n ^ (15 * r) := by
  have hHpos : 0 < H := lt_of_lt_of_le (by positivity) hH
  have hm := postKickMatrixFieldFineMesh_pos_le_one n E H hHpos
  have hfloor := postKickMatrixFieldFineMesh_ge_inv_width_cube hn hE hH
  exact postKickMatrixFieldFineGrid_card_le_width_pow hn hr
    hR hRcap hm.1 hfloor hm.1 hfloor

/-- The same calibrated-grid entropy bound using only the width-scale
physical-amplitude energy bound. -/
theorem postKickMatrixFieldCalibratedFineGrid_card_le_width_pow_of_energy_le_width
    {n r : ℕ} {R E H : ℝ}
    (hn : 16 ≤ n) (hr : r + 1 ≤ n)
    (hR : 0 ≤ R) (hRcap : R ≤ 2 * (n : ℝ) ^ 5)
    (hE : E ≤ (n : ℝ)) (hH : 1 / (n : ℝ) ≤ H) :
    Fintype.card
      (hiddenSiteBallGridIndex r R (postKickMatrixFieldFineMesh n E H) ×
        fineUnitSphereGridIndex r (postKickMatrixFieldFineMesh n E H)) ≤
      n ^ (15 * r) := by
  have hHpos : 0 < H := lt_of_lt_of_le (by positivity) hH
  have hm := postKickMatrixFieldFineMesh_pos_le_one n E H hHpos
  have hfloor := postKickMatrixFieldFineMesh_ge_inv_width_cube_of_energy_le_width hn hE hH
  exact postKickMatrixFieldFineGrid_card_le_width_pow hn hr
    hR hRcap hm.1 hfloor hm.1 hfloor

#print axioms postKickMatrixFieldFineGrid_card_le_width_pow
#print axioms postKickMatrixFieldCalibratedFineGrid_card_le_width_pow

end

end MMNNTrain
