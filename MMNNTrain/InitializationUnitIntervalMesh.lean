import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Finset.Floor
import Mathlib.Tactic

/-!
An explicit finite mesh of the unit interval.  It is kept independent of the
initialization law so both real source-grid probability bounds and deterministic
mesh transfers can reuse the same covering and cardinality facts.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- The equally spaced mesh `0, 1 / N, …, N / N` of the unit interval. -/
def unitIntervalMesh (N : ℕ) : Finset ℝ :=
  (Finset.range (N + 1)).image fun k : ℕ => (k : ℝ) / (N : ℝ)

/-- Every node of the positive-resolution unit mesh belongs to `[0, 1]`. -/
theorem mem_Icc_of_mem_unitIntervalMesh {N : ℕ} (hN : 0 < N)
    {q : ℝ} (hq : q ∈ unitIntervalMesh N) : q ∈ Icc (0 : ℝ) 1 := by
  rcases Finset.mem_image.mp hq with ⟨k, hk, rfl⟩
  have hNreal : 0 < (N : ℝ) := by exact_mod_cast hN
  have hk_le : k ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  constructor
  · exact div_nonneg (Nat.cast_nonneg _) hNreal.le
  · exact (div_le_one₀ hNreal).mpr (by exact_mod_cast hk_le)

/-- The mesh has exactly `N + 1` points at positive resolution. -/
theorem card_unitIntervalMesh {N : ℕ} (hN : 0 < N) :
    (unitIntervalMesh N).card = N + 1 := by
  have hNreal : (N : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hN)
  have hinj : Function.Injective (fun k : ℕ => (k : ℝ) / (N : ℝ)) := by
    intro a b hab
    apply Nat.cast_injective (R := ℝ)
    field_simp [hNreal] at hab
    exact hab
  rw [unitIntervalMesh, Finset.card_image_of_injective _ hinj,
    Finset.card_range]

/-- The lower grid node at `⌊N x⌋ / N` covers every `x ∈ [0,1]` with radius
`1 / N`.  The larger radius, rather than a nearest-node construction, keeps
the proof and its probability ledger economical. -/
theorem unitIntervalMesh_covers {N : ℕ} (hN : 0 < N) :
    ∀ x ∈ Icc (0 : ℝ) 1, ∃ q ∈ unitIntervalMesh N,
      q ∈ Icc (0 : ℝ) 1 ∧ |x - q| ≤ 1 / N := by
  intro x hx
  let k : ℕ := ⌊(N : ℝ) * x⌋₊
  have hNreal : 0 < (N : ℝ) := by exact_mod_cast hN
  have hxmul_nonneg : 0 ≤ (N : ℝ) * x :=
    mul_nonneg (Nat.cast_nonneg _) hx.1
  have hxmul_le : (N : ℝ) * x ≤ N := by
    simpa using mul_le_mul_of_nonneg_left hx.2 (Nat.cast_nonneg N)
  have hk_le : k ≤ N := by
    exact Nat.floor_le_of_le hxmul_le
  have hk_mem : k ∈ Finset.range (N + 1) := by
    exact Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hk_le)
  have hq_mem : (k : ℝ) / N ∈ unitIntervalMesh N := by
    exact Finset.mem_image.mpr ⟨k, hk_mem, rfl⟩
  refine ⟨(k : ℝ) / N, hq_mem, mem_Icc_of_mem_unitIntervalMesh hN hq_mem, ?_⟩
  have hq_le : (k : ℝ) / N ≤ x := by
    apply (div_le_iff₀ hNreal).mpr
    simpa [k, mul_comm] using (Nat.floor_le hxmul_nonneg)
  have hgap : (N : ℝ) * x - k ≤ 1 := by
    have hfloor : (N : ℝ) * x ≤ (k : ℝ) + 1 := by
      simpa [k, Nat.cast_add] using (Nat.lt_floor_add_one ((N : ℝ) * x)).le
    linarith
  calc
    |x - (k : ℝ) / N| = x - (k : ℝ) / N := abs_of_nonneg (sub_nonneg.mpr hq_le)
    _ = ((N : ℝ) * x - k) / N := by
      field_simp [hNreal.ne']
    _ ≤ 1 / N := (div_le_div_iff_of_pos_right hNreal).mpr hgap

end

end MMNNTrain
