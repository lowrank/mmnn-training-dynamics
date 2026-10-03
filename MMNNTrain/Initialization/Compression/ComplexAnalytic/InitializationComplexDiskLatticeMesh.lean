import MMNNTrain.Initialization.SourceOutput.InitializationUnitIntervalMesh
import Mathlib.Analysis.Complex.Norm

/-!
An explicit finite mesh of a complex disk.

The construction is a signed square lattice, filtered to the disk.  The
filter is important: it leaves every site in the same disk on which the
complex hidden-feature modulus is evaluated.  A coordinatewise inward round
of a point of the disk is retained by that filter, giving a literal cover.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- A signed unit-grid coordinate. -/
def signedUnitGridCoordinate (s : Bool) (q : ℝ) : ℝ :=
  if s then q else -q

/-- The unfiltered signed square grid underlying the complex disk mesh. -/
def complexDiskLatticeRaw (R : ℝ) (N : ℕ) : Finset ℂ :=
  ((((Finset.univ : Finset Bool).product (unitIntervalMesh N)).product
      ((Finset.univ : Finset Bool).product (unitIntervalMesh N))).image fun p =>
    ⟨R * signedUnitGridCoordinate p.1.1 p.1.2,
      R * signedUnitGridCoordinate p.2.1 p.2.2⟩)

/-- The explicit signed square lattice, with points outside the closed disk
removed. -/
def complexDiskLatticeMesh (R : ℝ) (N : ℕ) : Finset ℂ :=
  (complexDiskLatticeRaw R N).filter fun ξ => ‖ξ‖ ≤ R

/-- The floor-node form of the unit-interval mesh cover.  It is the small
extra orientation datum needed to round a signed coordinate toward zero. -/
theorem exists_mem_unitIntervalMesh_le_sub_le {N : ℕ} (hN : 0 < N)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∃ q ∈ unitIntervalMesh N, q ≤ x ∧ x - q ≤ 1 / N := by
  let k : ℕ := ⌊(N : ℝ) * x⌋₊
  have hNreal : 0 < (N : ℝ) := by exact_mod_cast hN
  have hxmul_nonneg : 0 ≤ (N : ℝ) * x :=
    mul_nonneg (Nat.cast_nonneg _) hx.1
  have hxmul_le : (N : ℝ) * x ≤ N := by
    simpa using mul_le_mul_of_nonneg_left hx.2 (Nat.cast_nonneg N)
  have hk_le : k ≤ N := Nat.floor_le_of_le hxmul_le
  have hk_mem : k ∈ Finset.range (N + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hk_le)
  have hq_mem : (k : ℝ) / N ∈ unitIntervalMesh N :=
    Finset.mem_image.mpr ⟨k, hk_mem, rfl⟩
  refine ⟨(k : ℝ) / N, hq_mem, ?_, ?_⟩
  · apply (div_le_iff₀ hNreal).mpr
    simpa [k, mul_comm] using (Nat.floor_le hxmul_nonneg)
  · have hgap : (N : ℝ) * x - k ≤ 1 := by
      have hfloor : (N : ℝ) * x ≤ (k : ℝ) + 1 := by
        simpa [k, Nat.cast_add] using (Nat.lt_floor_add_one ((N : ℝ) * x)).le
      linarith
    rw [show x - (k : ℝ) / N = ((N : ℝ) * x - k) / N by
      field_simp [hNreal.ne']]
    exact (div_le_div_iff_of_pos_right hNreal).mpr hgap

/-- Rounding a real coordinate towards zero on the signed unit mesh both
approximates it and does not increase its absolute value. -/
theorem exists_signedUnitGridCoordinate_mem_approx_le_abs
    {R : ℝ} {N : ℕ} (hR : 0 < R) (hN : 0 < N) {x : ℝ} (hx : |x| ≤ R) :
    ∃ s : Bool, ∃ q ∈ unitIntervalMesh N,
      |x - R * signedUnitGridCoordinate s q| ≤ R / N ∧
      |R * signedUnitGridCoordinate s q| ≤ |x| := by
  have hscaled : |x| / R ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg (abs_nonneg _) hR.le
    · exact (div_le_one₀ hR).mpr hx
  obtain ⟨q, hq, hq_le, hq_gap⟩ :=
    exists_mem_unitIntervalMesh_le_sub_le hN hscaled
  have hq_nonneg : 0 ≤ q := (mem_Icc_of_mem_unitIntervalMesh hN hq).1
  have hmul_le : R * q ≤ |x| := by
    have := mul_le_mul_of_nonneg_left hq_le hR.le
    rw [mul_div_cancel₀ _ hR.ne'] at this
    exact this
  have hgap_mul : |x| - R * q ≤ R / N := by
    have hgap_mul' := mul_le_mul_of_nonneg_left hq_gap hR.le
    calc
      |x| - R * q = R * (|x| / R - q) := by field_simp [hR.ne']
      _ ≤ R * (1 / N) := hgap_mul'
      _ = R / N := by ring
  by_cases hx_nonneg : 0 ≤ x
  · refine ⟨true, q, hq, ?_, ?_⟩
    · change |x - R * q| ≤ R / N
      have hmul_le_x : R * q ≤ x := by
        simpa [abs_of_nonneg hx_nonneg] using hmul_le
      rw [abs_of_nonneg (sub_nonneg.mpr hmul_le_x)]
      simpa [abs_of_nonneg hx_nonneg] using hgap_mul
    · change |R * q| ≤ |x|
      rw [abs_of_nonneg (mul_nonneg hR.le hq_nonneg), abs_of_nonneg hx_nonneg]
      simpa [abs_of_nonneg hx_nonneg] using hmul_le
  · have hx_nonpos : x ≤ 0 := le_of_not_ge hx_nonneg
    refine ⟨false, q, hq, ?_, ?_⟩
    · change |x - R * -q| ≤ R / N
      have hmul_le_negx : R * q ≤ -x := by
        simpa [abs_of_nonpos hx_nonpos] using hmul_le
      rw [show x - R * -q = -( -x - R * q) by ring,
        abs_neg, abs_of_nonneg (sub_nonneg.mpr hmul_le_negx)]
      simpa [abs_of_nonpos hx_nonpos] using hgap_mul
    · change |R * -q| ≤ |x|
      rw [show R * -q = -(R * q) by ring, abs_neg,
        abs_of_nonneg (mul_nonneg hR.le hq_nonneg), abs_of_nonpos hx_nonpos]
      simpa [abs_of_nonpos hx_nonpos] using hmul_le

/-- The filtered signed lattice has at most `4 (N + 1)^2` nodes. -/
theorem card_complexDiskLatticeMesh_le {R : ℝ} {N : ℕ} (hN : 0 < N) :
    (complexDiskLatticeMesh R N).card ≤ 4 * (N + 1) ^ 2 := by
  calc
    (complexDiskLatticeMesh R N).card ≤ (complexDiskLatticeRaw R N).card :=
      Finset.card_filter_le _ _
    _ ≤ (((Finset.univ : Finset Bool).product (unitIntervalMesh N)).product
        ((Finset.univ : Finset Bool).product (unitIntervalMesh N))).card := by
      exact Finset.card_image_le
    _ = 4 * (N + 1) ^ 2 := by
      simp only [Finset.product_eq_sprod, Finset.card_product,
        Finset.card_univ, Fintype.card_bool,
        card_unitIntervalMesh hN]
      ring

/-- Every point of the radius-`R` complex disk is within `2 R / N` of a
node of the filtered signed lattice.  Crucially, the selected node itself is
still in that same disk. -/
theorem complexDiskLatticeMesh_covers {R : ℝ} {N : ℕ} (hR : 0 < R) (hN : 0 < N) :
    ∀ ζ : ℂ, ‖ζ‖ ≤ R → ∃ ξ ∈ complexDiskLatticeMesh R N,
      ‖ζ - ξ‖ ≤ 2 * R / N := by
  intro ζ hζ
  have hre : |ζ.re| ≤ R := (Complex.abs_re_le_norm ζ).trans hζ
  have him : |ζ.im| ≤ R := (Complex.abs_im_le_norm ζ).trans hζ
  obtain ⟨sr, qr, hqr, hrdist, hrle⟩ :=
    exists_signedUnitGridCoordinate_mem_approx_le_abs hR hN hre
  obtain ⟨si, qi, hqi, hidist, hile⟩ :=
    exists_signedUnitGridCoordinate_mem_approx_le_abs hR hN him
  let ξ : ℂ := ⟨R * signedUnitGridCoordinate sr qr,
    R * signedUnitGridCoordinate si qi⟩
  have hξ_norm_le_ζ : ‖ξ‖ ≤ ‖ζ‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [Complex.sq_norm, Complex.normSq_apply,
      Complex.sq_norm, Complex.normSq_apply]
    have hre_sq : ξ.re ^ 2 ≤ ζ.re ^ 2 := (sq_le_sq).mpr (by simpa [ξ] using hrle)
    have him_sq : ξ.im ^ 2 ≤ ζ.im ^ 2 := (sq_le_sq).mpr (by simpa [ξ] using hile)
    nlinarith
  have hξ_mem_raw : ξ ∈ complexDiskLatticeRaw R N := by
    apply Finset.mem_image.mpr
    refine ⟨((sr, qr), (si, qi)), ?_, ?_⟩
    · exact Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, hqr⟩,
          Finset.mem_product.mpr ⟨Finset.mem_univ _, hqi⟩⟩
    · rfl
  refine ⟨ξ, Finset.mem_filter.mpr ⟨hξ_mem_raw, hξ_norm_le_ζ.trans hζ⟩, ?_⟩
  calc
    ‖ζ - ξ‖ ≤ |(ζ - ξ).re| + |(ζ - ξ).im| :=
      Complex.norm_le_abs_re_add_abs_im _
    _ = |ζ.re - R * signedUnitGridCoordinate sr qr| +
        |ζ.im - R * signedUnitGridCoordinate si qi| := by simp [ξ]
    _ ≤ R / N + R / N := add_le_add hrdist hidist
    _ = 2 * R / N := by ring

/-- Every retained lattice point belongs to the disk by construction. -/
theorem norm_le_of_mem_complexDiskLatticeMesh {R : ℝ} {N : ℕ}
    {ξ : ℂ} (hξ : ξ ∈ complexDiskLatticeMesh R N) : ‖ξ‖ ≤ R :=
  (Finset.mem_filter.mp hξ).2

end

end MMNNTrain
