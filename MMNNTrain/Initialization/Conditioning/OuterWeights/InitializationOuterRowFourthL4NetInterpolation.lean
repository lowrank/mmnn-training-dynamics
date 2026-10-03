import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightUniformProjectedEnergySharp
import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# ℓ⁴ interpolation from the explicit unit-sphere grid

The row projection map is linear from the Euclidean direction space into a
finite ℓ⁴ space. Its operator norm self-bounds the grid approximation error,
giving a dimension-free interpolation factor once the grid radius is below
one eighth. No random event or truncation is used here.
-/

namespace MMNNTrain

open scoped NNReal ENNReal

noncomputable section

private instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The vector of row projections in the finite ℓ⁴ norm. -/
def outerRowProjectionL4 {n r : ℕ} (W : Fin n → Fin r → ℝ)
    (u : EuclideanSpace ℝ (Fin r)) : PiLp 4 (fun _ : Fin n ↦ ℝ) :=
  WithLp.toLp 4 (fun k ↦ ∑ i, u i * W k i)

/-- Row projection is a continuous linear map because its Euclidean domain
is finite dimensional. -/
def outerRowProjectionL4CLM {n r : ℕ} (W : Fin n → Fin r → ℝ) :
    EuclideanSpace ℝ (Fin r) →L[ℝ] PiLp 4 (fun _ : Fin n ↦ ℝ) := by
  let L : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] PiLp 4 (fun _ : Fin n ↦ ℝ) :=
    { toFun := outerRowProjectionL4 W
      map_add' := by
        intro u v
        ext k
        change (∑ i, (u + v) i * W k i) =
          (∑ i, u i * W k i) + ∑ i, v i * W k i
        simp only [PiLp.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro c u
        ext k
        change (∑ i, (c • u) i * W k i) = c • (∑ i, u i * W k i)
        simp only [PiLp.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum] }
  exact ⟨L, L.continuous_of_finiteDimensional⟩

/-- The original row-fourth form is exactly the fourth power of the finite
ℓ⁴ norm. -/
theorem outerRowProjectionL4_norm_pow_four {n r : ℕ}
    (W : Fin n → Fin r → ℝ) (u : EuclideanSpace ℝ (Fin r)) :
    ‖outerRowProjectionL4 W u‖ ^ 4 =
      ∑ k, (∑ i, u i * W k i) ^ 4 := by
  rw [PiLp.norm_eq_of_nat (p := (4 : ℝ≥0∞)) 4 rfl]
  change ((∑ k : Fin n, |∑ i, u i * W k i| ^ 4) ^ (1 / (4 : ℝ))) ^ 4 = _
  have hsum : 0 ≤ (∑ k : Fin n, |∑ i, u i * W k i| ^ 4) := by positivity
  rw [← Real.rpow_natCast
    ((∑ k : Fin n, |∑ i, u i * W k i| ^ 4) ^ (1 / (4 : ℝ))) (4 : ℕ)]
  rw [← Real.rpow_mul hsum]
  norm_num
  apply Finset.sum_congr rfl
  intro k _
  rcases le_total 0 (∑ i, u i * W k i) with hk | hk
  · rw [abs_of_nonneg hk]
  · rw [abs_of_nonpos hk]
    ring

/-- A bound at every point of the existing sphere grid controls the full
Euclidean-to-ℓ⁴ operator norm with the dimension-free factor `8/7`. -/
theorem outerRowProjectionL4CLM_norm_le_of_finite_net {n r : ℕ}
    (hr : 16 ≤ r) (W : Fin n → Fin r → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hgrid : ∀ v ∈ finiteUnitSphereGridFunctions r,
      ‖outerRowProjectionL4 W (WithLp.toLp 2 v)‖ ≤ B) :
    ‖outerRowProjectionL4CLM W‖ ≤ (8 / 7 : ℝ) * B := by
  let L := outerRowProjectionL4CLM W
  have hrpos : 0 < r := by omega
  have hrReal : (16 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hunit (x : EuclideanSpace ℝ (Fin r)) (hx : ‖x‖ = 1) :
      ‖L x‖ ≤ B + ‖L‖ / 8 := by
    let w : Fin r → ℝ := fun i ↦ x i
    have hw : ∑ i, w i ^ 2 = 1 := by
      have hsq : ‖x‖ ^ 2 = ∑ i, w i ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
      rw [← hsq, hx]
      norm_num
    obtain ⟨v, hv, hdist⟩ := exists_finiteUnitSphereGridFunctions_cover hrpos w hw
    let y : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 v
    have hnorm_y : ‖y‖ = 1 := by
      have hyunit : ∑ i, v i ^ 2 = 1 := by
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hv
        exact finiteUnitSphereGridFunction_unit a
      have hysq : ‖y‖ ^ 2 = 1 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simpa [y] using hyunit
      nlinarith [norm_nonneg y]
    have hdist' : ‖x - y‖ ≤ (1 / 8 : ℝ) := by
      have hsq : ‖x - y‖ ^ 2 ≤ 1 / (4 * (r : ℝ)) := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simpa [w, y] using hdist
      have hsmall : 1 / (4 * (r : ℝ)) ≤ (1 / 64 : ℝ) := by
        apply (div_le_div_iff₀ (by positivity) (by norm_num)).2
        nlinarith
      nlinarith [norm_nonneg (x - y)]
    have hLy : ‖L y‖ ≤ B := by
      simpa [L, outerRowProjectionL4CLM, y] using hgrid v hv
    calc
      ‖L x‖ = ‖L y + L (x - y)‖ := by rw [← map_add]; congr 1; abel
      _ ≤ ‖L y‖ + ‖L (x - y)‖ := norm_add_le _ _
      _ ≤ B + ‖L‖ * ‖x - y‖ := add_le_add hLy (L.le_opNorm _)
      _ ≤ B + ‖L‖ / 8 := by
        have hmul := mul_le_mul_of_nonneg_left hdist' (norm_nonneg L)
        nlinarith
  have hpre : ‖L‖ ≤ B + ‖L‖ / 8 := by
    apply L.opNorm_le_bound' (by positivity)
    intro x hx
    let y : EuclideanSpace ℝ (Fin r) := ‖x‖⁻¹ • x
    have hnorm_y : ‖y‖ = 1 := by
      simp [y, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
        inv_mul_cancel₀ hx]
    have hxrep : x = ‖x‖ • y := by
      simp [y, smul_smul, mul_inv_cancel₀ hx]
    calc
      ‖L x‖ = ‖L (‖x‖ • y)‖ := congrArg (fun z ↦ ‖L z‖) hxrep
      _ = ‖x‖ * ‖L y‖ := by
        rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x)]
      _ ≤ (B + ‖L‖ / 8) * ‖x‖ := by
        nlinarith [mul_le_mul_of_nonneg_left (hunit y hnorm_y) (norm_nonneg x)]
  nlinarith

/-- The directional fourth moment on the entire unit sphere is controlled
by the grid fourth moment with fourth-power loss `(8/7)^4`. -/
theorem outerRowFourth_le_of_finite_unit_net {n r : ℕ}
    (hr : 16 ≤ r) (W : Fin n → Fin r → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hgrid : ∀ v ∈ finiteUnitSphereGridFunctions r,
      (∑ k, (∑ i, v i * W k i) ^ 4) ≤ B ^ 4)
    (u : Fin r → ℝ) (hu : ∑ i, u i ^ 2 = 1) :
    (∑ k, (∑ i, u i * W k i) ^ 4) ≤ ((8 / 7 : ℝ) * B) ^ 4 := by
  have hgridNorm (v : Fin r → ℝ) (hv : v ∈ finiteUnitSphereGridFunctions r) :
      ‖outerRowProjectionL4 W (WithLp.toLp 2 v)‖ ≤ B := by
    have hpow : ‖outerRowProjectionL4 W (WithLp.toLp 2 v)‖ ^ 4 ≤ B ^ 4 := by
      rw [outerRowProjectionL4_norm_pow_four]
      simpa using hgrid v hv
    exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) hB hpow
  have hOp := outerRowProjectionL4CLM_norm_le_of_finite_net hr W B hB hgridNorm
  let x : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 u
  have hx : ‖x‖ = 1 := by
    have hsq : ‖x‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simpa [x] using hu
    nlinarith [norm_nonneg x]
  have hnorm : ‖outerRowProjectionL4 W x‖ ≤ (8 / 7 : ℝ) * B := by
    calc
      ‖outerRowProjectionL4 W x‖ = ‖outerRowProjectionL4CLM W x‖ := rfl
      _ ≤ ‖outerRowProjectionL4CLM W‖ * ‖x‖ :=
        (outerRowProjectionL4CLM W).le_opNorm x
      _ ≤ (8 / 7 : ℝ) * B := by rw [hx, mul_one]; exact hOp
  have hpow := pow_le_pow_left₀ (norm_nonneg (outerRowProjectionL4 W x)) hnorm 4
  rw [outerRowProjectionL4_norm_pow_four] at hpow
  simpa [x] using hpow

/-- Homogeneous form of the grid interpolation, suitable for the adaptive
amplitude matrix-field estimate. -/
theorem outerRowFourth_le_of_finite_net_homogeneous {n r : ℕ}
    (hr : 16 ≤ r) (W : Fin n → Fin r → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hgrid : ∀ v ∈ finiteUnitSphereGridFunctions r,
      (∑ k, (∑ i, v i * W k i) ^ 4) ≤ B ^ 4)
    (u : Fin r → ℝ) :
    (∑ k, (∑ i, u i * W k i) ^ 4) ≤
      ((8 / 7 : ℝ) * B) ^ 4 * (∑ i, u i ^ 2) ^ 2 := by
  have hgridNorm (v : Fin r → ℝ) (hv : v ∈ finiteUnitSphereGridFunctions r) :
      ‖outerRowProjectionL4 W (WithLp.toLp 2 v)‖ ≤ B := by
    have hpow : ‖outerRowProjectionL4 W (WithLp.toLp 2 v)‖ ^ 4 ≤ B ^ 4 := by
      rw [outerRowProjectionL4_norm_pow_four]
      simpa using hgrid v hv
    exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) hB hpow
  have hOp := outerRowProjectionL4CLM_norm_le_of_finite_net hr W B hB hgridNorm
  let x : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 u
  have hnorm : ‖outerRowProjectionL4 W x‖ ≤ ((8 / 7 : ℝ) * B) * ‖x‖ := by
    calc
      ‖outerRowProjectionL4 W x‖ = ‖outerRowProjectionL4CLM W x‖ := rfl
      _ ≤ ‖outerRowProjectionL4CLM W‖ * ‖x‖ :=
        (outerRowProjectionL4CLM W).le_opNorm x
      _ ≤ ((8 / 7 : ℝ) * B) * ‖x‖ :=
        mul_le_mul_of_nonneg_right hOp (norm_nonneg x)
  have hpow := pow_le_pow_left₀ (norm_nonneg (outerRowProjectionL4 W x)) hnorm 4
  rw [outerRowProjectionL4_norm_pow_four] at hpow
  have hx : ‖x‖ ^ 2 = ∑ i, u i ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
  calc
    (∑ k, (∑ i, u i * W k i) ^ 4) ≤ (((8 / 7 : ℝ) * B) * ‖x‖) ^ 4 := by
      simpa [x] using hpow
    _ = ((8 / 7 : ℝ) * B) ^ 4 * (∑ i, u i ^ 2) ^ 2 := by
      rw [← hx]
      ring

#print axioms outerRowFourth_le_of_finite_unit_net
#print axioms outerRowFourth_le_of_finite_net_homogeneous

end

end MMNNTrain
