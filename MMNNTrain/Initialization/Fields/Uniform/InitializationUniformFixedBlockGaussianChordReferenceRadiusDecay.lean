import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedBlockGaussianChordReferenceCenter

/-!
Uniform diagonal decay of the deterministic profile-centering radius.

The previously constructed profile radius already has the needed source
uniformity.  Choosing its profile tolerance linearly in the diagonal width
makes the Lipschitz contribution fixed at half the requested budget and the
Hoeffding contribution exponentially small.
-/

namespace MMNNTrain

open Filter Topology
open scoped NNReal

noncomputable section

/-- For every positive radius budget, the deterministic profile-centering
radius is eventually below that budget simultaneously for every source pair.
-/
theorem eventually_forall_diagonalGaussianChordProfileReferenceTailRadius_lt
    {rho : ℝ} (hrho : 0 < rho) :
    ∀ᶠ t : ℕ in atTop, ∀ x y : ℝ,
      initializationUniformFixedBlockGaussianChordProfileReferenceTailRadius t t x y
        (9 * rho * (t : ℝ)) < rho := by
  let c : ℝ := 81 * rho ^ 2 / 8
  have hc : 0 < c := by
    dsimp only [c]
    positivity
  have hlim : Tendsto (fun t : ℕ ↦ Real.exp (-(c * (t : ℝ)))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  have hsmall : ∀ᶠ t : ℕ in atTop,
      Real.exp (-(c * (t : ℝ))) < rho / 2 :=
    hlim.eventually (Iio_mem_nhds (half_pos hrho))
  filter_upwards [eventually_gt_atTop 0, hsmall] with t ht hsmall
  intro x y
  have htne : t ≠ 0 := Nat.ne_of_gt ht
  let eta : ℝ := 9 * rho * (t : ℝ)
  have heta : 0 ≤ eta := by
    dsimp only [eta]
    positivity
  have hsum : (∑ _j ∈ (Finset.univ : Finset (Fin t)),
      boundedIntervalSubgaussianVariance 0 4) = (4 : ℝ≥0) * (t : ℝ≥0) := by
    norm_num [boundedIntervalSubgaussianVariance, Finset.sum_const, nsmul_eq_mul]
    ring
  have hlinear : eta / (18 * (t : ℝ)) = rho / 2 := by
    dsimp only [eta]
    have htReal : (t : ℝ) ≠ 0 := by exact_mod_cast htne
    field_simp
    ring
  have hquadratic : eta ^ 2 /
      (2 * (↑(∑ _j ∈ (Finset.univ : Finset (Fin t)),
        boundedIntervalSubgaussianVariance 0 4) : ℝ)) =
        c * (t : ℝ) := by
    rw [hsum]
    dsimp only [eta, c]
    push_cast
    have htReal : (t : ℝ) ≠ 0 := by exact_mod_cast htne
    field_simp
    ring
  have hquadratic_neg : -eta ^ 2 /
      (2 * (↑(∑ _j ∈ (Finset.univ : Finset (Fin t)),
        boundedIntervalSubgaussianVariance 0 4) : ℝ)) =
        -(c * (t : ℝ)) := by
    rw [show -eta ^ 2 /
        (2 * (↑(∑ _j : Fin t, boundedIntervalSubgaussianVariance 0 4) : ℝ)) =
        -(eta ^ 2 /
          (2 * (↑(∑ _j : Fin t, boundedIntervalSubgaussianVariance 0 4) : ℝ))) by ring]
    rw [hquadratic]
  have hradius := initializationUniformFixedBlockGaussianChordProfileReferenceTailRadius_le_eta_div
    htne ht x y eta heta
  rw [hlinear, hquadratic_neg] at hradius
  calc
    initializationUniformFixedBlockGaussianChordProfileReferenceTailRadius t t x y
        (9 * rho * (t : ℝ)) =
        initializationUniformFixedBlockGaussianChordProfileReferenceTailRadius t t x y eta := by
          rfl
    _ ≤ rho / 2 + Real.exp (-(c * (t : ℝ))) := hradius
    _ < rho / 2 + rho / 2 := by gcongr
    _ = rho := by ring

/-- The deterministic Gaussian-chord reference is eventually uniformly close
to the Gaussian factor at its exact finite profile center. -/
theorem eventually_forall_abs_diagonalGaussianChordReferenceKernel_sub_profileMean_lt
    {rho : ℝ} (hrho : 0 < rho) :
    ∀ᶠ t : ℕ in atTop, ∀ x y : ℝ,
      |initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t x y -
          initializationUniformFixedBlockGaussianChordProfileFactor t t
            (initializationUniformFixedBlockHiddenChordProfileMean t t x y)| < rho := by
  filter_upwards [eventually_gt_atTop 0,
    eventually_forall_diagonalGaussianChordProfileReferenceTailRadius_lt hrho]
    with t htpos ht x y
  let k : Fin t := ⟨0, htpos⟩
  have hbound := abs_initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_sub_profileMean_le
    (n := t) (r := t) k x y (9 * rho * (t : ℝ)) (by positivity)
  exact hbound.trans_lt (ht x y)

end

end MMNNTrain
