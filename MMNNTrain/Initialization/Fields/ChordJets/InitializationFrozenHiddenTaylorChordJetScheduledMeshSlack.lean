import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryResidualLogarithmicRadiusBound
import MMNNTrain.Initialization.Fields.AdaptedGrids.InitializationKernelAdaptedChordGridCosineRate
import MMNNTrain.Initialization.Schedules.InitializationLogarithmicRankMeshCardinality

/-!
# Scheduled chord mesh slack at the inverse-logarithmic energy floor

The shared-event energy floor is `u²/6`, with `u` equal to the scheduled
inverse-log tolerance divided by the residual cap. A quadratic-width chord
grid already resolves the logarithmic chart modulus below a fixed fraction
of the square root of that energy floor.
-/

namespace MMNNTrain

open Filter

noncomputable section

/-- A quadratic-width grid resolves `log n` below every positive fixed
multiple of an inverse-logarithmic tolerance. -/
theorem eventually_quadraticWidthChordMesh_log_le_tolerance
    (D c : ℝ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop,
      Real.log (n : ℝ) * (4 / (((n * n : ℕ) : ℝ))) ≤
        c * logarithmicTailTolerance n D := by
  have hrate := eventually_const_div_width_lt_logarithmicTailTolerance (4 / c) D
  filter_upwards [hrate, eventually_gt_atTop (1 : ℕ)] with n hrate hn
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  have hlogle : Real.log (n : ℝ) ≤ (n : ℝ) :=
    Real.log_le_self hnpos.le
  have hmesh : Real.log (n : ℝ) * (4 / (((n * n : ℕ) : ℝ))) ≤
      4 / (n : ℝ) := by
    rw [Nat.cast_mul]
    have hnum : 4 * Real.log (n : ℝ) * (n : ℝ) ≤
        4 * ((n : ℝ) * (n : ℝ)) := by
      nlinarith [mul_nonneg hnpos.le (sub_nonneg.mpr hlogle)]
    calc
      Real.log (n : ℝ) * (4 / ((n : ℝ) * (n : ℝ))) =
          (4 * Real.log (n : ℝ)) / ((n : ℝ) * (n : ℝ)) := by ring
      _ ≤ 4 / (n : ℝ) :=
        (div_le_div_iff₀ (mul_pos hnpos hnpos) hnpos).mpr hnum
  have hscaled : 4 / (n : ℝ) < c * logarithmicTailTolerance n D := by
    have h := (div_lt_iff₀ hnpos).mp hrate
    apply (div_lt_iff₀ hnpos).2
    have hc0 : c ≠ 0 := hc.ne'
    field_simp at h ⊢
    nlinarith
  exact hmesh.trans hscaled.le

/-- The scheduled denominator grows at most linearly in `log n`, so the
energy-floor radius retains one explicit inverse-logarithmic power. -/
private theorem eventually_scheduledChordJet_u_log_lower
    {R D : ℝ} (hD : 0 ≤ D) (target : RealTrigPolynomial) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let B := fullEntryGaussianTrainableThreshold n r
        (logarithmicTailTolerance n (D + 5))
      let residualCap := B + target.coefficientSum +
        frozenResidualNormLogarithmicRadius n (D + 3)
      let u := logarithmicTailTolerance n (D + 2) / (8 * (1 + residualCap))
      logarithmicTailTolerance n (D + 3) /
        (8 * (D + 7 + target.coefficientSum)) ≤ u := by
  have hresidual := eventually_fullEntryResidualRadius_le_log (R := R) target
    (show 0 ≤ D + 5 by linarith) (show 0 ≤ D + 3 by linarith)
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hresidual, hlog.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop (1 : ℕ)] with n hresidual hlog hn
  dsimp only
  let ell := Real.log (n : ℝ)
  let C := D + 7 + target.coefficientSum
  let residualCap := fullEntryGaussianTrainableThreshold n
      (logarithmicHiddenRank R n) (logarithmicTailTolerance n (D + 5)) +
    target.coefficientSum + frozenResidualNormLogarithmicRadius n (D + 3)
  let qNext := logarithmicTailTolerance n (D + 3)
  have hC : 0 < C := by
    dsimp only [C]
    linarith [target.coefficientSum_nonneg]
  have hell : 0 < ell := by dsimp only [ell]; linarith
  have hresidualNonneg : 0 ≤ residualCap := by
    dsimp only [residualCap]
    exact add_nonneg
      (add_nonneg (Real.sqrt_nonneg _) target.coefficientSum_nonneg)
      (frozenResidualNormLogarithmicRadius_nonneg n (D + 3))
  have hdenom : 1 + residualCap ≤ C * ell := by
    dsimp only [C, ell, residualCap] at hresidual ⊢
    nlinarith
  have hqPos : 0 < qNext := logarithmicTailTolerance_pos hn (D + 3)
  have hqIdentity : logarithmicTailTolerance n (D + 2) = qNext * ell := by
    dsimp only [qNext, ell, logarithmicTailTolerance]
    rw [show -(D + 2) = -(D + 3) + 1 by ring,
      Real.rpow_add hell, Real.rpow_one]
  change qNext / (8 * C) ≤
    logarithmicTailTolerance n (D + 2) / (8 * (1 + residualCap))
  rw [hqIdentity]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith [mul_nonneg hqPos.le (sub_nonneg.mpr hdenom)]

/-- The scheduled shared-event parameter `u` dominates the mesh error
at the explicit quadratic-width resolution. -/
theorem eventually_scheduledChordJet_quadraticMesh_le_u_div_hundred
    {R D : ℝ} (hD : 0 ≤ D) (target : RealTrigPolynomial) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let B := fullEntryGaussianTrainableThreshold n r
        (logarithmicTailTolerance n (D + 5))
      let residualCap := B + target.coefficientSum +
        frozenResidualNormLogarithmicRadius n (D + 3)
      let u := logarithmicTailTolerance n (D + 2) / (8 * (1 + residualCap))
      Real.log (n : ℝ) * (4 / (((n * n : ℕ) : ℝ))) ≤ u / 100 := by
  let C := D + 6 + target.coefficientSum
  have hC : 0 < C + 1 := by
    dsimp only [C]
    linarith [target.coefficientSum_nonneg]
  have hmesh := eventually_quadraticWidthChordMesh_log_le_tolerance
    (D + 3) (1 / (800 * (C + 1))) (by positivity)
  have hscale := eventually_scheduledChordJet_u_log_lower (R := R) hD target
  filter_upwards [hmesh, hscale, eventually_gt_atTop (1 : ℕ)] with n hmesh hscale hn
  dsimp only at hscale ⊢
  let ell := Real.log (n : ℝ)
  let qNext := logarithmicTailTolerance n (D + 3)
  let q := logarithmicTailTolerance n (D + 2)
  let residualCap := fullEntryGaussianTrainableThreshold n
      (logarithmicHiddenRank R n) (logarithmicTailTolerance n (D + 5)) +
    target.coefficientSum + frozenResidualNormLogarithmicRadius n (D + 3)
  let u := q / (8 * (1 + residualCap))
  have hell : 0 < ell := Real.log_pos (by exact_mod_cast hn)
  have hlower : qNext / (8 * (C + 1)) ≤ u := by
    dsimp only [qNext, C, u, q, residualCap]
    convert hscale using 1
    congr 2
    ring
  calc
    ell * (4 / (((n * n : ℕ) : ℝ))) ≤
        (1 / (800 * (C + 1))) * qNext := by
      simpa only [ell, qNext] using hmesh
    _ = (qNext / (8 * (C + 1))) / 100 := by
      field_simp
      ring
    _ ≤ u / 100 := by gcongr

/-- A hundredth of `u` is below one quarter of the calibrated node
threshold `√((u²/6)/100)`. -/
theorem u_div_hundred_le_quarter_sqrt_nodeEnergyFloor
    {u : ℝ} (hu : 0 ≤ u) :
    u / 100 ≤ Real.sqrt ((u ^ 2 / 6) / 100) / 4 := by
  have hrootNonneg := Real.sqrt_nonneg ((u ^ 2 / 6) / 100)
  have hrootSq := Real.sq_sqrt (by positivity : 0 ≤ (u ^ 2 / 6) / 100)
  have hsq : (u / 25) ^ 2 ≤ (u ^ 2 / 6) / 100 := by
    nlinarith [sq_nonneg u]
  have hroot : u / 25 ≤ Real.sqrt ((u ^ 2 / 6) / 100) := by
    nlinarith
  linarith

/-- At the shared scheduled floor `u²/6`, the quadratic-width grid has
enough slack between a half-threshold node margin and a quarter-threshold
uniform margin. -/
theorem eventually_scheduledChordJet_quadraticMesh_marginSlack
    {R D : ℝ} (hD : 0 ≤ D) (target : RealTrigPolynomial) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let B := fullEntryGaussianTrainableThreshold n r
        (logarithmicTailTolerance n (D + 5))
      let residualCap := B + target.coefficientSum +
        frozenResidualNormLogarithmicRadius n (D + 3)
      let u := logarithmicTailTolerance n (D + 2) / (8 * (1 + residualCap))
      Real.log (n : ℝ) * (4 / (((n * n : ℕ) : ℝ))) ≤
        Real.sqrt ((u ^ 2 / 6) / 100) / 2 -
          Real.sqrt ((u ^ 2 / 6) / 100) / 4 := by
  have hmesh := eventually_scheduledChordJet_quadraticMesh_le_u_div_hundred
    (R := R) hD target
  filter_upwards [hmesh, eventually_gt_atTop (1 : ℕ)] with n hmesh hn
  dsimp only at hmesh ⊢
  let residualCap := fullEntryGaussianTrainableThreshold n
      (logarithmicHiddenRank R n) (logarithmicTailTolerance n (D + 5)) +
    target.coefficientSum + frozenResidualNormLogarithmicRadius n (D + 3)
  let u := logarithmicTailTolerance n (D + 2) / (8 * (1 + residualCap))
  have hresidual : 0 ≤ residualCap := by
    dsimp only [residualCap]
    exact add_nonneg
      (add_nonneg (Real.sqrt_nonneg _) target.coefficientSum_nonneg)
      (frozenResidualNormLogarithmicRadius_nonneg n (D + 3))
  have hu : 0 ≤ u := by
    dsimp only [u]
    exact div_nonneg (logarithmicTailTolerance_pos hn (D + 2)).le (by positivity)
  calc
    Real.log (n : ℝ) * (4 / (((n * n : ℕ) : ℝ))) ≤ u / 100 := hmesh
    _ ≤ Real.sqrt ((u ^ 2 / 6) / 100) / 4 :=
      u_div_hundred_le_quarter_sqrt_nodeEnergyFloor hu
    _ = Real.sqrt ((u ^ 2 / 6) / 100) / 2 -
        Real.sqrt ((u ^ 2 / 6) / 100) / 4 := by ring

/-- The existing width-cutoff Gaussian-chord resolution with unit budget is
at least quadratic in width, hence has no larger logarithmic mesh excess. -/
theorem widthCutoffChordMesh_log_excess_le_quadraticWidth
    {n r : ℕ} (hn : 1 ≤ n) (hr : r ≠ 0) :
    Real.log (n : ℝ) *
        (4 / (initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
          n r (n : ℝ) 1 : ℝ)) ≤
      Real.log (n : ℝ) * (4 / (((n * n : ℕ) : ℝ))) := by
  let N := initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
    n r (n : ℝ) 1
  have hN : 0 < (N : ℝ) := by
    exact_mod_cast
      initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice_pos
        n r (n : ℝ) 1
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hcoeff :=
    initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshCoefficient_widthCutoff
      (n := n) (r := r) hr
  have hceil := Nat.le_ceil
    (2 * (initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshCoefficient
      n r (n : ℝ) + 1) / (1 : ℝ))
  have hquadratic : (n : ℝ) ^ 2 ≤ (N : ℝ) := by
    have hNexpr : (N : ℝ) =
        (Nat.ceil (2 *
          (initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshCoefficient
            n r (n : ℝ) + 1) / (1 : ℝ)) : ℝ) + 1 := by
      simp only [N,
        initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice,
        Nat.cast_add, Nat.cast_one]
    rw [hcoeff] at hceil
    rw [hcoeff] at hNexpr
    nlinarith [sq_nonneg (n : ℝ)]
  have hden : 0 < (((n * n : ℕ) : ℝ)) := by
    norm_cast
    exact Nat.mul_pos (lt_of_lt_of_le Nat.zero_lt_one hn)
      (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hfrac : 4 / (N : ℝ) ≤ 4 / (((n * n : ℕ) : ℝ)) := by
    apply (div_le_div_iff₀ hN hden).2
    norm_cast at *
    nlinarith [hquadratic]
  exact mul_le_mul_of_nonneg_left hfrac hlog

/-- The tracked width-cutoff resolution choice satisfies the scheduled
half-to-quarter node-margin slack at every sufficiently large width. -/
theorem eventually_scheduledChordJet_widthCutoffMesh_marginSlack
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) (target : RealTrigPolynomial) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let N :=
        initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
          n r (n : ℝ) 1
      let B := fullEntryGaussianTrainableThreshold n r
        (logarithmicTailTolerance n (D + 5))
      let residualCap := B + target.coefficientSum +
        frozenResidualNormLogarithmicRadius n (D + 3)
      let u := logarithmicTailTolerance n (D + 2) / (8 * (1 + residualCap))
      Real.log (n : ℝ) * (4 / (N : ℝ)) ≤
        Real.sqrt ((u ^ 2 / 6) / 100) / 2 -
          Real.sqrt ((u ^ 2 / 6) / 100) / 4 := by
  have hRpos : 0 < R := by linarith
  have hrank := (tendsto_logarithmicHiddenRank_atTop hRpos).eventually
    (eventually_ge_atTop 1)
  have hquad := eventually_scheduledChordJet_quadraticMesh_marginSlack
    (R := R) hD target
  filter_upwards [eventually_ge_atTop 1, hrank, hquad] with n hn hrank hquad
  dsimp only at hquad ⊢
  have hr : logarithmicHiddenRank R n ≠ 0 := by omega
  exact (widthCutoffChordMesh_log_excess_le_quadraticWidth hn hr).trans hquad

#print axioms eventually_quadraticWidthChordMesh_log_le_tolerance
#print axioms eventually_scheduledChordJet_quadraticMesh_le_u_div_hundred
#print axioms u_div_hundred_le_quarter_sqrt_nodeEnergyFloor
#print axioms eventually_scheduledChordJet_quadraticMesh_marginSlack
#print axioms widthCutoffChordMesh_log_excess_le_quadraticWidth
#print axioms eventually_scheduledChordJet_widthCutoffMesh_marginSlack

end

end MMNNTrain
