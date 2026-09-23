import MMNNTrain.InitializationPostKickAnalyticCurveNetCoreCanonicalBudget
import MMNNTrain.InitializationFullEntryGaussianBudgetLogarithmicRank
import MMNNTrain.InitializationSelectedStoppedRateControls

/-!
# Selected dynamics scalars at logarithmic rank

The canonical first-kick curvature estimate has a simple obstruction at the
manuscript kick scale.  For the viable post-entry scalar, the selected step
exponent converts an explicit polylogarithmic curvature envelope into the
required eventual stability inequality.
-/

namespace MMNNTrain

open Filter Topology

noncomputable section

/-- The canonical candidate curvature cap always contains its bare
`4 * (n + 1)` contribution. -/
theorem four_mul_succ_le_fullEntryCandidateCurvatureCap
    (target : RealTrigPolynomial) (n r : ℕ) (B A W eta : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (heta : 0 ≤ eta) :
    4 * ((n : ℝ) + 1) ≤ fullEntryCandidateCurvatureCap target n r B A W eta := by
  have hbase : 0 ≤ fullEntryBaseResidualCap target n B A := by
    dsimp only [fullEntryBaseResidualCap]
    exact add_nonneg (add_nonneg hB (mul_nonneg (Nat.cast_nonneg _) hA))
      target.coefficientSum_nonneg
  have houtput : 0 ≤ fullEntryCandidateOutputAmplitudeCap target n B A eta := by
    dsimp only [fullEntryCandidateOutputAmplitudeCap]
    exact add_nonneg hA (mul_nonneg heta hbase)
  have hresidual : 0 ≤ fullEntryCandidateResidualCap target n r B A W eta := by
    dsimp only [fullEntryCandidateResidualCap]
    exact add_nonneg hbase (mul_nonneg heta (Real.sqrt_nonneg _))
  unfold fullEntryCandidateCurvatureCap populationLossLineUniformCurvatureQuadraticConstant
  have hsquare : 0 ≤
      2 * ((n : ℝ) * fullEntryCandidateOutputAmplitudeCap target n B A eta *
        Real.sqrt (((n : ℝ) + 1) * ((r : ℝ) * W ^ 2))) ^ 2 := by positivity
  have hlast : 0 ≤
      fullEntryCandidateResidualCap target n r B A W eta * (n : ℝ) *
        (2 * Real.sqrt (((n : ℝ) + 1) * ((r : ℝ) * W ^ 2)) +
          fullEntryCandidateOutputAmplitudeCap target n B A eta *
            Real.sqrt (((n : ℝ) + 1) * ((r : ℝ) * W ^ 2)) ^ 2) := by
    exact mul_nonneg (mul_nonneg hresidual (Nat.cast_nonneg _))
      (add_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
        (mul_nonneg houtput (sq_nonneg _)))
  linarith

/-- Consequently, for positive width and rank, a fixed expansion above
`1/4` makes the canonical first-kick scalar strictly larger than one.  Thus
that scalar cannot be discharged by a large-width argument at such an
expansion. -/
theorem one_lt_etaKick_mul_fullEntryCandidateCurvatureCap_of_quarter_lt_expansion
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0)
    (B A W expansion : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (_hW : 0 ≤ W)
    (hexpansion : 1 / 4 < expansion) :
    1 < etaKick n r expansion *
      fullEntryCandidateCurvatureCap target n r B A W (etaKick n r expansion) := by
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn
  have hrpos : 0 < r := Nat.pos_of_ne_zero hr
  have heta : 0 < etaKick n r expansion :=
    etaKick_pos hnpos hrpos (by linarith)
  have hcap := four_mul_succ_le_fullEntryCandidateCurvatureCap
    target n r B A W (etaKick n r expansion) hB hA heta.le
  have hsqrt : 1 ≤ Real.sqrt (r : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hrpos)
  have hkickle : 4 * expansion ≤ etaKick n r expansion * (4 * ((n : ℝ) + 1)) := by
    unfold etaKick
    have hnreal : 0 < (n : ℝ) := by exact_mod_cast hnpos
    have hsqrtExpansion : expansion ≤ Real.sqrt (r : ℝ) * expansion := by
      nlinarith
    have heq :
        (Real.sqrt (r : ℝ) * expansion / (n : ℝ)) * (4 * ((n : ℝ) + 1)) =
          4 * (Real.sqrt (r : ℝ) * expansion) * (1 + 1 / (n : ℝ)) := by
      field_simp
    rw [heq]
    calc
      4 * expansion ≤ 4 * (Real.sqrt (r : ℝ) * expansion) := by nlinarith
      _ ≤ 4 * (Real.sqrt (r : ℝ) * expansion) * (1 + 1 / (n : ℝ)) := by
        exact le_mul_of_one_le_right (by positivity)
          (le_add_of_nonneg_right (by positivity))
  have hscaled := mul_le_mul_of_nonneg_left hcap heta.le
  nlinarith

/-- An `n * log(n)^(2 Kanc)` upper envelope for any nonnegative curvature
sequence is sufficient for the selected post-entry step exponent to make the
twice-curvature product eventually at most one. -/
theorem eventually_selected_postEntryCurvature_stable_of_envelope
    (Kanc deltaExp : ℝ) (hdelta : 0 < deltaExp)
    (curvature : ℕ → ℝ)
    (henvelope : ∀ᶠ n : ℕ in atTop,
      curvature n ≤ (n : ℝ) * (Real.log (n : ℝ)) ^ (2 * Kanc)) :
    ∀ᶠ n : ℕ in atTop,
      2 * etaInfinity n (selectedStepExponent Kanc deltaExp) * curvature n ≤ 1 := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ deltaExp) atTop atTop :=
    (tendsto_rpow_atTop hdelta).comp hlog
  have hlarge : ∀ᶠ n : ℕ in atTop, 2 ≤ (Real.log (n : ℝ)) ^ deltaExp :=
    hpow.eventually (eventually_ge_atTop 2)
  filter_upwards [henvelope, hlarge, eventually_gt_atTop (1 : ℕ)] with n henv hlarge hn
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hstep : selectedStepExponent Kanc deltaExp = 2 * Kanc + deltaExp := rfl
  have hselected :
      2 * etaInfinity n (selectedStepExponent Kanc deltaExp) *
          ((n : ℝ) * (Real.log (n : ℝ)) ^ (2 * Kanc)) =
        2 / (Real.log (n : ℝ)) ^ deltaExp := by
    rw [hstep]
    unfold etaInfinity
    rw [Real.rpow_add hlogpos]
    field_simp [ne_of_gt hnreal, ne_of_gt (Real.rpow_pos_of_pos hlogpos (2 * Kanc)),
      ne_of_gt (Real.rpow_pos_of_pos hlogpos deltaExp)]
  calc
    2 * etaInfinity n (selectedStepExponent Kanc deltaExp) * curvature n ≤
        2 * etaInfinity n (selectedStepExponent Kanc deltaExp) *
          ((n : ℝ) * (Real.log (n : ℝ)) ^ (2 * Kanc)) := by
      exact mul_le_mul_of_nonneg_left henv (by
        exact mul_nonneg (by norm_num) (etaInfinity_pos hn).le)
    _ = 2 / (Real.log (n : ℝ)) ^ deltaExp := hselected
    _ ≤ 1 := (div_le_one₀ (by positivity)).2 hlarge

/-- Shared Gaussian quantiles and logarithmic hidden rank require no change
to the selected-exponent argument: it remains only to establish the displayed
explicit curvature envelope for those concrete thresholds. -/
theorem eventually_sharedQuantile_logarithmicRank_postEntryCurvature_stable
    (target : RealTrigPolynomial) (R Kanc deltaExp zeta expansion : ℝ)
    (_hKanc : 0 ≤ Kanc) (hdelta : 0 < deltaExp) (rho : ℕ → ℝ)
    (henvelope : ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n zeta
      let T := fullEntryGaussianTrainableThreshold n r q
      let O := fullEntryGaussianOuterThreshold n r q
      populationLossLineUniformCurvatureQuadraticConstant n
          (T + (etaKick n r expansion *
              Real.sqrt (fullEntryGradientNormSqCap target n r T T O) + rho n) +
            (n : ℝ) * (T +
              (etaKick n r expansion *
                Real.sqrt (fullEntryGradientNormSqCap target n r T T O) + rho n)) +
            target.coefficientSum)
          (T + (etaKick n r expansion *
            Real.sqrt (fullEntryGradientNormSqCap target n r T T O) + rho n))
          ((r : ℝ) * O ^ 2) ≤
        (n : ℝ) * (Real.log (n : ℝ)) ^ (2 * Kanc)) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n zeta
      let T := fullEntryGaussianTrainableThreshold n r q
      let O := fullEntryGaussianOuterThreshold n r q
      2 * etaInfinity n (selectedStepExponent Kanc deltaExp) *
        populationLossLineUniformCurvatureQuadraticConstant n
          (T + (etaKick n r expansion *
              Real.sqrt (fullEntryGradientNormSqCap target n r T T O) + rho n) +
            (n : ℝ) * (T +
              (etaKick n r expansion *
                Real.sqrt (fullEntryGradientNormSqCap target n r T T O) + rho n)) +
            target.coefficientSum)
          (T + (etaKick n r expansion *
            Real.sqrt (fullEntryGradientNormSqCap target n r T T O) + rho n))
          ((r : ℝ) * O ^ 2) ≤ 1 := by
  let curvature : ℕ → ℝ := fun n ↦
    let r := logarithmicHiddenRank R n
    let q := logarithmicTailTolerance n zeta
    let T := fullEntryGaussianTrainableThreshold n r q
    let O := fullEntryGaussianOuterThreshold n r q
    populationLossLineUniformCurvatureQuadraticConstant n
      (T + (etaKick n r expansion *
          Real.sqrt (fullEntryGradientNormSqCap target n r T T O) + rho n) +
        (n : ℝ) * (T +
          (etaKick n r expansion *
            Real.sqrt (fullEntryGradientNormSqCap target n r T T O) + rho n)) +
        target.coefficientSum)
      (T + (etaKick n r expansion *
        Real.sqrt (fullEntryGradientNormSqCap target n r T T O) + rho n))
      ((r : ℝ) * O ^ 2)
  simpa only [curvature] using
    eventually_selected_postEntryCurvature_stable_of_envelope
      Kanc deltaExp hdelta curvature henvelope

end

end MMNNTrain
