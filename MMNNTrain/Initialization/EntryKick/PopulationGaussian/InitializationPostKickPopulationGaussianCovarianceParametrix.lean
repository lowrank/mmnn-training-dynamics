import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureRowAffineGaussianCovariance

/-!
# Population Gaussian covariance for a post-kick hidden curve

This is the first concrete population-covariance layer of the manuscript's
post-kick parametrix.  For an arbitrary deterministic hidden curve `Theta`,
it identifies the phase-and-row averaged outer feature covariance with the
literal Gaussian chord kernel

`(1 / 2) * exp (-‖Theta x - Theta y‖² / (6 r))`.

The subsequent localization estimate needs the shell chord and derivative
geometry.  This file introduces no surrogate shell premise: it records the
exact kernel, its elementary bounds, its integral action, and unconditional
pointwise defect bounds for any proposed parametrix vector.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- Squared Euclidean chord length of a rank-`r` hidden curve. -/
def postKickHiddenCurveChordSq (r : ℕ) (Theta : ℝ → Fin r → ℝ)
    (x y : ℝ) : ℝ :=
  ∑ i, (Theta x i - Theta y i) ^ 2

/-- The exact population outer-feature covariance kernel associated with a
deterministic hidden curve. -/
def postKickPopulationGaussianCovarianceKernel
    (r : ℕ) (Theta : ℝ → Fin r → ℝ) (x y : ℝ) : ℝ :=
  Real.exp (-(postKickHiddenCurveChordSq r Theta x y / (6 * (r : ℝ)))) / 2

/-- Averaging a full-period phase and one initialized Gaussian outer row
gives the manuscript's exact population covariance kernel. -/
theorem integral_outerFeatureRowPair_sine_hiddenCurve_eq_postKickPopulationKernel
    {n r : ℕ} (hr : r ≠ 0) (k : Fin n) (Theta : ℝ → Fin r → ℝ) (x y : ℝ) :
    (∫ p, Real.sin (p.1 + ∑ i, p.2 i * Theta x i) *
      Real.sin (p.1 + ∑ i, p.2 i * Theta y i)
      ∂((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k))) =
      postKickPopulationGaussianCovarianceKernel r Theta x y := by
  rw [integral_outerFeatureRowPair_sine_affine_covariance_eq_gaussian]
  unfold postKickPopulationGaussianCovarianceKernel postKickHiddenCurveChordSq
  rw [outerWeightVariance_coe]
  rw [← Finset.sum_div]
  have hrReal : (r : ℝ) ≠ 0 := by exact_mod_cast hr
  set S : ℝ := ∑ i, (Theta x i - Theta y i) ^ 2
  have hscale (S : ℝ) :
      -(1 / (3 * (r : ℝ)) * (S / 2)) = -(S / (6 * (r : ℝ))) := by
    field_simp [hrReal]
    ring
  rw [hscale S]

/-- The cosine-row population covariance has the same exact Gaussian chord
kernel after phase averaging. -/
theorem integral_outerFeatureRowPair_cosine_hiddenCurve_eq_postKickPopulationKernel
    {n r : ℕ} (hr : r ≠ 0) (k : Fin n) (Theta : ℝ → Fin r → ℝ) (x y : ℝ) :
    (∫ p, Real.cos (p.1 + ∑ i, p.2 i * Theta x i) *
      Real.cos (p.1 + ∑ i, p.2 i * Theta y i)
      ∂((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k))) =
      postKickPopulationGaussianCovarianceKernel r Theta x y := by
  rw [integral_outerFeatureRowPair_cosine_affine_covariance_eq_gaussian]
  unfold postKickPopulationGaussianCovarianceKernel postKickHiddenCurveChordSq
  rw [outerWeightVariance_coe]
  rw [← Finset.sum_div]
  have hrReal : (r : ℝ) ≠ 0 := by exact_mod_cast hr
  set S : ℝ := ∑ i, (Theta x i - Theta y i) ^ 2
  have hscale (S : ℝ) :
      -(1 / (3 * (r : ℝ)) * (S / 2)) = -(S / (6 * (r : ℝ))) := by
    field_simp [hrReal]
    ring
  rw [hscale S]

/-- Concrete specialization to the learned MMNN hidden curve.  In
particular, this applies verbatim when `trainable` is the first post-kick
iterate. -/
theorem integral_outerFeatureRowPair_sine_learnedHiddenCurve_eq_postKickPopulationKernel
    {n r : ℕ} (hr : r ≠ 0) (k : Fin n)
    (fixed : FixedParameters n r) (trainable : TrainableParameters n r) (x y : ℝ) :
    (∫ p, Real.sin (p.1 + ∑ i, p.2 i * hiddenCurve fixed trainable x i) *
      Real.sin (p.1 + ∑ i, p.2 i * hiddenCurve fixed trainable y i)
      ∂((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k))) =
      postKickPopulationGaussianCovarianceKernel r (hiddenCurve fixed trainable) x y :=
  integral_outerFeatureRowPair_sine_hiddenCurve_eq_postKickPopulationKernel
    hr k (hiddenCurve fixed trainable) x y

theorem postKickHiddenCurveChordSq_nonneg
    (r : ℕ) (Theta : ℝ → Fin r → ℝ) (x y : ℝ) :
    0 ≤ postKickHiddenCurveChordSq r Theta x y := by
  unfold postKickHiddenCurveChordSq
  positivity

theorem postKickPopulationGaussianCovarianceKernel_nonneg
    (r : ℕ) (Theta : ℝ → Fin r → ℝ) (x y : ℝ) :
    0 ≤ postKickPopulationGaussianCovarianceKernel r Theta x y := by
  unfold postKickPopulationGaussianCovarianceKernel
  positivity

/-- At positive hidden rank, the population covariance kernel is bounded by
the phase-average mass `1/2`. -/
theorem postKickPopulationGaussianCovarianceKernel_le_half
    {r : ℕ} (hr : r ≠ 0) (Theta : ℝ → Fin r → ℝ) (x y : ℝ) :
    postKickPopulationGaussianCovarianceKernel r Theta x y ≤ 1 / 2 := by
  unfold postKickPopulationGaussianCovarianceKernel
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [Real.exp_le_one_iff]
  have hrPos : 0 < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
  exact neg_nonpos.mpr (div_nonneg
    (postKickHiddenCurveChordSq_nonneg r Theta x y) (by positivity))

theorem postKickPopulationGaussianCovarianceKernel_comm
    (r : ℕ) (Theta : ℝ → Fin r → ℝ) (x y : ℝ) :
    postKickPopulationGaussianCovarianceKernel r Theta x y =
      postKickPopulationGaussianCovarianceKernel r Theta y x := by
  unfold postKickPopulationGaussianCovarianceKernel postKickHiddenCurveChordSq
  congr 3
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Literal integral action of the population Gaussian covariance. -/
def postKickPopulationGaussianCovarianceAction
    (r : ℕ) (Theta : ℝ → Fin r → ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y, postKickPopulationGaussianCovarianceKernel r Theta x y * h y
    ∂normalizedIntervalMeasure

/-- Pointwise defect of an arbitrary proposed population parametrix.  In the
manuscript the proposed vector is `Lambda * kappa * c_Theta⁻¹ * v`. -/
def postKickPopulationParametrixDefect
    (r : ℕ) (Theta : ℝ → Fin r → ℝ) (v h : ℝ → ℝ) (x : ℝ) : ℝ :=
  v x - postKickPopulationGaussianCovarianceAction r Theta h x

@[simp] theorem postKickPopulationParametrixDefect_apply
    (r : ℕ) (Theta : ℝ → Fin r → ℝ) (v h : ℝ → ℝ) (x : ℝ) :
    postKickPopulationParametrixDefect r Theta v h x =
      v x - ∫ y, postKickPopulationGaussianCovarianceKernel r Theta x y * h y
        ∂normalizedIntervalMeasure :=
  rfl

/-- The Gaussian population action is bounded pointwise by one half of the
`L¹` mass.  The explicit integrability hypotheses are technical and are
automatic for the continuous shell parametrices used in the manuscript. -/
theorem abs_postKickPopulationGaussianCovarianceAction_le_half_integral_abs
    {r : ℕ} (hr : r ≠ 0) (Theta : ℝ → Fin r → ℝ) (h : ℝ → ℝ) (x : ℝ)
    (hprod : Integrable
      (fun y ↦ postKickPopulationGaussianCovarianceKernel r Theta x y * h y)
      normalizedIntervalMeasure)
    (habs : Integrable (fun y ↦ |h y|) normalizedIntervalMeasure) :
    |postKickPopulationGaussianCovarianceAction r Theta h x| ≤
      (1 / 2 : ℝ) * ∫ y, |h y| ∂normalizedIntervalMeasure := by
  unfold postKickPopulationGaussianCovarianceAction
  calc
    |∫ y, postKickPopulationGaussianCovarianceKernel r Theta x y * h y
        ∂normalizedIntervalMeasure| ≤
        ∫ y, |postKickPopulationGaussianCovarianceKernel r Theta x y * h y|
          ∂normalizedIntervalMeasure := abs_integral_le_integral_abs
    _ ≤ ∫ y, (1 / 2 : ℝ) * |h y| ∂normalizedIntervalMeasure := by
      apply integral_mono
      · exact hprod.abs
      · exact habs.const_mul (1 / 2)
      · intro y
        change |postKickPopulationGaussianCovarianceKernel r Theta x y * h y| ≤
          (1 / 2 : ℝ) * |h y|
        rw [abs_mul, abs_of_nonneg
          (postKickPopulationGaussianCovarianceKernel_nonneg r Theta x y)]
        exact mul_le_mul_of_nonneg_right
          (postKickPopulationGaussianCovarianceKernel_le_half hr Theta x y) (abs_nonneg _)
    _ = (1 / 2 : ℝ) * ∫ y, |h y| ∂normalizedIntervalMeasure := by
      rw [integral_const_mul]

/-- Unconditional pointwise defect bound for any concrete parametrix
candidate.  Improving this to the manuscript's small shell defect is exactly
where chord localization and derivative control enter. -/
theorem abs_postKickPopulationParametrixDefect_le
    {r : ℕ} (hr : r ≠ 0) (Theta : ℝ → Fin r → ℝ) (v h : ℝ → ℝ) (x : ℝ)
    (hprod : Integrable
      (fun y ↦ postKickPopulationGaussianCovarianceKernel r Theta x y * h y)
      normalizedIntervalMeasure)
    (habs : Integrable (fun y ↦ |h y|) normalizedIntervalMeasure) :
    |postKickPopulationParametrixDefect r Theta v h x| ≤
      |v x| + (1 / 2 : ℝ) * ∫ y, |h y| ∂normalizedIntervalMeasure := by
  unfold postKickPopulationParametrixDefect
  exact (abs_sub _ _).trans (add_le_add (le_refl |v x|)
    (abs_postKickPopulationGaussianCovarianceAction_le_half_integral_abs
      hr Theta h x hprod habs))

end

end MMNNTrain
