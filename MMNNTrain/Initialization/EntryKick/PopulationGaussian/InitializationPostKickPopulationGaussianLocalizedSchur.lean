import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianCovarianceShellLocalization
import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianCovarianceOperatorPositive
import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianCovarianceRescaling
import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianMomentBounds
import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianHardCutoffIntervalIntegrable
import MMNNTrain.Initialization.EntryKick.Reference.InitializationPostKickStrictReferenceCandidate

/-!
# Localized Schur bound for the post-kick Gaussian covariance

The analytic-core lower chord makes every row of the population Gaussian
kernel have small `L¹` mass.  A symmetric Schur estimate then gives the same
operator-norm bound.  The final theorem transfers this population estimate to
the frozen-high finite-source covariance while leaving only its empirical
operator comparison error explicit.
-/

namespace MMNNTrain

open Filter MeasureTheory Set
open scoped ENNReal Interval

noncomputable section

private instance : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
  rw [normalizedIntervalMeasure_univ]
  norm_num⟩

private abbrev sourceL2 := Lp ℝ 2 normalizedIntervalMeasure

/-- The explicit normalized row-mass bound supplied by a quadratic chord
floor.  The factor `1/4` is the product of the phase-average `1/2` and the
normalization of Lebesgue measure on `[-1,1]`. -/
def postKickPopulationGaussianLocalizedSchurBound (r : ℕ) (lower : ℝ) : ℝ :=
  (1 / 4 : ℝ) * Real.sqrt (Real.pi / (lower / (6 * (r : ℝ))))

theorem postKickPopulationGaussianLocalizedSchurBound_nonneg
    (r : ℕ) (lower : ℝ) :
    0 ≤ postKickPopulationGaussianLocalizedSchurBound r lower := by
  unfold postKickPopulationGaussianLocalizedSchurBound
  positivity

private theorem integral_exp_neg_mul_sq_interval_le
    {a s t : ℝ} (ha : 0 < a) (hst : s ≤ t) :
    (∫ u in s..t, Real.exp (-a * u ^ 2)) ≤ Real.sqrt (Real.pi / a) := by
  rw [intervalIntegral.integral_of_le hst]
  exact (integral_mono_measure Measure.restrict_le_self
    (ae_of_all _ fun u ↦ Real.exp_nonneg _)
    (integrable_exp_neg_mul_sq ha)).trans_eq (integral_gaussian a)

/-- On the literal lower-chord event, each population-kernel row has Gaussian
mass of order `sqrt (r / lower)`. -/
theorem integral_postKickPopulationGaussianCovarianceKernel_le_localizedSchur
    {n r : ℕ} (hr : r ≠ 0) {target : RealTrigPolynomial}
    {expansion lower : ℝ} (hlower : 0 < lower)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    (∫ y, postKickPopulationGaussianCovarianceKernel r
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion z) x y
        ∂normalizedIntervalMeasure) ≤
      postKickPopulationGaussianLocalizedSchurBound r lower := by
  let a : ℝ := lower / (6 * (r : ℝ))
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
  have ha : 0 < a := by
    dsimp only [a]
    positivity
  have hsource : ∀ᵐ y ∂normalizedIntervalMeasure, y ∈ Icc (-1 : ℝ) 1 := by
    rw [normalizedIntervalMeasure]
    exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc)
      (1 / 2 : ENNReal)
  have hkernel : ∀ᵐ y ∂normalizedIntervalMeasure,
      postKickPopulationGaussianCovarianceKernel r
          (initializationPostFirstKickHiddenCurveContinuousMap target expansion z) x y ≤
        Real.exp (-a * (x - y) ^ 2) / 2 := by
    filter_upwards [hsource] with y hy
    have h := postKickPopulationGaussianCovarianceKernel_le_of_mem_uniformChordLower
      hr hlower.le hz hx hy
    change postKickPopulationGaussianCovarianceKernel r
        (hiddenCurve (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1
              (decodeInitialization z).2 target.eval)
            (etaKick n r expansion))) x y ≤ _
    calc
      _ ≤ Real.exp (-(lower * (x - y) ^ 2 / (6 * (r : ℝ)))) / 2 := h
      _ = Real.exp (-a * (x - y) ^ 2) / 2 := by
        congr 2
        dsimp only [a]
        field_simp
  have hmajorant : Integrable (fun y ↦ Real.exp (-a * (x - y) ^ 2) / 2)
      normalizedIntervalMeasure := by
    apply Integrable.of_bound (by fun_prop) (1 / 2)
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hexponent : -a * (x - y) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (sq_nonneg _)
    exact div_le_div_of_nonneg_right
      (Real.exp_le_one_iff.mpr hexponent)
      (by norm_num)
  calc
    (∫ y, postKickPopulationGaussianCovarianceKernel r
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion z) x y
        ∂normalizedIntervalMeasure) ≤
        ∫ y, Real.exp (-a * (x - y) ^ 2) / 2 ∂normalizedIntervalMeasure := by
      apply integral_mono_ae
      · have hcontinuous : Continuous (fun y ↦
            postKickPopulationGaussianCovarianceKernel r
              (initializationPostFirstKickHiddenCurveContinuousMap target expansion z) x y) := by
          unfold postKickPopulationGaussianCovarianceKernel postKickHiddenCurveChordSq
          fun_prop
        apply Integrable.of_bound hcontinuous.aestronglyMeasurable (1 / 2)
        filter_upwards with y
        rw [Real.norm_eq_abs, abs_of_nonneg
          (postKickPopulationGaussianCovarianceKernel_nonneg r
            (initializationPostFirstKickHiddenCurveContinuousMap target expansion z) x y)]
        exact postKickPopulationGaussianCovarianceKernel_le_half hr _ x y
      · exact hmajorant
      · exact hkernel
    _ = (1 / 4 : ℝ) *
        ∫ u in (-1 - x)..(1 - x), Real.exp (-a * u ^ 2) := by
      have hrescale := integral_normalizedIntervalMeasure_comp_add_div
        (fun y ↦ Real.exp (-a * (x - y) ^ 2) / 2) x 1 (by norm_num)
      rw [hrescale, intervalIntegral.integral_div]
      norm_num
      ring
    _ ≤ (1 / 4 : ℝ) * Real.sqrt (Real.pi / a) := by
      gcongr
      exact integral_exp_neg_mul_sq_interval_le ha (by linarith)
    _ = postKickPopulationGaussianLocalizedSchurBound r lower := by
      simp only [postKickPopulationGaussianLocalizedSchurBound, a]

/-- The row-mass estimate upgrades by the symmetric Schur argument to an
operator-norm estimate. -/
theorem norm_postKickPopulationGaussianCovarianceOperator_le_localizedSchur
    {n r : ℕ} (hr : r ≠ 0) {target : RealTrigPolynomial}
    {expansion lower : ℝ} (hlower : 0 < lower)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower) :
    ‖postKickPopulationGaussianCovarianceOperator hr
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)‖ ≤
      postKickPopulationGaussianLocalizedSchurBound r lower := by
  let Theta := initializationPostFirstKickHiddenCurveContinuousMap target expansion z
  let K : ℝ → ℝ → ℝ := fun x y ↦
    postKickPopulationGaussianCovarianceKernel r Theta x y
  let C := postKickPopulationGaussianLocalizedSchurBound r lower
  have hC : 0 ≤ C := postKickPopulationGaussianLocalizedSchurBound_nonneg r lower
  have hsource : ∀ᵐ x ∂normalizedIntervalMeasure, x ∈ Icc (-1 : ℝ) 1 := by
    rw [normalizedIntervalMeasure]
    exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc)
      (1 / 2 : ENNReal)
  have hrow : ∀ x ∈ Icc (-1 : ℝ) 1,
      (∫ y, K x y ∂normalizedIntervalMeasure) ≤ C := by
    intro x hx
    exact integral_postKickPopulationGaussianCovarianceKernel_le_localizedSchur
      hr hlower hz hx
  have hsymm : (postKickPopulationGaussianCovarianceOperator hr Theta :
      sourceL2 →ₗ[ℝ] sourceL2).IsSymmetric := by
    intro f g
    exact inner_postKickPopulationGaussianCovarianceOperator_comm hr Theta f g
  rw [ContinuousLinearMap.norm_eq_iSup_rayleighQuotient _ hsymm]
  apply ciSup_le
  intro f
  by_cases hfzero : f = 0
  · simpa [hfzero, ContinuousLinearMap.rayleighQuotient] using hC
  have hf2 : Integrable (fun x ↦ f x ^ 2) normalizedIntervalMeasure := by
    rw [← memLp_two_iff_integrable_sq (Lp.memLp f).1]
    exact Lp.memLp f
  have hf1 : Integrable f normalizedIntervalMeasure :=
    (Lp.memLp f).integrable (by norm_num)
  have hKmeas : Measurable (fun p : ℝ × ℝ ↦ K p.1 p.2) := by
    dsimp only [K, Theta]
    unfold postKickPopulationGaussianCovarianceKernel postKickHiddenCurveChordSq
    fun_prop
  let F : ℝ × ℝ → ℝ := fun p ↦ K p.1 p.2 * f p.1 * f p.2
  let G₁ : ℝ × ℝ → ℝ := fun p ↦ K p.1 p.2 * f p.1 ^ 2
  let G₂ : ℝ × ℝ → ℝ := fun p ↦ K p.1 p.2 * f p.2 ^ 2
  have hF : Integrable F
      (normalizedIntervalMeasure.prod normalizedIntervalMeasure) := by
    apply Integrable.mono'
      (hf1.norm.mul_prod hf1.norm)
    · exact ((hKmeas.aestronglyMeasurable.mul
          ((Lp.stronglyMeasurable f).measurable.comp measurable_fst
            |>.aestronglyMeasurable)).mul
          ((Lp.stronglyMeasurable f).measurable.comp measurable_snd
            |>.aestronglyMeasurable))
    · filter_upwards with p
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (postKickPopulationGaussianCovarianceKernel_nonneg r Theta p.1 p.2)]
      have hhalf := postKickPopulationGaussianCovarianceKernel_le_half hr Theta p.1 p.2
      calc
        postKickPopulationGaussianCovarianceKernel r Theta p.1 p.2 * |f p.1| * |f p.2| ≤
            1 * |f p.1| * |f p.2| := by
          gcongr
          nlinarith
        _ = ‖f p.1‖ * ‖f p.2‖ := by simp only [Real.norm_eq_abs, one_mul]
  have hG₁ : Integrable G₁
      (normalizedIntervalMeasure.prod normalizedIntervalMeasure) := by
    apply Integrable.mono' ((hf2.comp_fst normalizedIntervalMeasure).const_mul (1 / 2))
    · exact hKmeas.aestronglyMeasurable.mul
          (((Lp.stronglyMeasurable f).measurable.comp measurable_fst).pow_const 2
            |>.aestronglyMeasurable)
    · filter_upwards with p
      dsimp only [G₁]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
        (postKickPopulationGaussianCovarianceKernel_nonneg r Theta p.1 p.2)
        (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right
        (postKickPopulationGaussianCovarianceKernel_le_half hr Theta p.1 p.2)
        (sq_nonneg _)
  have hG₂ : Integrable G₂
      (normalizedIntervalMeasure.prod normalizedIntervalMeasure) := by
    apply Integrable.mono' ((hf2.comp_snd normalizedIntervalMeasure).const_mul (1 / 2))
    · exact hKmeas.aestronglyMeasurable.mul
          (((Lp.stronglyMeasurable f).measurable.comp measurable_snd).pow_const 2
            |>.aestronglyMeasurable)
    · filter_upwards with p
      dsimp only [G₂]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
        (postKickPopulationGaussianCovarianceKernel_nonneg r Theta p.1 p.2)
        (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right
        (postKickPopulationGaussianCovarianceKernel_le_half hr Theta p.1 p.2)
        (sq_nonneg _)
  have hnormsq : (∫ x, f x ^ 2 ∂normalizedIntervalMeasure) = ‖f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards with x
    rw [Real.inner_apply]
    ring
  have hG₁bound : (∫ p, G₁ p
      ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure)) ≤ C * ‖f‖ ^ 2 := by
    rw [integral_prod G₁ hG₁]
    calc
      (∫ x, ∫ y, G₁ (x, y) ∂normalizedIntervalMeasure
          ∂normalizedIntervalMeasure) =
          ∫ x, f x ^ 2 * (∫ y, K x y ∂normalizedIntervalMeasure)
            ∂normalizedIntervalMeasure := by
        apply integral_congr_ae
        filter_upwards with x
        dsimp only [G₁]
        rw [mul_comm, ← integral_mul_const]
      _ ≤ ∫ x, f x ^ 2 * C ∂normalizedIntervalMeasure := by
        apply integral_mono_ae
        · convert hG₁.integral_prod_left using 1
          funext x
          dsimp only [G₁]
          rw [mul_comm, ← integral_mul_const]
        · exact hf2.mul_const C
        · filter_upwards [hsource] with x hx
          exact mul_le_mul_of_nonneg_left (hrow x hx) (sq_nonneg _)
      _ = C * ‖f‖ ^ 2 := by rw [integral_mul_const, hnormsq, mul_comm]
  have hG₂bound : (∫ p, G₂ p
      ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure)) ≤ C * ‖f‖ ^ 2 := by
    rw [integral_prod G₂ hG₂]
    calc
      (∫ x, ∫ y, G₂ (x, y) ∂normalizedIntervalMeasure
          ∂normalizedIntervalMeasure) =
          ∫ y, f y ^ 2 * (∫ x, K y x ∂normalizedIntervalMeasure)
            ∂normalizedIntervalMeasure := by
        rw [integral_integral_swap hG₂]
        apply integral_congr_ae
        filter_upwards with y
        dsimp only [G₂, K]
        simp_rw [postKickPopulationGaussianCovarianceKernel_comm r Theta]
        rw [mul_comm, ← integral_mul_const]
      _ ≤ ∫ y, f y ^ 2 * C ∂normalizedIntervalMeasure := by
        apply integral_mono_ae
        · convert hG₂.integral_prod_right using 1
          funext y
          dsimp only [G₂, K]
          simp_rw [postKickPopulationGaussianCovarianceKernel_comm r Theta]
          rw [mul_comm, ← integral_mul_const]
        · exact hf2.mul_const C
        · filter_upwards [hsource] with y hy
          exact mul_le_mul_of_nonneg_left (hrow y hy) (sq_nonneg _)
      _ = C * ‖f‖ ^ 2 := by rw [integral_mul_const, hnormsq, mul_comm]
  have hquadratic : inner ℝ
      (postKickPopulationGaussianCovarianceOperator hr Theta f) f ≤ C * ‖f‖ ^ 2 := by
    rw [inner_postKickPopulationGaussianCovarianceOperator_eq_integral_kernel hr Theta f f,
      ← integral_prod F hF]
    calc
      (∫ p, F p ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure)) ≤
          ∫ p, (G₁ p + G₂ p) / 2
            ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure) := by
        apply integral_mono hF ((hG₁.add hG₂).div_const 2)
        intro p
        change K p.1 p.2 * f p.1 * f p.2 ≤
          (K p.1 p.2 * f p.1 ^ 2 + K p.1 p.2 * f p.2 ^ 2) / 2
        have hK := postKickPopulationGaussianCovarianceKernel_nonneg r Theta p.1 p.2
        nlinarith [sq_nonneg (f p.1 - f p.2)]
      _ = ((∫ p, G₁ p ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure)) +
          (∫ p, G₂ p ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure))) / 2 := by
        rw [integral_div, integral_add hG₁ hG₂]
      _ ≤ C * ‖f‖ ^ 2 := by linarith
  have hpositive := inner_postKickPopulationGaussianCovarianceOperator_nonneg hr Theta f
  change |inner ℝ (postKickPopulationGaussianCovarianceOperator hr Theta f) f /
    ‖f‖ ^ 2| ≤ C
  rw [abs_of_nonneg (div_nonneg hpositive (sq_nonneg _))]
  exact (div_le_iff₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hfzero))).2 hquadratic

/-- On an environment shell, comparison with the localized population
operator transfers the Schur estimate to the literal frozen-reference
finite-source covariance.  The sole remaining term is the empirical operator
comparison error. -/
theorem norm_finiteSourceFeatureCovariance_strictReferenceCandidate_le_localizedSchur_add
    {n r : ℕ} (hr : r ≠ 0) (target : RealTrigPolynomial)
    (expansion : ℝ) {lower empiricalError : ℝ} (hlower : 0 < lower)
    {environmentShell : Set
      (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n)}
    (hlowerChord : ∀ (e : NonAmplitudeEnvironment n r)
      (high : InitialAmplitudeEuclideanSpace n), (e, high) ∈ environmentShell →
      initializationPostFirstKickStrictFrozenHighSample e high ∈
        initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
          n r target expansion lower)
    (hcomparison : ∀ (e : NonAmplitudeEnvironment n r)
      (high : InitialAmplitudeEuclideanSpace n), (e, high) ∈ environmentShell →
      ‖finiteSourceFeatureCovariance
          (initializationPostFirstKickStrictReferenceCandidateFeatureMap target
            (etaKick n r expansion) e high) -
        postKickPopulationGaussianCovarianceOperator hr
          (initializationPostFirstKickHiddenCurveContinuousMap target expansion
            (initializationPostFirstKickStrictFrozenHighSample e high))‖ ≤
        empiricalError) :
    ∀ (e : NonAmplitudeEnvironment n r) (high : InitialAmplitudeEuclideanSpace n),
      (e, high) ∈ environmentShell →
      ‖finiteSourceFeatureCovariance
        (initializationPostFirstKickStrictReferenceCandidateFeatureMap target
          (etaKick n r expansion) e high)‖ ≤
        postKickPopulationGaussianLocalizedSchurBound r lower + empiricalError := by
  intro e high heh
  let T := finiteSourceFeatureCovariance
    (initializationPostFirstKickStrictReferenceCandidateFeatureMap target
      (etaKick n r expansion) e high)
  let P := postKickPopulationGaussianCovarianceOperator hr
    (initializationPostFirstKickHiddenCurveContinuousMap target expansion
      (initializationPostFirstKickStrictFrozenHighSample e high))
  have hP : ‖P‖ ≤ postKickPopulationGaussianLocalizedSchurBound r lower := by
    exact norm_postKickPopulationGaussianCovarianceOperator_le_localizedSchur
      hr hlower (hlowerChord e high heh)
  have hTP : ‖T - P‖ ≤ empiricalError := hcomparison e high heh
  calc
    ‖T‖ = ‖(T - P) + P‖ := by rw [sub_add_cancel]
    _ ≤ ‖T - P‖ + ‖P‖ := norm_add_le _ _
    _ ≤ empiricalError + postKickPopulationGaussianLocalizedSchurBound r lower :=
      add_le_add hTP hP
    _ = postKickPopulationGaussianLocalizedSchurBound r lower + empiricalError := by ring

end

end MMNNTrain
