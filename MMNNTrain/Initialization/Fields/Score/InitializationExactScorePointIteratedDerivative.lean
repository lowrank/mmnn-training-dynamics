import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedChordScore
import MMNNTrain.Model.Operators.InnerKernelRegularity
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Arbitrary point-derivative sections of the exact first-kick score

The finite inner kernel has unit-bounded derivatives of every positive order
on the unit-frequency event. This module transfers those derivatives through
the exact score integral, reusing the dominated-differentiation helper from the
compactified chord score module. It supplies the point-chart derivative part
of the order-eight analytic envelope without restating trigonometric
derivative calculations.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The order-`q` derivative section of the initialized inner kernel. -/
def initialKickKernelIteratedDerivative {n r : ℕ} (fixed : FixedParameters n r)
    (q : ℕ) (x z : ℝ) : ℝ :=
  iteratedDeriv q (fun u ↦ innerKernel fixed u z) x

/-- At positive order, the iterated derivative is the normalized finite sum
of the corresponding differentiated sine features. -/
theorem initialKickKernelIteratedDerivative_eq_sum
    {n r : ℕ} (fixed : FixedParameters n r) {q : ℕ} (hq : 0 < q)
    (x z : ℝ) :
    initialKickKernelIteratedDerivative fixed q x z =
      (1 / (n : ℝ)) * ∑ j,
        innerFeatureDerivativeJet fixed j q x * innerFeature fixed j z := by
  have hterms : ∀ j ∈ Finset.univ,
      ContDiffAt ℝ q
        (fun t : ℝ ↦ innerFeature fixed j t * innerFeature fixed j z) x := by
    intro j hj
    change ContDiffAt ℝ q (fun t : ℝ ↦
      Real.sin (fixed.innerFrequency j * t + fixed.innerPhase j) *
        innerFeature fixed j z) x
    fun_prop
  have hformula :
      iteratedDeriv q (fun t ↦ innerKernel fixed t z) x =
        (1 / (n : ℝ)) * ∑ j,
          iteratedDeriv q (innerFeature fixed j) x * innerFeature fixed j z := by
    change iteratedDeriv q (fun t ↦ (1 / (n : ℝ)) *
      (1 + ∑ j, innerFeature fixed j t * innerFeature fixed j z)) x = _
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_const_add hq]
    rw [iteratedDeriv_fun_sum hterms]
    simp only [iteratedDeriv_mul_const_field]
  rw [initialKickKernelIteratedDerivative, hformula]
  simp_rw [iteratedDeriv_innerFeature_eq_derivativeJet]

/-- The arbitrary-order derivative section is jointly continuous in its
chart parameter and source variable. -/
theorem continuous_initialKickKernelIteratedDerivative_joint
    {n r : ℕ} (fixed : FixedParameters n r) (q : ℕ) :
    Continuous (fun p : ℝ × ℝ ↦
      initialKickKernelIteratedDerivative fixed q p.1 p.2) := by
  by_cases hq : q = 0
  · subst q
    simpa [initialKickKernelIteratedDerivative] using continuous_innerKernel_joint fixed
  · have hqpos : 0 < q := Nat.pos_of_ne_zero hq
    have hEq : (fun p : ℝ × ℝ ↦
        initialKickKernelIteratedDerivative fixed q p.1 p.2) =
        fun p ↦ (1 / (n : ℝ)) * ∑ j,
          innerFeatureDerivativeJet fixed j q p.1 * innerFeature fixed j p.2 := by
      funext p
      exact initialKickKernelIteratedDerivative_eq_sum fixed hqpos p.1 p.2
    rw [hEq]
    apply continuous_const.mul
    apply continuous_finsetSum Finset.univ
    intro j hj
    have hsin : Continuous (fun p : ℝ × ℝ ↦
        iteratedDeriv q Real.sin
          (fixed.innerFrequency j * p.1 + fixed.innerPhase j)) :=
      (Real.differentiable_iteratedDeriv_sin q).continuous.comp
        ((continuous_const.mul continuous_fst).add continuous_const)
    exact (continuous_const.mul hsin).mul
      ((continuous_innerFeature fixed j).comp continuous_snd)

/-- Positive-order kernel derivative sections retain the unit bound under
unit-frequency support. -/
theorem abs_initialKickKernelIteratedDerivative_le_one
    {n r : ℕ} (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1) {q : ℕ} (hq : 0 < q)
    (x z : ℝ) :
    |initialKickKernelIteratedDerivative fixed q x z| ≤ 1 := by
  exact abs_iteratedDeriv_innerKernel_le_one_of_unitFrequency
    fixed hn hfrequency q hq x z

/-- The undifferentiated normalized kernel has the dimension-free bound two. -/
theorem abs_initialKickKernelIteratedDerivative_zero_le_two
    {n r : ℕ} (fixed : FixedParameters n r) (hn : 0 < n) (x z : ℝ) :
    |initialKickKernelIteratedDerivative fixed 0 x z| ≤ 2 := by
  simpa [initialKickKernelIteratedDerivative] using abs_innerKernel_le_two fixed hn x z

private theorem hasDerivAt_initialKickKernelIteratedDerivative
    {n r : ℕ} (fixed : FixedParameters n r) (q : ℕ) (x z : ℝ) :
    HasDerivAt
      (fun u ↦ initialKickKernelIteratedDerivative fixed q u z)
      (initialKickKernelIteratedDerivative fixed (q + 1) x z) x := by
  have hcont : ContDiff ℝ (q + 1) (fun u : ℝ ↦ innerKernel fixed u z) := by
    unfold innerKernel innerKernelNumerator innerFeature
    fun_prop
  have hdiff : DifferentiableAt ℝ
      (fun u ↦ initialKickKernelIteratedDerivative fixed q u z) x := by
    change DifferentiableAt ℝ (iteratedDeriv q (fun u ↦ innerKernel fixed u z)) x
    exact (hcont.differentiable_iteratedDeriv' q).differentiableAt
  have hsucc : initialKickKernelIteratedDerivative fixed (q + 1) x z =
      deriv (fun u ↦ initialKickKernelIteratedDerivative fixed q u z) x := by
    change iteratedDeriv (q + 1) (fun u ↦ innerKernel fixed u z) x =
      deriv (iteratedDeriv q (fun u ↦ innerKernel fixed u z)) x
    rw [iteratedDeriv_succ]
  rw [hsucc]
  exact hdiff.hasDerivAt

private theorem continuous_initialKickKernelIteratedDerivative_right
    {n r : ℕ} (fixed : FixedParameters n r) (q : ℕ) (x : ℝ) :
    Continuous (fun z ↦ initialKickKernelIteratedDerivative fixed q x z) := by
  by_cases hq : q = 0
  · subst q
    simpa [initialKickKernelIteratedDerivative] using continuous_innerKernel_right fixed x
  · have hqpos : 0 < q := Nat.pos_of_ne_zero hq
    have hEq : (fun z ↦ initialKickKernelIteratedDerivative fixed q x z) =
        fun z ↦ (1 / (n : ℝ)) * ∑ j,
          innerFeatureDerivativeJet fixed j q x * innerFeature fixed j z := by
      funext z
      exact initialKickKernelIteratedDerivative_eq_sum fixed hqpos x z
    rw [hEq]
    apply continuous_const.mul
    apply continuous_finsetSum Finset.univ
    intro j hj
    change Continuous (fun z : ℝ ↦ fixed.innerFrequency j ^ q *
      iteratedDeriv q Real.sin (fixed.innerFrequency j * x + fixed.innerPhase j) *
      innerFeature fixed j z)
    exact (continuous_const.mul continuous_const).mul (continuous_innerFeature fixed j)

private theorem continuous_initialOuterFeatureFromEnvironment_pointChart
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (k : Fin n) :
    Continuous (fun x ↦ initialOuterFeatureFromEnvironment e k x) := by
  have hEq : (fun x ↦ initialOuterFeatureFromEnvironment e k x) =
      outerFeature (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 k := by
    funext x
    rw [← initialOuterFeatureFromEnvironment_nonAmplitudeEnvironmentTuple
      (nonAmplitudeEnvironmentLift n r e) k x,
      nonAmplitudeEnvironmentTuple_nonAmplitudeEnvironmentLift]
  rw [hEq]
  exact continuous_outerFeature _ _ k

private theorem continuous_initialKickScoreWeight_pointChart
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (a : Fin n → ℝ) (htarget : Continuous target) (i : Fin r) :
    Continuous (fun z ↦
      (initialResidualOffset e target z + initialOutputAmplitudeLinearMap e z a) *
        initialHiddenResponseLinearMap e i z a) := by
  have hAmplitude : Continuous (fun x ↦ initialOutputAmplitudeLinearMap e x a) := by
    unfold initialOutputAmplitudeLinearMap
    change Continuous (fun x ↦ ∑ k,
      a k * initialOuterFeatureFromEnvironment e k x)
    apply continuous_finsetSum Finset.univ
    intro k _
    exact continuous_const.mul (continuous_initialOuterFeatureFromEnvironment_pointChart e k)
  have hPhase (k : Fin n) : Continuous (initialOuterPhaseFromEnvironment e k) := by
    have hEq : (fun x ↦ initialOuterPhaseFromEnvironment e k x) =
        outerPhase (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
          (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 k := by
      funext x
      rw [← initialOuterPhaseFromEnvironment_nonAmplitudeEnvironmentTuple
        (nonAmplitudeEnvironmentLift n r e) k x,
        nonAmplitudeEnvironmentTuple_nonAmplitudeEnvironmentLift]
    change Continuous (fun x ↦ initialOuterPhaseFromEnvironment e k x)
    rw [hEq]
    exact continuous_outerPhase _ _ k
  have hResponse : Continuous (fun x ↦ initialHiddenResponseLinearMap e i x a) := by
    unfold initialHiddenResponseLinearMap
    change Continuous (fun x ↦ ∑ k,
      a k * Real.cos (initialOuterPhaseFromEnvironment e k x) *
        initialOuterWeightFromEnvironment e k i)
    apply continuous_finsetSum Finset.univ
    intro k _
    exact (continuous_const.mul (Real.continuous_cos.comp (hPhase k))).mul
      continuous_const
  exact ((continuous_const.sub htarget).add hAmplitude).mul hResponse

private def initialKickScoreWeightPointChart {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (a : Fin n → ℝ) (i : Fin r) (z : ℝ) : ℝ :=
  (initialResidualOffset e target z + initialOutputAmplitudeLinearMap e z a) *
    initialHiddenResponseLinearMap e i z a

private theorem hasDerivAt_initialHiddenKickScore_of_boundedPointTestDerivative
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (a : Fin n → ℝ) (htarget : Continuous target) (i : Fin r)
    (v v' : ℝ → ℝ → ℝ)
    (hv : ∀ u, Continuous (v u)) (hv' : ∀ u, Continuous (v' u))
    (hderiv : ∀ u z, HasDerivAt (fun q ↦ v q z) (v' u z) u)
    (hbound : ∀ u z, |v' u z| ≤ 1) (x : ℝ) :
    HasDerivAt
      (fun u ↦ initialHiddenKickScore e target a (v u) i)
      (initialHiddenKickScore e target a (v' x) i) x := by
  let W := initialKickScoreWeightPointChart e target a i
  let F : ℝ → ℝ → ℝ := fun u z ↦ W z * v u z
  let F' : ℝ → ℝ → ℝ := fun u z ↦ W z * v' u z
  let bound : ℝ → ℝ := fun z ↦ |W z|
  have hW : Continuous W := continuous_initialKickScoreWeight_pointChart e target a htarget i
  have hFcont (u : ℝ) : Continuous (F u) := hW.mul (hv u)
  have hFmeas : ∀ᶠ u in nhds x, AEStronglyMeasurable (F u) normalizedIntervalMeasure :=
    Filter.Eventually.of_forall fun u ↦ (hFcont u).aestronglyMeasurable
  have hFint : Integrable (F x) normalizedIntervalMeasure := by
    rw [normalizedIntervalMeasure]
    exact (hFcont x).integrableOn_Icc.smul_measure (by norm_num)
  have hF'meas : AEStronglyMeasurable (F' x) normalizedIntervalMeasure :=
    (hW.mul (hv' x)).aestronglyMeasurable
  have hF'bound : ∀ᵐ z ∂normalizedIntervalMeasure,
      ∀ u ∈ (Set.univ : Set ℝ), ‖F' u z‖ ≤ bound z := by
    filter_upwards with z
    intro u _
    dsimp only [F', bound]
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hbound u z)
  have hboundInt : Integrable bound normalizedIntervalMeasure := by
    rw [normalizedIntervalMeasure]
    exact hW.abs.integrableOn_Icc.smul_measure (by norm_num)
  have hF'deriv : ∀ᵐ z ∂normalizedIntervalMeasure,
      ∀ u ∈ (Set.univ : Set ℝ), HasDerivAt (F · z) (F' u z) u :=
    Filter.Eventually.of_forall fun z u _ ↦ by
      simpa only [F, F', Function.comp_apply] using (hderiv u z).const_mul (W z)
  have hInt := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := normalizedIntervalMeasure) (x₀ := x) (s := Set.univ)
    (F := F) (F' := F') (bound := bound) (by simp)
    hFmeas hFint hF'meas hF'bound hboundInt hF'deriv).2
  have hscore (u : ℝ) :
      initialHiddenKickScore e target a (v u) i =
        ∫ z, F u z ∂normalizedIntervalMeasure := by
    unfold initialHiddenKickScore
    apply integral_congr_ae
    filter_upwards with z
    simp [F, W, initialKickScoreWeightPointChart]
  have hscore' :
      initialHiddenKickScore e target a (v' x) i =
        ∫ z, F' x z ∂normalizedIntervalMeasure := by
    unfold initialHiddenKickScore
    apply integral_congr_ae
    filter_upwards with z
    simp [F', W, initialKickScoreWeightPointChart]
  simpa only [hscore, hscore'] using hInt

/-- The `q`-th derivative of the exact point score, expressed by the score
functional applied to the `q`-th derivative section of the inner kernel. -/
def initialHiddenKickPointScoreIteratedDerivative {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ) (a : Fin n → ℝ)
    (fixed : FixedParameters n r) (i : Fin r) (q : ℕ) (x : ℝ) : ℝ :=
  initialHiddenKickScore e target a
    (fun z ↦ initialKickKernelIteratedDerivative fixed q x z) i

/-- Dominated differentiation passes one more point derivative through the
exact score integral. -/
theorem hasDerivAt_initialHiddenKickPointScoreIteratedDerivative
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (a : Fin n → ℝ) (fixed : FixedParameters n r) (i : Fin r)
    (htarget : Continuous target) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (q : ℕ) (x : ℝ) :
    HasDerivAt
      (fun u ↦ initialHiddenKickPointScoreIteratedDerivative
        e target a fixed i q u)
      (initialHiddenKickPointScoreIteratedDerivative
        e target a fixed i (q + 1) x) x := by
  apply hasDerivAt_initialHiddenKickScore_of_boundedPointTestDerivative
    e target a htarget i
    (fun u z ↦ initialKickKernelIteratedDerivative fixed q u z)
    (fun u z ↦ initialKickKernelIteratedDerivative fixed (q + 1) u z)
    (fun u ↦ continuous_initialKickKernelIteratedDerivative_right fixed q u)
    (fun u ↦ continuous_initialKickKernelIteratedDerivative_right fixed (q + 1) u)
    (fun u z ↦ hasDerivAt_initialKickKernelIteratedDerivative fixed q u z)
    (fun u z ↦ abs_initialKickKernelIteratedDerivative_le_one fixed hn
      hfrequency (Nat.succ_pos q) u z)
    x

/-- Every iterated derivative of the point score is continuous, since the
next score derivative exists at every chart point. -/
theorem continuous_initialHiddenKickPointScoreIteratedDerivative
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (a : Fin n → ℝ) (fixed : FixedParameters n r) (i : Fin r)
    (htarget : Continuous target) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1) (q : ℕ) :
    Continuous (fun x ↦
      initialHiddenKickPointScoreIteratedDerivative e target a fixed i q x) := by
  rw [continuous_iff_continuousAt]
  intro x
  exact (hasDerivAt_initialHiddenKickPointScoreIteratedDerivative
    e target a fixed i htarget hn hfrequency q x).continuousAt

/-- Mathlib's iterated derivatives of the exact point score agree with the
literal score against the corresponding kernel derivative section. -/
theorem iteratedDeriv_initialHiddenKickPointScore_eq_iteratedScore
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (a : Fin n → ℝ) (fixed : FixedParameters n r) (i : Fin r)
    (htarget : Continuous target) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1) (q : ℕ) :
    iteratedDeriv q (fun x ↦ initialHiddenKickPointScore e target a fixed x i) =
      initialHiddenKickPointScoreIteratedDerivative e target a fixed i q := by
  induction q with
  | zero =>
      funext x
      simp [initialHiddenKickPointScoreIteratedDerivative,
        initialKickKernelIteratedDerivative, initialHiddenKickPointScore]
  | succ q ih =>
      rw [iteratedDeriv_succ, ih]
      funext x
      exact (hasDerivAt_initialHiddenKickPointScoreIteratedDerivative
        e target a fixed i htarget hn hfrequency q x).deriv

end

end MMNNTrain
