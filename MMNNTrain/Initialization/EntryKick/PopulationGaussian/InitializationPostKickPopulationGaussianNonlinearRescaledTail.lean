import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianRescaledTailBound
import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianCovarianceShellLocalization
import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianParametrixCandidateBounds
import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianHardCutoffAction
import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianTangentReferenceTailIntegral

/-!
# Literal nonlinear rescaled population tails

The uniform chord lower event dominates the doubled nonlinear covariance
kernel by a scalar Gaussian in the rescaled variable.  A hard cutoff outside
the physical source interval turns the remaining affine parametrix factor
into a globally bounded profile, allowing the reusable rescaled-tail theorem
to control both boundary tails at once.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped Interval

noncomputable section

/-- The two literal nonlinear rescaled boundary tails have an explicit
Gaussian bound on a lower/upper tangent shell. -/
theorem abs_initializationPostFirstKick_nonlinearRescaledAffineProfile_tails_le
    {n r : ℕ} (hr : r ≠ 0) (target : RealTrigPolynomial)
    (expansion : ℝ) {lower upper scale U x a b : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale)
    (hU : 0 ≤ U) {z : InitializationCoordinate n r → ℝ}
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper)
    (hx : x ∈ Icc (-1 : ℝ) 1)
    (hleft : U / scale ≤ x + 1) (hright : U / scale ≤ 1 - x) :
    let Theta : ℝ → Fin r → ℝ :=
      hiddenCurve (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1
            (decodeInitialization z).2 target.eval)
          (etaKick n r expansion))
    let tangent : ℝ → EuclideanSpace ℝ (Fin r) :=
      initializationPostFirstKickTangentVector target expansion z
    |(∫ u in scale * (-1 - x)..(-U),
          (2 * postKickPopulationGaussianCovarianceKernel r Theta x
            (x + u / scale)) *
          postKickPopulationGaussianParametrixProfile scale tangent
            (fun y ↦ a + b * target.eval y) (x + u / scale)) +
        ∫ u in U..scale * (1 - x),
          (2 * postKickPopulationGaussianCovarianceKernel r Theta x
            (x + u / scale)) *
          postKickPopulationGaussianParametrixProfile scale tangent
            (fun y ↦ a + b * target.eval y) (x + u / scale)| ≤
      (4 * upper * (|a| + |b| * target.coefficientSum) /
          (Real.sqrt (6 * Real.pi * (r : ℝ)) * scale)) *
        (Real.exp (-((lower / (6 * (r : ℝ) * scale ^ 2)) / 2) * U ^ 2) *
          Real.sqrt (Real.pi /
            ((lower / (6 * (r : ℝ) * scale ^ 2)) / 2))) := by
  dsimp only
  let Theta : ℝ → Fin r → ℝ :=
    hiddenCurve (decodeInitialization z).1
      (simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1
          (decodeInitialization z).2 target.eval)
        (etaKick n r expansion))
  let tangent : ℝ → EuclideanSpace ℝ (Fin r) :=
    initializationPostFirstKickTangentVector target expansion z
  let L := scale * (-1 - x)
  let R := scale * (1 - x)
  let a0 := lower / (6 * (r : ℝ) * scale ^ 2)
  let g : ℝ → ℝ := fun u ↦ Real.exp (-a0 * u ^ 2)
  let profile : ℝ → ℝ := fun u ↦
    postKickPopulationGaussianParametrixProfile scale tangent
      (fun y ↦ a + b * target.eval y) (x + u / scale)
  let K : ℝ → ℝ := fun u ↦
    2 * postKickPopulationGaussianCovarianceKernel r Theta x (x + u / scale)
  let P := 4 * upper * (|a| + |b| * target.coefficientSum) /
    (Real.sqrt (6 * Real.pi * (r : ℝ)) * scale)
  let q : ℝ → ℝ := fun u ↦
    if x + u / scale ∈ Icc (-1 : ℝ) 1 then (K u / g u) * profile u else 0
  have hrPos : 0 < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
  have ha0 : 0 < a0 := by
    dsimp only [a0]
    exact div_pos hlower (by positivity)
  have hP : 0 ≤ P := by
    dsimp only [P]
    exact div_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) hupper)
        (add_nonneg (abs_nonneg a)
          (mul_nonneg (abs_nonneg b) target.coefficientSum_nonneg)))
      (mul_nonneg (Real.sqrt_nonneg _) hscale.le)
  have hwindow := Icc_neg_subset_postKick_rescaledSourceInterval
    x scale U hscale hU hx hleft hright
  have hL : L ≤ -U := (hwindow ⟨le_rfl, neg_le_self hU⟩).1
  have hR : U ≤ R := (hwindow ⟨neg_le_self hU, le_rfl⟩).2
  have hy_of_bounds {u : ℝ} (hLu : L ≤ u) (huR : u ≤ R) :
      x + u / scale ∈ Icc (-1 : ℝ) 1 := by
    dsimp only [L, R] at hLu huR
    constructor
    · have hquotient : -1 - x ≤ u / scale :=
        (le_div_iff₀ hscale).2 (by simpa [mul_comm] using hLu)
      linarith
    · have hquotient : u / scale ≤ 1 - x :=
        (div_le_iff₀ hscale).2 (by simpa [mul_comm] using huR)
      linarith
  have hK_le {u : ℝ} (hy : x + u / scale ∈ Icc (-1 : ℝ) 1) :
      K u ≤ g u := by
    have hk := postKickPopulationGaussianCovarianceKernel_le_of_mem_uniformChordLower
      hr hlower.le hzLower hx hy
    dsimp only [K, g, a0, Theta]
    calc
      2 * postKickPopulationGaussianCovarianceKernel r
          (hiddenCurve (decodeInitialization z).1
            (simultaneousStep (decodeInitialization z).2
              (populationGradient (decodeInitialization z).1
                (decodeInitialization z).2 target.eval)
              (etaKick n r expansion))) x (x + u / scale) ≤
          2 * (Real.exp (-(lower * (x - (x + u / scale)) ^ 2 /
            (6 * (r : ℝ)))) / 2) := by gcongr
      _ = Real.exp (-(lower / (6 * (r : ℝ) * scale ^ 2)) * u ^ 2) := by
        field_simp [hscale.ne']
        all_goals ring_nf
  have hprofile {u : ℝ} (hy : x + u / scale ∈ Icc (-1 : ℝ) 1) :
      |profile u| ≤ P := by
    dsimp only [profile, P, tangent]
    exact abs_initializationPostFirstKick_affineTargetParametrixProfile_le
      hr target expansion hlower hupper hscale hzLower hzUpper hy
  have hq : ∀ u, |q u| ≤ P := by
    intro u
    dsimp only [q]
    split_ifs with hy
    · have hgpos : 0 < g u := by
        dsimp only [g]
        positivity
      have hKnonneg : 0 ≤ K u := by
        dsimp only [K]
        exact mul_nonneg (by norm_num)
          (postKickPopulationGaussianCovarianceKernel_nonneg r Theta x (x + u / scale))
      rw [abs_mul, abs_of_nonneg (div_nonneg hKnonneg hgpos.le)]
      calc
        K u / g u * |profile u| ≤ 1 * |profile u| := by
          gcongr
          exact (div_le_one hgpos).mpr (hK_le hy)
        _ ≤ P := by simpa using hprofile hy
    · simpa only [abs_zero] using hP
  have hfactor {u : ℝ} (hy : x + u / scale ∈ Icc (-1 : ℝ) 1) :
      g u * q u = K u * profile u := by
    have hg0 : g u ≠ 0 := by
      dsimp only [g]
      positivity
    dsimp only [q]
    rw [ite_eq_left hy]
    field_simp [hg0]
  have hleftEq :
      (∫ u in L..(-U), K u * profile u) = ∫ u in L..(-U), g u * q u := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hL] at hu
    exact (hfactor (hy_of_bounds hu.1
      (hu.2.trans ((neg_le_self hU).trans hR)))).symm
  have hrightEq :
      (∫ u in U..R, K u * profile u) = ∫ u in U..R, g u * q u := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hR] at hu
    exact (hfactor (hy_of_bounds
      (hL.trans ((neg_le_self hU).trans hu.1)) hu.2)).symm
  have htail := abs_postKick_rescaledGaussianProfile_tails_le_explicit
    a0 U P x scale q ha0 hU hP hscale hx hleft hright hq
  rw [hleftEq, hrightEq]
  simpa only [L, R, g, a0, K, profile, P] using htail

/-- The same nonlinear rescaled tail bound holds for the literal hard-cutoff
profile, with no loss in the explicit constant. -/
theorem abs_initializationPostFirstKick_nonlinearRescaledAffineHardCutoffProfile_tails_le
    {n r : ℕ} (hr : r ≠ 0) (target : RealTrigPolynomial)
    (expansion : ℝ) {d lower upper scale U x a b : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale)
    (hU : 0 ≤ U) {z : InitializationCoordinate n r → ℝ}
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper)
    (hx : x ∈ Icc (-1 : ℝ) 1)
    (hleft : U / scale ≤ x + 1) (hright : U / scale ≤ 1 - x) :
    let Theta : ℝ → Fin r → ℝ :=
      hiddenCurve (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1
            (decodeInitialization z).2 target.eval)
          (etaKick n r expansion))
    let tangent : ℝ → EuclideanSpace ℝ (Fin r) :=
      initializationPostFirstKickTangentVector target expansion z
    |(∫ u in scale * (-1 - x)..(-U),
          (2 * postKickPopulationGaussianCovarianceKernel r Theta x
            (x + u / scale)) *
          postKickPopulationGaussianHardCutoffProfile d scale tangent
            (fun y ↦ a + b * target.eval y) (x + u / scale)) +
        ∫ u in U..scale * (1 - x),
          (2 * postKickPopulationGaussianCovarianceKernel r Theta x
            (x + u / scale)) *
          postKickPopulationGaussianHardCutoffProfile d scale tangent
            (fun y ↦ a + b * target.eval y) (x + u / scale)| ≤
      (4 * upper * (|a| + |b| * target.coefficientSum) /
          (Real.sqrt (6 * Real.pi * (r : ℝ)) * scale)) *
        (Real.exp (-((lower / (6 * (r : ℝ) * scale ^ 2)) / 2) * U ^ 2) *
          Real.sqrt (Real.pi /
            ((lower / (6 * (r : ℝ) * scale ^ 2)) / 2))) := by
  dsimp only
  let Theta : ℝ → Fin r → ℝ :=
    hiddenCurve (decodeInitialization z).1
      (simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1
          (decodeInitialization z).2 target.eval)
        (etaKick n r expansion))
  let tangent : ℝ → EuclideanSpace ℝ (Fin r) :=
    initializationPostFirstKickTangentVector target expansion z
  let L := scale * (-1 - x)
  let R := scale * (1 - x)
  let a0 := lower / (6 * (r : ℝ) * scale ^ 2)
  let g : ℝ → ℝ := fun u ↦ Real.exp (-a0 * u ^ 2)
  let profile : ℝ → ℝ := fun u ↦
    postKickPopulationGaussianHardCutoffProfile d scale tangent
      (fun y ↦ a + b * target.eval y) (x + u / scale)
  let K : ℝ → ℝ := fun u ↦
    2 * postKickPopulationGaussianCovarianceKernel r Theta x (x + u / scale)
  let P := 4 * upper * (|a| + |b| * target.coefficientSum) /
    (Real.sqrt (6 * Real.pi * (r : ℝ)) * scale)
  let q : ℝ → ℝ := fun u ↦
    if x + u / scale ∈ Icc (-1 : ℝ) 1 then (K u / g u) * profile u else 0
  have ha0 : 0 < a0 := by
    dsimp only [a0]
    exact div_pos hlower (by positivity)
  have hP : 0 ≤ P := by
    dsimp only [P]
    exact div_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) hupper)
        (add_nonneg (abs_nonneg a)
          (mul_nonneg (abs_nonneg b) target.coefficientSum_nonneg)))
      (mul_nonneg (Real.sqrt_nonneg _) hscale.le)
  have hwindow := Icc_neg_subset_postKick_rescaledSourceInterval
    x scale U hscale hU hx hleft hright
  have hL : L ≤ -U := (hwindow ⟨le_rfl, neg_le_self hU⟩).1
  have hR : U ≤ R := (hwindow ⟨neg_le_self hU, le_rfl⟩).2
  have hy_of_bounds {u : ℝ} (hLu : L ≤ u) (huR : u ≤ R) :
      x + u / scale ∈ Icc (-1 : ℝ) 1 := by
    dsimp only [L, R] at hLu huR
    constructor
    · have hquotient : -1 - x ≤ u / scale :=
        (le_div_iff₀ hscale).2 (by simpa [mul_comm] using hLu)
      linarith
    · have hquotient : u / scale ≤ 1 - x :=
        (div_le_iff₀ hscale).2 (by simpa [mul_comm] using huR)
      linarith
  have hK_le {u : ℝ} (hy : x + u / scale ∈ Icc (-1 : ℝ) 1) :
      K u ≤ g u := by
    have hk := postKickPopulationGaussianCovarianceKernel_le_of_mem_uniformChordLower
      hr hlower.le hzLower hx hy
    dsimp only [K, g, a0, Theta]
    calc
      2 * postKickPopulationGaussianCovarianceKernel r
          (hiddenCurve (decodeInitialization z).1
            (simultaneousStep (decodeInitialization z).2
              (populationGradient (decodeInitialization z).1
                (decodeInitialization z).2 target.eval)
              (etaKick n r expansion))) x (x + u / scale) ≤
          2 * (Real.exp (-(lower * (x - (x + u / scale)) ^ 2 /
            (6 * (r : ℝ)))) / 2) := by gcongr
      _ = Real.exp (-(lower / (6 * (r : ℝ) * scale ^ 2)) * u ^ 2) := by
        field_simp [hscale.ne']
        all_goals ring_nf
  have hprofile {u : ℝ} (hy : x + u / scale ∈ Icc (-1 : ℝ) 1) :
      |profile u| ≤ P := by
    dsimp only [profile, postKickPopulationGaussianHardCutoffProfile, P, tangent]
    rw [abs_mul]
    calc
      |postKickPopulationGaussianHardCutoff d (x + u / scale)| *
          |postKickPopulationGaussianParametrixProfile scale
            (initializationPostFirstKickTangentVector target expansion z)
            (fun y ↦ a + b * target.eval y) (x + u / scale)| ≤
          1 * (4 * upper * (|a| + |b| * target.coefficientSum) /
            (Real.sqrt (6 * Real.pi * (r : ℝ)) * scale)) := by
        gcongr
        · exact abs_postKickPopulationGaussianHardCutoff_le_one _ _
        · exact abs_initializationPostFirstKick_affineTargetParametrixProfile_le
            hr target expansion hlower hupper hscale hzLower hzUpper hy
      _ = _ := one_mul _
  have hq : ∀ u, |q u| ≤ P := by
    intro u
    dsimp only [q]
    split_ifs with hy
    · have hgpos : 0 < g u := by
        dsimp only [g]
        positivity
      have hKnonneg : 0 ≤ K u := by
        dsimp only [K]
        exact mul_nonneg (by norm_num)
          (postKickPopulationGaussianCovarianceKernel_nonneg r Theta x (x + u / scale))
      rw [abs_mul, abs_of_nonneg (div_nonneg hKnonneg hgpos.le)]
      calc
        K u / g u * |profile u| ≤ 1 * |profile u| := by
          gcongr
          exact (div_le_one hgpos).mpr (hK_le hy)
        _ ≤ P := by simpa using hprofile hy
    · simpa only [abs_zero] using hP
  have hfactor {u : ℝ} (hy : x + u / scale ∈ Icc (-1 : ℝ) 1) :
      g u * q u = K u * profile u := by
    have hg0 : g u ≠ 0 := by
      dsimp only [g]
      positivity
    dsimp only [q]
    rw [ite_eq_left hy]
    field_simp [hg0]
  have hleftEq :
      (∫ u in L..(-U), K u * profile u) = ∫ u in L..(-U), g u * q u := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hL] at hu
    exact (hfactor (hy_of_bounds hu.1
      (hu.2.trans ((neg_le_self hU).trans hR)))).symm
  have hrightEq :
      (∫ u in U..R, K u * profile u) = ∫ u in U..R, g u * q u := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hR] at hu
    exact (hfactor (hy_of_bounds
      (hL.trans ((neg_le_self hU).trans hu.1)) hu.2)).symm
  have htail := abs_postKick_rescaledGaussianProfile_tails_le_explicit
    a0 U P x scale q ha0 hU hP hscale hx hleft hright hq
  rw [hleftEq, hrightEq]
  simpa only [L, R, g, a0, K, profile, P] using htail

/-- The tangent-reference tail is uniformly controlled by the same lower-shell
Gaussian used for the nonlinear tail.  The comparison is made before
integration, avoiding monotonicity calculations for the closed-form bound. -/
theorem abs_integral_initializationPostFirstKick_tangentGaussian_mul_affineProfile_tail_le_uniform
    {n r : ℕ} (hr : r ≠ 0) (target : RealTrigPolynomial)
    (expansion : ℝ) {lower upper scale U x a b : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale)
    (hU : 0 ≤ U) {z : InitializationCoordinate n r → ℝ}
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper)
    (hx : x ∈ Icc (-1 : ℝ) 1) :
    |∫ u in gaussianTwoSidedTailSet U,
        postKickPopulationTangentGaussianKernel scale
            (initializationPostFirstKickTangentVector target expansion z x) u *
          postKickPopulationGaussianParametrixProfile scale
            (initializationPostFirstKickTangentVector target expansion z)
            (fun y ↦ a + b * target.eval y) x| ≤
      (4 * upper * (|a| + |b| * target.coefficientSum) /
          (Real.sqrt (6 * Real.pi * (r : ℝ)) * scale)) *
        (Real.exp (-((lower / (6 * (r : ℝ) * scale ^ 2)) / 2) * U ^ 2) *
          Real.sqrt (Real.pi /
            ((lower / (6 * (r : ℝ) * scale ^ 2)) / 2))) := by
  let tangent := initializationPostFirstKickTangentVector target expansion z
  let p0 := postKickPopulationGaussianParametrixProfile scale tangent
    (fun y ↦ a + b * target.eval y) x
  let aT := ‖tangent x‖ ^ 2 / (6 * (r : ℝ) * scale ^ 2)
  let a0 := lower / (6 * (r : ℝ) * scale ^ 2)
  let P := 4 * upper * (|a| + |b| * target.coefficientSum) /
    (Real.sqrt (6 * Real.pi * (r : ℝ)) * scale)
  have htangent : tangent x ≠ 0 :=
    initializationPostFirstKickTangentVector_ne_zero_of_mem_uniformChordLower
      hlower hzLower hx
  have haT : 0 < aT := by
    dsimp only [aT]
    exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr htangent)) (by positivity)
  have ha0 : 0 < a0 := by
    dsimp only [a0]
    exact div_pos hlower (by positivity)
  have hnorm :=
    norm_initializationPostFirstKickTangentVector_ge_of_mem_uniformChordLower
      hlower.le hzLower hx
  have hnormsq : lower ≤ ‖tangent x‖ ^ 2 := by
    have hsqrt : Real.sqrt lower ^ 2 = lower := Real.sq_sqrt hlower.le
    nlinarith [Real.sqrt_nonneg lower, norm_nonneg (tangent x)]
  have hcoeff : a0 ≤ aT := by
    dsimp only [a0, aT]
    gcongr
  have hgauss (u : ℝ) : Real.exp (-aT * u ^ 2) ≤ Real.exp (-a0 * u ^ 2) := by
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg u]
  have htail_nonneg : 0 ≤
      ∫ u in gaussianTwoSidedTailSet U, Real.exp (-aT * u ^ 2) :=
    integral_nonneg_of_ae (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
  have htail_le :
      (∫ u in gaussianTwoSidedTailSet U, Real.exp (-aT * u ^ 2)) ≤
        ∫ u in gaussianTwoSidedTailSet U, Real.exp (-a0 * u ^ 2) := by
    apply integral_mono_ae
    · exact (integrable_exp_neg_mul_sq haT).integrableOn
    · exact (integrable_exp_neg_mul_sq ha0).integrableOn
    · exact ae_of_all _ hgauss
  have hprofile : |p0| ≤ P := by
    dsimp only [p0, P, tangent]
    exact abs_initializationPostFirstKick_affineTargetParametrixProfile_le
      hr target expansion hlower hupper hscale hzLower hzUpper hx
  have hP : 0 ≤ P := hprofile.trans' (abs_nonneg p0)
  unfold postKickPopulationTangentGaussianKernel
  change |∫ u in gaussianTwoSidedTailSet U, Real.exp (-aT * u ^ 2) * p0| ≤ _
  rw [integral_mul_const, abs_mul, abs_of_nonneg htail_nonneg]
  calc
    (∫ u in gaussianTwoSidedTailSet U, Real.exp (-aT * u ^ 2)) * |p0| ≤
        (∫ u in gaussianTwoSidedTailSet U, Real.exp (-a0 * u ^ 2)) * |p0| := by
      gcongr
    _ ≤ (Real.exp (-(a0 / 2) * U ^ 2) *
          Real.sqrt (Real.pi / (a0 / 2))) * |p0| := by
      gcongr
      exact integral_gaussianTwoSidedTailSet_le ha0 hU
    _ ≤ (Real.exp (-(a0 / 2) * U ^ 2) *
          Real.sqrt (Real.pi / (a0 / 2))) * P := by
      gcongr
    _ = P * (Real.exp (-((lower / (6 * (r : ℝ) * scale ^ 2)) / 2) * U ^ 2) *
          Real.sqrt (Real.pi /
            ((lower / (6 * (r : ℝ) * scale ^ 2)) / 2))) := by
      dsimp only [a0, P]
      ring

end

end MMNNTrain
