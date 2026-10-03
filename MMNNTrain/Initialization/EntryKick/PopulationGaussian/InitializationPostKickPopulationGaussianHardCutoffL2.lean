import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianHardCutoffAction
import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianParametrixCandidateBounds
import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianParametrixCandidateMeasurability
import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianBoundaryLayer

/-!
# L2 bounds for the hard-cutoff population parametrix

The hard cutoff turns a source-interval bound for the concrete parametrix into
a global bound.  On the probability-normalized source interval this gives
`L²` membership for both the candidate and its literal population covariance
action.  The same bounds feed directly into the endpoint-layer ledger.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

private instance : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
  rw [normalizedIntervalMeasure_univ]
  norm_num⟩

/-- A source-interval bound for the uncut candidate becomes a global bound
after applying a hard cutoff of nonnegative depth. -/
theorem abs_postKickPopulationGaussianHardCutoffCandidate_le_of_source
    {r : ℕ} {d scale C : ℝ}
    {tangent : ℝ → EuclideanSpace ℝ (Fin r)} {v : ℝ → ℝ}
    (hd : 0 ≤ d) (hC : 0 ≤ C)
    (hcandidate : ∀ y ∈ Icc (-1 : ℝ) 1,
      |postKickPopulationGaussianParametrixCandidate scale tangent v y| ≤ C)
    (y : ℝ) :
    |postKickPopulationGaussianHardCutoffCandidate d scale tangent v y| ≤ C := by
  by_cases hy : y ∈ Icc (-1 + d) (1 - d)
  · unfold postKickPopulationGaussianHardCutoffCandidate
    rw [postKickPopulationGaussianHardCutoff_eq_one hy, one_mul]
    exact hcandidate y ⟨by linarith [hy.1], by linarith [hy.2]⟩
  · rw [postKickPopulationGaussianHardCutoffCandidate_eq_zero_of_not_mem hy,
      abs_zero]
    exact hC

/-- The literal hard-cutoff candidate belongs to normalized source `L²`. -/
theorem postKickPopulationGaussianHardCutoffCandidate_memLpTwo
    {r : ℕ} {d scale C : ℝ}
    {tangent : ℝ → EuclideanSpace ℝ (Fin r)} {v : ℝ → ℝ}
    (hd : 0 ≤ d) (hC : 0 ≤ C)
    (hmeas : Measurable
      (postKickPopulationGaussianParametrixCandidate scale tangent v))
    (hcandidate : ∀ y ∈ Icc (-1 : ℝ) 1,
      |postKickPopulationGaussianParametrixCandidate scale tangent v y| ≤ C) :
    MemLp (postKickPopulationGaussianHardCutoffCandidate d scale tangent v) 2
      normalizedIntervalMeasure := by
  apply MemLp.of_bound
    (measurable_postKickPopulationGaussianHardCutoffCandidate
      d scale tangent v hmeas).aestronglyMeasurable C
  filter_upwards with y
  rw [Real.norm_eq_abs]
  exact abs_postKickPopulationGaussianHardCutoffCandidate_le_of_source
    hd hC hcandidate y

/-- Endpoint-layer `L²` ledger for the hard-cutoff candidate. -/
theorem integral_sq_restrict_boundaryLayer_hardCutoffCandidate_le
    {r : ℕ} {d scale C : ℝ}
    {tangent : ℝ → EuclideanSpace ℝ (Fin r)} {v : ℝ → ℝ}
    (hd : 0 ≤ d) (hd2 : d ≤ 2) (hC : 0 ≤ C)
    (hmeas : Measurable
      (postKickPopulationGaussianParametrixCandidate scale tangent v))
    (hcandidate : ∀ y ∈ Icc (-1 : ℝ) 1,
      |postKickPopulationGaussianParametrixCandidate scale tangent v y| ≤ C) :
    ∫ y, postKickPopulationGaussianHardCutoffCandidate d scale tangent v y ^ 2
        ∂(normalizedIntervalMeasure.restrict (postKickPopulationBoundaryLayer d)) ≤
      C ^ 2 * d := by
  apply integral_sq_restrict_boundaryLayer_le hd hd2 hC
  · exact (measurable_postKickPopulationGaussianHardCutoffCandidate
      d scale tangent v hmeas).aestronglyMeasurable.restrict
  · filter_upwards with y
    exact abs_postKickPopulationGaussianHardCutoffCandidate_le_of_source
      hd hC hcandidate y

private theorem continuous_postKickPopulationGaussianCovarianceKernel_pair
    {r : ℕ} (Theta : C(ℝ, Fin r → ℝ)) :
    Continuous (fun p : ℝ × ℝ ↦
      postKickPopulationGaussianCovarianceKernel r Theta p.1 p.2) := by
  unfold postKickPopulationGaussianCovarianceKernel postKickHiddenCurveChordSq
  have hsum : Continuous (fun p : ℝ × ℝ ↦
      ∑ i, (Theta p.1 i - Theta p.2 i) ^ 2) := by
    apply continuous_finsetSum
    intro i _
    exact (((continuous_apply i).comp (Theta.continuous.comp continuous_fst)).sub
      ((continuous_apply i).comp (Theta.continuous.comp continuous_snd))).pow 2
  exact (Real.continuous_exp.comp (hsum.div_const (6 * (r : ℝ))).neg).div_const 2

/-- The literal covariance action on the hard-cutoff candidate is measurable. -/
theorem aestronglyMeasurable_postKickPopulationGaussianHardCutoffAction
    {r : ℕ} (Theta : C(ℝ, Fin r → ℝ))
    {d scale : ℝ} {tangent : ℝ → EuclideanSpace ℝ (Fin r)} {v : ℝ → ℝ}
    (hmeas : Measurable
      (postKickPopulationGaussianParametrixCandidate scale tangent v)) :
    AEStronglyMeasurable (postKickPopulationGaussianCovarianceAction r Theta
      (postKickPopulationGaussianHardCutoffCandidate d scale tangent v))
      normalizedIntervalMeasure := by
  let h := postKickPopulationGaussianHardCutoffCandidate d scale tangent v
  let F : ℝ × ℝ → ℝ := fun p ↦
    postKickPopulationGaussianCovarianceKernel r Theta p.1 p.2 * h p.2
  have hF : AEStronglyMeasurable F
      (normalizedIntervalMeasure.prod normalizedIntervalMeasure) := by
    exact (continuous_postKickPopulationGaussianCovarianceKernel_pair Theta).measurable
      |>.aestronglyMeasurable |>.mul
        ((measurable_postKickPopulationGaussianHardCutoffCandidate
          d scale tangent v hmeas).comp measurable_snd).aestronglyMeasurable
  change AEStronglyMeasurable (fun x ↦ ∫ y,
    postKickPopulationGaussianCovarianceKernel r Theta x y * h y
      ∂normalizedIntervalMeasure) normalizedIntervalMeasure
  exact hF.integral_prod_right'

private theorem integrable_postKickPopulationGaussianHardCutoffKernel_mul
    {r : ℕ} (hr : r ≠ 0) (Theta : C(ℝ, Fin r → ℝ))
    {d scale C : ℝ} {tangent : ℝ → EuclideanSpace ℝ (Fin r)} {v : ℝ → ℝ}
    (hd : 0 ≤ d) (hC : 0 ≤ C)
    (hmeas : Measurable
      (postKickPopulationGaussianParametrixCandidate scale tangent v))
    (hcandidate : ∀ y ∈ Icc (-1 : ℝ) 1,
      |postKickPopulationGaussianParametrixCandidate scale tangent v y| ≤ C)
    (x : ℝ) :
    Integrable (fun y ↦ postKickPopulationGaussianCovarianceKernel r Theta x y *
      postKickPopulationGaussianHardCutoffCandidate d scale tangent v y)
      normalizedIntervalMeasure := by
  have hcandInt : Integrable
      (postKickPopulationGaussianHardCutoffCandidate d scale tangent v)
      normalizedIntervalMeasure :=
    (postKickPopulationGaussianHardCutoffCandidate_memLpTwo
      hd hC hmeas hcandidate).integrable (by norm_num)
  apply hcandInt.bdd_mul
  · exact ((continuous_postKickPopulationGaussianCovarianceKernel_pair Theta).measurable.comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg
      (postKickPopulationGaussianCovarianceKernel_nonneg r Theta x y)]
    exact postKickPopulationGaussianCovarianceKernel_le_half hr Theta x y

/-- The hard-cutoff covariance action inherits the pointwise bound `C / 2`. -/
theorem abs_postKickPopulationGaussianHardCutoffAction_le
    {r : ℕ} (hr : r ≠ 0) (Theta : C(ℝ, Fin r → ℝ))
    {d scale C : ℝ} {tangent : ℝ → EuclideanSpace ℝ (Fin r)} {v : ℝ → ℝ}
    (hd : 0 ≤ d) (hC : 0 ≤ C)
    (hmeas : Measurable
      (postKickPopulationGaussianParametrixCandidate scale tangent v))
    (hcandidate : ∀ y ∈ Icc (-1 : ℝ) 1,
      |postKickPopulationGaussianParametrixCandidate scale tangent v y| ≤ C)
    (x : ℝ) :
    |postKickPopulationGaussianCovarianceAction r Theta
        (postKickPopulationGaussianHardCutoffCandidate d scale tangent v) x| ≤
      (1 / 2 : ℝ) * C := by
  let h := postKickPopulationGaussianHardCutoffCandidate d scale tangent v
  have hmem := postKickPopulationGaussianHardCutoffCandidate_memLpTwo
    hd hC hmeas hcandidate
  have hint : Integrable h normalizedIntervalMeasure := hmem.integrable (by norm_num)
  have habs : Integrable (fun y ↦ |h y|) normalizedIntervalMeasure := by
    simpa only [Real.norm_eq_abs] using hint.norm
  calc
    |postKickPopulationGaussianCovarianceAction r Theta h x| ≤
        (1 / 2 : ℝ) * ∫ y, |h y| ∂normalizedIntervalMeasure :=
      abs_postKickPopulationGaussianCovarianceAction_le_half_integral_abs
        hr Theta h x
          (integrable_postKickPopulationGaussianHardCutoffKernel_mul
            hr Theta hd hC hmeas hcandidate x) habs
    _ ≤ (1 / 2 : ℝ) * ∫ _y, C ∂normalizedIntervalMeasure := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply integral_mono habs (integrable_const _)
      intro y
      exact abs_postKickPopulationGaussianHardCutoffCandidate_le_of_source
        hd hC hcandidate y
    _ = (1 / 2 : ℝ) * C := by
      rw [integral_const]
      change (1 / 2 : ℝ) *
        ((normalizedIntervalMeasure Set.univ).toReal * C) = (1 / 2 : ℝ) * C
      rw [normalizedIntervalMeasure_univ]
      norm_num

/-- The literal population covariance action on the hard-cutoff candidate is
an element of normalized source `L²`. -/
theorem postKickPopulationGaussianHardCutoffAction_memLpTwo
    {r : ℕ} (hr : r ≠ 0) (Theta : C(ℝ, Fin r → ℝ))
    {d scale C : ℝ} {tangent : ℝ → EuclideanSpace ℝ (Fin r)} {v : ℝ → ℝ}
    (hd : 0 ≤ d) (hC : 0 ≤ C)
    (hmeas : Measurable
      (postKickPopulationGaussianParametrixCandidate scale tangent v))
    (hcandidate : ∀ y ∈ Icc (-1 : ℝ) 1,
      |postKickPopulationGaussianParametrixCandidate scale tangent v y| ≤ C) :
    MemLp (postKickPopulationGaussianCovarianceAction r Theta
      (postKickPopulationGaussianHardCutoffCandidate d scale tangent v)) 2
      normalizedIntervalMeasure := by
  apply MemLp.of_bound
    (aestronglyMeasurable_postKickPopulationGaussianHardCutoffAction
      Theta hmeas) ((1 / 2 : ℝ) * C)
  filter_upwards with x
  rw [Real.norm_eq_abs]
  exact abs_postKickPopulationGaussianHardCutoffAction_le
    hr Theta hd hC hmeas hcandidate x

/-- Endpoint-layer `L²` ledger for the literal covariance action. -/
theorem integral_sq_restrict_boundaryLayer_hardCutoffAction_le
    {r : ℕ} (hr : r ≠ 0) (Theta : C(ℝ, Fin r → ℝ))
    {d scale C : ℝ} {tangent : ℝ → EuclideanSpace ℝ (Fin r)} {v : ℝ → ℝ}
    (hd : 0 ≤ d) (hd2 : d ≤ 2) (hC : 0 ≤ C)
    (hmeas : Measurable
      (postKickPopulationGaussianParametrixCandidate scale tangent v))
    (hcandidate : ∀ y ∈ Icc (-1 : ℝ) 1,
      |postKickPopulationGaussianParametrixCandidate scale tangent v y| ≤ C) :
    ∫ x, (postKickPopulationGaussianCovarianceAction r Theta
        (postKickPopulationGaussianHardCutoffCandidate d scale tangent v) x) ^ 2
        ∂(normalizedIntervalMeasure.restrict (postKickPopulationBoundaryLayer d)) ≤
      ((1 / 2 : ℝ) * C) ^ 2 * d := by
  apply integral_sq_restrict_boundaryLayer_le hd hd2
    (mul_nonneg (by norm_num) hC)
  · exact (aestronglyMeasurable_postKickPopulationGaussianHardCutoffAction
      Theta hmeas).restrict
  · filter_upwards with x
    exact abs_postKickPopulationGaussianHardCutoffAction_le
      hr Theta hd hC hmeas hcandidate x

private theorem affineTargetParametrixCandidateBound_nonneg
    {r : ℕ} (_hr : r ≠ 0) (target : RealTrigPolynomial)
    {upper a b : ℝ} (hupper : 0 ≤ upper) :
    0 ≤ 4 * upper * (|a| + |b| * target.coefficientSum) /
      Real.sqrt (6 * Real.pi * (r : ℝ)) := by
  have hsqrt : 0 ≤ Real.sqrt (6 * Real.pi * (r : ℝ)) := Real.sqrt_nonneg _
  exact div_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) hupper)
      (add_nonneg (abs_nonneg a)
        (mul_nonneg (abs_nonneg b) target.coefficientSum_nonneg))) hsqrt

/-- Under the literal lower/upper chord events, the affine-target hard-cutoff
candidate belongs to normalized source `L²` with no additional analytic input. -/
theorem initializationPostFirstKick_affineTargetHardCutoffCandidate_memLpTwo
    {n r : ℕ} (hr : r ≠ 0) (target : RealTrigPolynomial)
    (expansion : ℝ) {lower upper scale a b d : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale)
    (hd : 0 ≤ d) {z : InitializationCoordinate n r → ℝ}
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper) :
    MemLp (postKickPopulationGaussianHardCutoffCandidate d scale
      (initializationPostFirstKickTangentVector target expansion z)
      (fun x ↦ a + b * target.eval x)) 2 normalizedIntervalMeasure := by
  let C := 4 * upper * (|a| + |b| * target.coefficientSum) /
    Real.sqrt (6 * Real.pi * (r : ℝ))
  have hC : 0 ≤ C := by
    dsimp only [C]
    exact affineTargetParametrixCandidateBound_nonneg hr target hupper
  apply postKickPopulationGaussianHardCutoffCandidate_memLpTwo hd hC
    (measurable_initializationPostFirstKick_affineTargetParametrixCandidate
      target expansion scale a b z)
  intro y hy
  exact abs_initializationPostFirstKick_affineTargetParametrixCandidate_le
    hr target expansion hlower hupper hscale hzLower hzUpper hy

/-- Concrete endpoint-layer ledger for the population action on the literal
affine-target hard-cutoff parametrix. -/
theorem integral_sq_restrict_boundaryLayer_initializationPostFirstKick_affineTargetHardCutoffAction_le
    {n r : ℕ} (hr : r ≠ 0) (target : RealTrigPolynomial)
    (expansion : ℝ) (Theta : C(ℝ, Fin r → ℝ))
    {lower upper scale a b d : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale)
    (hd : 0 ≤ d) (hd2 : d ≤ 2) {z : InitializationCoordinate n r → ℝ}
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper) :
    ∫ x, (postKickPopulationGaussianCovarianceAction r Theta
        (postKickPopulationGaussianHardCutoffCandidate d scale
          (initializationPostFirstKickTangentVector target expansion z)
          (fun y ↦ a + b * target.eval y)) x) ^ 2
        ∂(normalizedIntervalMeasure.restrict (postKickPopulationBoundaryLayer d)) ≤
      ((1 / 2 : ℝ) *
        (4 * upper * (|a| + |b| * target.coefficientSum) /
          Real.sqrt (6 * Real.pi * (r : ℝ)))) ^ 2 * d := by
  let C := 4 * upper * (|a| + |b| * target.coefficientSum) /
    Real.sqrt (6 * Real.pi * (r : ℝ))
  have hC : 0 ≤ C := by
    dsimp only [C]
    exact affineTargetParametrixCandidateBound_nonneg hr target hupper
  apply integral_sq_restrict_boundaryLayer_hardCutoffAction_le
    hr Theta hd hd2 hC
    (measurable_initializationPostFirstKick_affineTargetParametrixCandidate
      target expansion scale a b z)
  intro y hy
  exact abs_initializationPostFirstKick_affineTargetParametrixCandidate_le
    hr target expansion hlower hupper hscale hzLower hzUpper hy

end

end MMNNTrain
