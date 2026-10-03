import MMNNTrain.Model.MathematicalAdapters.ConditionalPhaseProduct
import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianFixedCurveKernelInterpolation
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureRowAffineGaussianCovariance
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightRowParametricGaussianPhase

/-!
## Mathematical correspondence

Role: Paper-specific renewal proof step.
Mathematical content: Computes the weighted sine/cosine population cross-kernels and bounds them by
an explicit renewal envelope.
Lean entry:
`integral_outerFeatureRowPair_weighted_sin_cos_affine_covariance_abs_le_renewal_envelope`.
Manuscript references (secondary): `lem: deterministic tube renewal`.
A supporting module is not by itself a proof of the full referenced paper statement.
-/

/-!
# `lem: deterministic tube renewal`

This paper-lemma owner currently formalizes Step 1: the population old--new
cross-kernels on a fixed deterministic tube representative. The remaining
steps—uniform direct-sum concentration, interpolation, and adaptive
substitution—belong here as they are proved.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- One empirical weighted old--new cosine--sine coordinate row. -/
def postKickMixedCurveWeightedCosSinCoordinateRow {r : ℕ}
    (a b : Fin r → ℝ) (p : ℝ × (Fin r → ℝ)) (j : Fin r) : ℝ :=
  p.2 j * Real.cos (p.1 + ∑ i, p.2 i * a i) *
    Real.sin (p.1 + ∑ i, p.2 i * b i)

/-- The empirical weighted old--new cosine--sine coordinate kernel. -/
def postKickMixedCurveEmpiricalWeightedCosSinCoordinateKernel {n r : ℕ}
    (a b : Fin r → ℝ) (rows : Fin n → ℝ × (Fin r → ℝ)) (j : Fin r) : ℝ :=
  (n : ℝ)⁻¹ * ∑ k,
    postKickMixedCurveWeightedCosSinCoordinateRow a b (rows k) j

/-- The weighted population cross-kernel, packaged as one hidden-coordinate
vector rather than a family of scalar coordinates. -/
def postKickMixedCurvePopulationWeightedCosSinVector
    (r : ℕ) (a b : Fin r → ℝ) : Fin r → ℝ :=
  fun j ↦ -((outerWeightVariance r : ℝ) * (a j - b j) / 2) *
    Real.exp (-((outerWeightVariance r : ℝ) * ∑ i, (a i - b i) ^ 2 / 2))

private theorem abs_weighted_vector_sum_sub_le
    {r : ℕ} (w A B : Fin r → ℝ) {R D : ℝ}
    (hD : 0 ≤ D) (hw : ∑ i, |w i| ≤ R)
    (hAB : ∀ i, |A i - B i| ≤ D) :
    |∑ i, w i * A i - ∑ i, w i * B i| ≤ R * D := by
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ i, (w i * A i - w i * B i)| =
        |∑ i, w i * (A i - B i)| := by
          congr 2
          funext i
          ring
    _ ≤ ∑ i, |w i * (A i - B i)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |w i| * |A i - B i| := by simp only [abs_mul]
    _ ≤ ∑ i, |w i| * D := by
      gcongr with i
      exact hAB i
    _ = (∑ i, |w i|) * D := by rw [Finset.sum_mul]
    _ ≤ R * D := mul_le_mul_of_nonneg_right hw hD

private theorem abs_postKickMixedCurveWeightedCosSinCoordinateRow_sub_le
    {r : ℕ} (a b a' b' : Fin r → ℝ) (p : ℝ × (Fin r → ℝ)) (j : Fin r)
    {R Da Db : ℝ} (hDa : 0 ≤ Da) (hDb : 0 ≤ Db)
    (hrow : ∑ i, |p.2 i| ≤ R)
    (ha : ∀ i, |a i - a' i| ≤ Da)
    (hb : ∀ i, |b i - b' i| ≤ Db) :
    |postKickMixedCurveWeightedCosSinCoordinateRow a b p j -
        postKickMixedCurveWeightedCosSinCoordinateRow a' b' p j| ≤
      R ^ 2 * (Da + Db) := by
  let ca := Real.cos (p.1 + ∑ i, p.2 i * a i)
  let sa := Real.sin (p.1 + ∑ i, p.2 i * b i)
  let ca' := Real.cos (p.1 + ∑ i, p.2 i * a' i)
  let sa' := Real.sin (p.1 + ∑ i, p.2 i * b' i)
  have hR : 0 ≤ R :=
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans hrow
  have hphaseA :
      |(p.1 + ∑ i, p.2 i * a i) - (p.1 + ∑ i, p.2 i * a' i)| ≤ R * Da := by
    calc
      _ = |∑ i, p.2 i * a i - ∑ i, p.2 i * a' i| := by congr 1 <;> ring
      _ ≤ R * Da := abs_weighted_vector_sum_sub_le p.2 a a' hDa hrow ha
  have hphaseB :
      |(p.1 + ∑ i, p.2 i * b i) - (p.1 + ∑ i, p.2 i * b' i)| ≤ R * Db := by
    calc
      _ = |∑ i, p.2 i * b i - ∑ i, p.2 i * b' i| := by congr 1 <;> ring
      _ ≤ R * Db := abs_weighted_vector_sum_sub_le p.2 b b' hDb hrow hb
  have hca : |ca - ca'| ≤ R * Da := by
    dsimp only [ca, ca']
    exact (Real.abs_cos_sub_cos_le _ _).trans hphaseA
  have hsa : |sa - sa'| ≤ R * Db := by
    dsimp only [sa, sa']
    exact (Real.abs_sin_sub_sin_le _ _).trans hphaseB
  have hprod : |ca * sa - ca' * sa'| ≤ R * (Da + Db) := by
    calc
      |ca * sa - ca' * sa'| =
          |(ca - ca') * sa + ca' * (sa - sa')| := by ring_nf
      _ ≤ |ca - ca'| * |sa| + |ca'| * |sa - sa'| := by
        simpa only [abs_mul] using abs_add_le ((ca - ca') * sa) (ca' * (sa - sa'))
      _ ≤ (R * Da) * 1 + 1 * (R * Db) := by
        apply add_le_add
        · calc
            |ca - ca'| * |sa| ≤ (R * Da) * |sa| :=
              mul_le_mul_of_nonneg_right hca (abs_nonneg _)
            _ ≤ (R * Da) * 1 := by gcongr; exact Real.abs_sin_le_one _
        · calc
            |ca'| * |sa - sa'| ≤ 1 * |sa - sa'| :=
              mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)
            _ ≤ 1 * (R * Db) := by gcongr
      _ = R * (Da + Db) := by ring
  have hcoefficient : |p.2 j| ≤ R := by
    calc
      |p.2 j| ≤ ∑ i, |p.2 i| :=
        Finset.single_le_sum (s := Finset.univ)
          (fun i _ ↦ abs_nonneg (p.2 i)) (Finset.mem_univ j)
      _ ≤ R := hrow
  unfold postKickMixedCurveWeightedCosSinCoordinateRow
  change |p.2 j * ca * sa - p.2 j * ca' * sa'| ≤ _
  rw [show p.2 j * ca * sa - p.2 j * ca' * sa' =
      p.2 j * (ca * sa - ca' * sa') by ring, abs_mul]
  calc
    |p.2 j| * |ca * sa - ca' * sa'| ≤ R * (R * (Da + Db)) :=
      mul_le_mul hcoefficient hprod (abs_nonneg _) (by positivity)
    _ = R ^ 2 * (Da + Db) := by ring

/-- On the row `ℓ¹` event, the weighted coordinate empirical kernel is
Lipschitz in its two deterministic hidden vectors. -/
theorem abs_postKickMixedCurveEmpiricalWeightedCosSinCoordinateKernel_sub_le
    {n r : ℕ} (hn : n ≠ 0) (a b a' b' : Fin r → ℝ)
    (rows : Fin n → ℝ × (Fin r → ℝ)) (j : Fin r) {R Da Db : ℝ}
    (hrows : postKickFixedCurveRowL1Bound rows R)
    (hDa : 0 ≤ Da) (hDb : 0 ≤ Db)
    (ha : ∀ i, |a i - a' i| ≤ Da)
    (hb : ∀ i, |b i - b' i| ≤ Db) :
    |postKickMixedCurveEmpiricalWeightedCosSinCoordinateKernel a b rows j -
        postKickMixedCurveEmpiricalWeightedCosSinCoordinateKernel a' b' rows j| ≤
      R ^ 2 * (Da + Db) := by
  have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  unfold postKickMixedCurveEmpiricalWeightedCosSinCoordinateKernel
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_pos (inv_pos.mpr hnpos)]
  calc
    (n : ℝ)⁻¹ *
        |∑ k, (postKickMixedCurveWeightedCosSinCoordinateRow a b (rows k) j -
          postKickMixedCurveWeightedCosSinCoordinateRow a' b' (rows k) j)| ≤
      (n : ℝ)⁻¹ * ∑ k,
        |postKickMixedCurveWeightedCosSinCoordinateRow a b (rows k) j -
          postKickMixedCurveWeightedCosSinCoordinateRow a' b' (rows k) j| := by
        gcongr
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (n : ℝ)⁻¹ * ∑ _k : Fin n, R ^ 2 * (Da + Db) := by
      gcongr with k
      exact abs_postKickMixedCurveWeightedCosSinCoordinateRow_sub_le
        a b a' b' (rows k) j hDa hDb (hrows k) ha hb
    _ = R ^ 2 * (Da + Db) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp

/-- The first weighted old--new population kernel in Step 1 of
`lem: deterministic tube renewal`. -/
theorem integral_outerFeatureRowPair_weighted_cos_sin_affine_covariance_eq_gaussian
    {n r : ℕ} (k : Fin n) (a b : Fin r → ℝ) (j : Fin r)
    (hsep : 0 < ∑ i, (a i - b i) ^ 2) :
    (∫ p, p.2 j * Real.cos (p.1 + ∑ i, p.2 i * a i) *
      Real.sin (p.1 + ∑ i, p.2 i * b i)
      ∂((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k))) =
      -((outerWeightVariance r : ℝ) * (a j - b j) / 2) *
        Real.exp (-((outerWeightVariance r : ℝ) * ∑ i, (a i - b i) ^ 2 / 2)) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let ν : Measure (Fin r → ℝ) := μ.map (initializationOuterWeightRowVector n r k)
  let d : Fin r → ℝ := fun i ↦ a i - b i
  have hν : IsProbabilityMeasure ν := by
    dsimp [ν, μ]
    exact Measure.isProbabilityMeasure_map
      (measurable_initializationOuterWeightRowVector n r k).aemeasurable
  have hcoordinate : Integrable (fun z : InitializationCoordinate n r → ℝ ↦
      z (.outerWeight k j)) μ :=
    (initialization_outerWeight_hasLaw n r k j).hasGaussianLaw.integrable
  have hc : Integrable (fun w : Fin r → ℝ ↦ w j) ν := by
    dsimp [ν]
    exact (integrable_map_measure (measurable_pi_apply j).aestronglyMeasurable
      (measurable_initializationOuterWeightRowVector n r k).aemeasurable).mpr
      (by simpa [Function.comp_def, initializationOuterWeightRowVector] using hcoordinate)
  have hlinear (c : Fin r → ℝ) :
      Measurable (fun w : Fin r → ℝ ↦ ∑ i, w i * c i) := by
    apply Finset.measurable_sum
    intro i _
    exact (measurable_pi_apply i).mul measurable_const
  have hPairLaw : μ.map (initializationOuterFeatureRowPair n r k) =
      fullPeriodUniformMeasure.prod ν := by
    dsimp [μ, ν]
    exact (initialization_outerFeatureRowPair_hasLaw n r k).map_eq
  let A : (Fin r → ℝ) → ℝ := fun w ↦ ∑ i, w i * a i
  let B : (Fin r → ℝ) → ℝ := fun w ↦ ∑ i, w i * b i
  let f : ℝ × (Fin r → ℝ) → ℝ := fun p ↦
    p.2 j * Real.cos (p.1 + A p.2) * Real.sin (p.1 + B p.2)
  have hPhase :
      (∫ p, f p ∂(μ.map (initializationOuterFeatureRowPair n r k))) =
        ∫ w, w j * (Real.sin (B w - A w) / 2) ∂ν := by
    rw [hPairLaw]
    calc
      (∫ p, f p ∂fullPeriodUniformMeasure.prod ν) =
          ∫ q, f q.swap ∂ν.prod fullPeriodUniformMeasure :=
            (integral_prod_swap f).symm
      _ = ∫ w, w j * (Real.sin (B w - A w) / 2) ∂ν := by
        simpa [f, A, B, Prod.swap, add_comm] using
          integral_mul_cos_add_mul_sin_add_prod_fullPeriodUniformMeasure ν
            (fun w : Fin r → ℝ ↦ w j) A B hc (hlinear a) (hlinear b)
  have hWeightedMap :
      (∫ w, w j * Real.sin (∑ i, d i * w i) ∂ν) =
        ∫ z, z (.outerWeight k j) *
          Real.sin (∑ i, d i * z (.outerWeight k i)) ∂μ := by
    calc
      (∫ w, w j * Real.sin (∑ i, d i * w i) ∂ν) =
          ∫ z, (initializationOuterWeightRowVector n r k z) j *
            Real.sin (∑ i, d i * initializationOuterWeightRowVector n r k z i) ∂μ := by
              dsimp [ν]
              exact integral_map
                (measurable_initializationOuterWeightRowVector n r k).aemeasurable
                (by fun_prop)
      _ = ∫ z, z (.outerWeight k j) *
          Real.sin (∑ i, d i * z (.outerWeight k i)) ∂μ := by
            apply integral_congr_ae
            filter_upwards with z
            simp [initializationOuterWeightRowVector]
  have hWeighted :
      (∫ w, w j * Real.sin (∑ i, d i * w i) ∂ν) =
        (outerWeightVariance r : ℝ) * d j *
          Real.exp (-((outerWeightVariance r : ℝ) * ∑ i, d i ^ 2 / 2)) := by
    calc
      (∫ w, w j * Real.sin (∑ i, d i * w i) ∂ν) =
          ∫ z, z (.outerWeight k j) *
            Real.sin (∑ i, d i * z (.outerWeight k i)) ∂μ := hWeightedMap
      _ = _ := by
        simpa only [d, μ, one_mul, one_pow, mul_one, mul_div_assoc, Finset.sum_div] using
          integral_initializationOuterWeightCoordinate_mul_sin_linear
            n r k d j 1 hsep
  have hphaseDiff (w : Fin r → ℝ) : B w - A w = -(∑ i, d i * w i) := by
    dsimp [A, B, d]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  calc
    (∫ p, f p ∂(μ.map (initializationOuterFeatureRowPair n r k))) =
        ∫ w, w j * (Real.sin (B w - A w) / 2) ∂ν := hPhase
    _ = -(1 / 2 : ℝ) *
          (∫ w, w j * Real.sin (∑ i, d i * w i) ∂ν) := by
      calc
        (∫ w, w j * (Real.sin (B w - A w) / 2) ∂ν) =
            ∫ w, -(1 / 2 : ℝ) * (w j * Real.sin (∑ i, d i * w i)) ∂ν := by
          apply integral_congr_ae
          filter_upwards with w
          rw [hphaseDiff w, Real.sin_neg]
          ring
        _ = -(1 / 2 : ℝ) *
            (∫ w, w j * Real.sin (∑ i, d i * w i) ∂ν) := integral_const_mul _ _
    _ = -((outerWeightVariance r : ℝ) * (a j - b j) / 2) *
          Real.exp (-((outerWeightVariance r : ℝ) * ∑ i, (a i - b i) ^ 2 / 2)) := by
      rw [hWeighted]
      dsimp [d]
      ring

/-- Reversing the two feature factors reverses the sign of the weighted
old--new population kernel. -/
theorem integral_outerFeatureRowPair_weighted_sin_cos_affine_covariance_eq_gaussian
    {n r : ℕ} (k : Fin n) (a b : Fin r → ℝ) (j : Fin r)
    (hsep : 0 < ∑ i, (a i - b i) ^ 2) :
    (∫ p, Real.sin (p.1 + ∑ i, p.2 i * a i) *
      Real.cos (p.1 + ∑ i, p.2 i * b i) * p.2 j
      ∂((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k))) =
      ((outerWeightVariance r : ℝ) * (a j - b j) / 2) *
        Real.exp (-((outerWeightVariance r : ℝ) * ∑ i, (a i - b i) ^ 2 / 2)) := by
  have hsep' : 0 < ∑ i, (b i - a i) ^ 2 := by
    convert hsep using 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hsquares : ∑ i, (b i - a i) ^ 2 / 2 = ∑ i, (a i - b i) ^ 2 / 2 := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  have h := integral_outerFeatureRowPair_weighted_cos_sin_affine_covariance_eq_gaussian
    k b a j hsep'
  calc
    (∫ p, Real.sin (p.1 + ∑ i, p.2 i * a i) *
        Real.cos (p.1 + ∑ i, p.2 i * b i) * p.2 j
        ∂((initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).map
            (initializationOuterFeatureRowPair n r k))) =
      ∫ p, p.2 j * Real.cos (p.1 + ∑ i, p.2 i * b i) *
        Real.sin (p.1 + ∑ i, p.2 i * a i)
        ∂((initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).map
            (initializationOuterFeatureRowPair n r k)) := by
          apply integral_congr_ae
          filter_upwards with p
          ring
    _ = -((outerWeightVariance r : ℝ) * (b j - a j) / 2) *
          Real.exp (-((outerWeightVariance r : ℝ) * ∑ i, (b i - a i) ^ 2 / 2)) := h
    _ = _ := by
      rw [hsquares]
      ring

/-- The scalar weighted population identities assemble coordinatewise into
the exact Euclidean old--new cross-kernel vector. -/
theorem integral_outerFeatureRowPair_weighted_cos_sin_affine_covariance_vector_eq_gaussian
    {n r : ℕ} (k : Fin n) (a b : Fin r → ℝ)
    (hsep : 0 < ∑ i, (a i - b i) ^ 2) :
    (fun j ↦ ∫ p, p.2 j * Real.cos (p.1 + ∑ i, p.2 i * a i) *
      Real.sin (p.1 + ∑ i, p.2 i * b i)
      ∂((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k))) =
      postKickMixedCurvePopulationWeightedCosSinVector r a b := by
  funext j
  exact integral_outerFeatureRowPair_weighted_cos_sin_affine_covariance_eq_gaussian
    k a b j hsep

/-- Exact size of the weighted population cross-kernel vector. -/
theorem norm_postKickMixedCurvePopulationWeightedCosSinVector_eq
    {r : ℕ} (a b : Fin r → ℝ) :
    ‖(WithLp.toLp 2 (postKickMixedCurvePopulationWeightedCosSinVector r a b) :
        EuclideanSpace ℝ (Fin r))‖ =
      (outerWeightVariance r : ℝ) *
        Real.sqrt (∑ i, (a i - b i) ^ 2) / 2 *
        Real.exp (-((outerWeightVariance r : ℝ) * ∑ i, (a i - b i) ^ 2 / 2)) := by
  let d : Fin r → ℝ := fun i ↦ a i - b i
  let raw : ℝ := (outerWeightVariance r : ℝ) * ∑ i, d i ^ 2 / 2
  let c : ℝ := -((outerWeightVariance r : ℝ) / 2) * Real.exp (-raw)
  have hvector :
      (WithLp.toLp 2 (postKickMixedCurvePopulationWeightedCosSinVector r a b) :
          EuclideanSpace ℝ (Fin r)) = c • (WithLp.toLp 2 d : EuclideanSpace ℝ (Fin r)) := by
    ext j
    simp [postKickMixedCurvePopulationWeightedCosSinVector, c, raw, d]
    ring
  have hdnorm : ‖(WithLp.toLp 2 d : EuclideanSpace ℝ (Fin r))‖ =
      Real.sqrt (∑ i, d i ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    simp [d, Real.norm_eq_abs, sq_abs]
  have hcoefficient : |c| =
      (outerWeightVariance r : ℝ) / 2 * Real.exp (-raw) := by
    dsimp [c]
    rw [abs_mul, abs_neg, abs_div,
      abs_of_nonneg NNReal.zero_le_coe,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (Real.exp_pos _)]
  calc
    ‖(WithLp.toLp 2 (postKickMixedCurvePopulationWeightedCosSinVector r a b) :
        EuclideanSpace ℝ (Fin r))‖ =
      ‖c • (WithLp.toLp 2 d : EuclideanSpace ℝ (Fin r))‖ := congrArg norm hvector
    _ = |c| * Real.sqrt (∑ i, d i ^ 2) := by rw [norm_smul, Real.norm_eq_abs, hdnorm]
    _ = (outerWeightVariance r : ℝ) * Real.sqrt (∑ i, d i ^ 2) / 2 *
          Real.exp (-raw) := by rw [hcoefficient]; ring
    _ = _ := by simp only [raw, d]

/-- The renewal margin beats any quadratic prefactor in the Gaussian chord
factor, giving the paper's `n^(-21)` envelope. -/
theorem renewal_population_exponential_prefactor_le
    {n : ℕ} {prefactor exponent : ℝ} (hn : 1 ≤ n)
    (hprefactor_le : prefactor ≤ (n : ℝ) ^ 2)
    (hmargin : 5000 * Real.log n ≤ exponent) :
    prefactor * Real.exp (-exponent / 216) ≤ Real.exp (-21 * Real.log n) := by
  have hnreal : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le zero_lt_one hnreal
  have hlog : 0 ≤ Real.log n := Real.log_nonneg hnreal
  have hpow : (n : ℝ) ^ 2 = Real.exp (2 * Real.log n) := by
    rw [show 2 * Real.log n = Real.log n + Real.log n by ring,
      Real.exp_add, Real.exp_log hnpos]
    ring
  have hmargin' : 2 * Real.log n - exponent / 216 ≤ -21 * Real.log n := by
    nlinarith [hmargin]
  calc
    prefactor * Real.exp (-exponent / 216) ≤
        (n : ℝ) ^ 2 * Real.exp (-exponent / 216) :=
      mul_le_mul_of_nonneg_right hprefactor_le (Real.exp_nonneg _)
    _ = Real.exp (2 * Real.log n - exponent / 216) := by
      rw [hpow, ← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp (-21 * Real.log n) := Real.exp_le_exp.mpr hmargin'

/-- The exact weighted population vector enjoys the manuscript's `n⁻²¹`
renewal envelope whenever its Euclidean prefactor is at most `n²`. -/
theorem norm_postKickMixedCurvePopulationWeightedCosSinVector_le_renewal_envelope
    {n r : ℕ} (hn : 1 ≤ n) (a b : Fin r → ℝ)
    (hprefactor : (outerWeightVariance r : ℝ) *
      Real.sqrt (∑ i, (a i - b i) ^ 2) / 2 ≤ (n : ℝ) ^ 2)
    (hmargin : 5000 * Real.log n ≤
      216 * ((outerWeightVariance r : ℝ) * ∑ i, (a i - b i) ^ 2 / 2)) :
    ‖(WithLp.toLp 2 (postKickMixedCurvePopulationWeightedCosSinVector r a b) :
        EuclideanSpace ℝ (Fin r))‖ ≤ Real.exp (-21 * Real.log n) := by
  rw [norm_postKickMixedCurvePopulationWeightedCosSinVector_eq]
  have htail := renewal_population_exponential_prefactor_le hn hprefactor hmargin
  have hexp :
      -(216 * ((outerWeightVariance r : ℝ) * ∑ i, (a i - b i) ^ 2 / 2)) / 216 =
        -((outerWeightVariance r : ℝ) * ∑ i, (a i - b i) ^ 2 / 2) := by ring
  rw [hexp] at htail
  exact htail

/-- The renewal margin turns the exact old--new sine population covariance
into the paper's `n^(-21)` envelope. -/
theorem integral_outerFeatureRowPair_sine_affine_covariance_abs_le_renewal_envelope
    {n r : ℕ} (hn : 1 ≤ n) (k : Fin n) (a b : Fin r → ℝ)
    (hmargin : 5000 * Real.log n ≤
      216 * ((outerWeightVariance r : ℝ) * ∑ i, (a i - b i) ^ 2 / 2)) :
    |∫ p, Real.sin (p.1 + ∑ i, p.2 i * a i) *
      Real.sin (p.1 + ∑ i, p.2 i * b i)
      ∂((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k))| ≤
      Real.exp (-21 * Real.log n) := by
  let raw : ℝ := (outerWeightVariance r : ℝ) * ∑ i, (a i - b i) ^ 2 / 2
  have hnreal : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hprefactor : (1 / 2 : ℝ) ≤ (n : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((n : ℝ) - 1)]
  have htail := renewal_population_exponential_prefactor_le hn
    (prefactor := (1 / 2 : ℝ)) (exponent := 216 * raw) hprefactor
    (by simpa [raw] using hmargin)
  have hexp : -(216 * raw) / 216 = -raw := by ring
  rw [show (∫ p, Real.sin (p.1 + ∑ i, p.2 i * a i) *
      Real.sin (p.1 + ∑ i, p.2 i * b i)
      ∂((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k))) =
      Real.exp (-raw) / 2 by
        simpa [raw] using
          integral_outerFeatureRowPair_sine_affine_covariance_eq_gaussian k a b]
  rw [hexp] at htail
  calc
    |Real.exp (-raw) / 2| = (1 / 2 : ℝ) * Real.exp (-raw) := by
      rw [abs_of_nonneg (by positivity)]
      ring
    _ ≤ Real.exp (-21 * Real.log n) := htail

/-- Each coordinate of the weighted cosine--sine population cross-kernel has
the same polynomially absorbed renewal envelope. -/
theorem integral_outerFeatureRowPair_weighted_cos_sin_affine_covariance_abs_le_renewal_envelope
    {n r : ℕ} (hn : 1 ≤ n) (k : Fin n) (a b : Fin r → ℝ) (j : Fin r)
    (hsep : 0 < ∑ i, (a i - b i) ^ 2)
    (hcoordinate : (outerWeightVariance r : ℝ) * |a j - b j| / 2 ≤ (n : ℝ) ^ 2)
    (hmargin : 5000 * Real.log n ≤
      216 * ((outerWeightVariance r : ℝ) * ∑ i, (a i - b i) ^ 2 / 2)) :
    |∫ p, p.2 j * Real.cos (p.1 + ∑ i, p.2 i * a i) *
      Real.sin (p.1 + ∑ i, p.2 i * b i)
      ∂((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k))| ≤
      Real.exp (-21 * Real.log n) := by
  let raw : ℝ := (outerWeightVariance r : ℝ) * ∑ i, (a i - b i) ^ 2 / 2
  have htail := renewal_population_exponential_prefactor_le hn hcoordinate
    (exponent := 216 * raw) (by simpa [raw] using hmargin)
  have hexp : -(216 * raw) / 216 = -raw := by ring
  have hformula :=
    integral_outerFeatureRowPair_weighted_cos_sin_affine_covariance_eq_gaussian
      k a b j hsep
  have habsolute :
      abs (-((outerWeightVariance r : ℝ) * (a j - b j) / 2) * Real.exp (-raw)) =
        ((outerWeightVariance r : ℝ) * |a j - b j| / 2) * Real.exp (-raw) := by
    have hvariance : 0 ≤ (outerWeightVariance r : ℝ) := NNReal.zero_le_coe
    rw [abs_mul, abs_neg, abs_div, abs_mul,
      abs_of_nonneg hvariance, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (Real.exp_pos _)]
  rw [show (∫ p, p.2 j * Real.cos (p.1 + ∑ i, p.2 i * a i) *
      Real.sin (p.1 + ∑ i, p.2 i * b i)
      ∂((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k))) =
      -((outerWeightVariance r : ℝ) * (a j - b j) / 2) * Real.exp (-raw) by
        simpa [raw] using hformula]
  rw [habsolute]
  rw [hexp] at htail
  exact htail

/-- The transposed weighted sine--cosine population cross-kernel has the same
renewal envelope, by exchanging the two deterministic hidden vectors. -/
theorem integral_outerFeatureRowPair_weighted_sin_cos_affine_covariance_abs_le_renewal_envelope
    {n r : ℕ} (hn : 1 ≤ n) (k : Fin n) (a b : Fin r → ℝ) (j : Fin r)
    (hsep : 0 < ∑ i, (a i - b i) ^ 2)
    (hcoordinate : (outerWeightVariance r : ℝ) * |a j - b j| / 2 ≤ (n : ℝ) ^ 2)
    (hmargin : 5000 * Real.log n ≤
      216 * ((outerWeightVariance r : ℝ) * ∑ i, (a i - b i) ^ 2 / 2)) :
    |∫ p, Real.sin (p.1 + ∑ i, p.2 i * a i) *
      Real.cos (p.1 + ∑ i, p.2 i * b i) * p.2 j
      ∂((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k))| ≤
      Real.exp (-21 * Real.log n) := by
  have hsep' : 0 < ∑ i, (b i - a i) ^ 2 := by
    convert hsep using 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hsquaresHalved : ∑ i, (b i - a i) ^ 2 / 2 =
      ∑ i, (a i - b i) ^ 2 / 2 := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hcoordinate' :
      (outerWeightVariance r : ℝ) * |b j - a j| / 2 ≤ (n : ℝ) ^ 2 := by
    simpa only [abs_sub_comm] using hcoordinate
  have hmargin' : 5000 * Real.log n ≤
      216 * ((outerWeightVariance r : ℝ) * ∑ i, (b i - a i) ^ 2 / 2) := by
    simpa only [hsquaresHalved] using hmargin
  have h := integral_outerFeatureRowPair_weighted_cos_sin_affine_covariance_abs_le_renewal_envelope
    hn k b a j hsep' hcoordinate' hmargin'
  calc
    |∫ p, Real.sin (p.1 + ∑ i, p.2 i * a i) *
        Real.cos (p.1 + ∑ i, p.2 i * b i) * p.2 j
        ∂((initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).map
            (initializationOuterFeatureRowPair n r k))| =
      |∫ p, p.2 j * Real.cos (p.1 + ∑ i, p.2 i * b i) *
        Real.sin (p.1 + ∑ i, p.2 i * a i)
        ∂((initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).map
            (initializationOuterFeatureRowPair n r k))| := by
          congr 1
          apply integral_congr_ae
          filter_upwards with p
          ring
    _ ≤ Real.exp (-21 * Real.log n) := h

end

end MMNNTrain
