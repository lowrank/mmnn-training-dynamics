import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationAmplitudeConditionalLaw
import MMNNTrain.Initialization.ProbabilityBounds.InitializationTails
import MMNNTrain.Initialization.ProbabilityBounds.InitializationLinearTails

/-!
# Fixed-point Gaussian cancellation for the initialized response fields

After freezing the non-amplitude environment, every projection of the
initialized response and matrix field is a deterministic linear combination
of the independent centered output amplitudes. The resulting variance bounds
use outer-row covariance and directional fourth moments, not coordinatewise
maxima. The finite-net/continuum upgrade is deliberately separate.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

noncomputable section

/-- Exact variance proxy of a deterministic linear form in the initialized
physical output-amplitude coordinates. -/
def initializedAmplitudeLinearVarianceProxy (n : ℕ) (a : Fin n → ℝ) : ℝ≥0 :=
  ∑ k, NNReal.mk (a k ^ 2) (sq_nonneg _) * trainableVariance n

theorem coe_initializedAmplitudeLinearVarianceProxy (n : ℕ) (a : Fin n → ℝ) :
    (initializedAmplitudeLinearVarianceProxy n a : ℝ) =
      (trainableVariance n : ℝ) * ∑ k, a k ^ 2 := by
  unfold initializedAmplitudeLinearVarianceProxy
  simp only [NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_mk]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Every deterministic frozen-environment projection is genuinely Gaussian,
not only sub-Gaussian. -/
theorem initializedAmplitude_weighted_hasGaussianLaw
    (n r : ℕ) (a : Fin n → ℝ) :
    HasGaussianLaw
      (fun z : InitializationCoordinate n r → ℝ =>
        ∑ k, a k * z (.outputAmplitude k))
      (initializationProbabilitySpace n r) := by
  let L : (Fin n → ℝ) →L[ℝ] ℝ :=
    (Fintype.linearCombination ℝ a).toContinuousLinearMap
  have h := (initialization_outputAmplitudeVector_hasGaussianLaw n r).map_fun L
  simpa [L, initializationOutputAmplitudeVector,
    Fintype.linearCombination_apply, mul_comm] using h

/-- The deterministic weighted projection retains its Gaussian law after
conditioning on the complete, independent non-amplitude environment. -/
theorem initializedAmplitude_weighted_hasCondDistrib
    (n r : ℕ) (a : Fin n → ℝ) :
    HasCondDistrib
      (fun z : InitializationCoordinate n r → ℝ =>
        ∑ k, a k * z (.outputAmplitude k))
      (nonAmplitudeEnvironmentTuple n r)
      (Kernel.const (NonAmplitudeEnvironment n r)
        ((initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).map
          (fun z => ∑ k, a k * z (.outputAmplitude k))))
      (initializationProbabilitySpace n r) := by
  let X : (InitializationCoordinate n r → ℝ) → ℝ :=
    fun z => ∑ k, a k * z (.outputAmplitude k)
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have hEnv : Measurable (nonAmplitudeEnvironmentTuple n r) := by
    unfold nonAmplitudeEnvironmentTuple
    exact measurable_pi_lambda _ fun j => measurable_pi_apply _
  have hX : Measurable X := by
    dsimp [X]
    apply Finset.measurable_sum
    intro k _
    exact measurable_const.mul (measurable_pi_apply _)
  have hIndep : IndepFun X (nonAmplitudeEnvironmentTuple n r) μ := by
    let L : (Fin n → ℝ) →L[ℝ] ℝ :=
      (Fintype.linearCombination ℝ a).toContinuousLinearMap
    have h := (initialization_outputAmplitudeVector_indepFun_nonAmplitudeEnvironmentTuple
      n r).comp L.continuous.measurable measurable_id
    refine h.congr (Filter.Eventually.of_forall ?_) (Filter.Eventually.of_forall ?_)
    · intro z
      dsimp [X, L, initializationOutputAmplitudeVector,
        Fintype.linearCombination_apply]
      apply Finset.sum_congr rfl
      intro k _
      rw [mul_comm]
    · intro z
      rfl
  refine ⟨(hEnv.prodMk hX).aemeasurable, ?_⟩
  change μ.map (fun z => (nonAmplitudeEnvironmentTuple n r z, X z)) = _
  rw [Measure.compProd_const]
  exact hIndep.symm.map_prod_eq_prod_map_map hEnv.aemeasurable hX.aemeasurable

/-- The conditional-on-environment scalar field has its exact Gaussian MGF
proxy for every deterministic choice of frozen coefficients. -/
theorem initializedAmplitude_weighted_hasSubgaussianMGF
    (n r : ℕ) (a : Fin n → ℝ) :
    HasSubgaussianMGF
      (fun z : InitializationCoordinate n r → ℝ =>
        ∑ k, a k * z (.outputAmplitude k))
      (initializedAmplitudeLinearVarianceProxy n a)
      (initializationProbabilitySpace n r) := by
  have hRaw : iIndepFun (fun k (z : InitializationCoordinate n r → ℝ) =>
      z (.outputAmplitude k)) (initializationProbabilitySpace n r) := by
    apply (initialization_iIndepFun n r).precomp
    intro i j hij
    injection hij
  have hScaled : iIndepFun (fun k (z : InitializationCoordinate n r → ℝ) =>
      a k * z (.outputAmplitude k)) (initializationProbabilitySpace n r) := by
    change iIndepFun (fun k => (fun x => a k * x) ∘
      fun z : InitializationCoordinate n r → ℝ => z (.outputAmplitude k))
      (initializationProbabilitySpace n r)
    exact hRaw.comp (fun k x => a k * x) (fun k => measurable_const_mul (a k))
  change HasSubgaussianMGF
    (fun z : InitializationCoordinate n r → ℝ =>
      ∑ k, a k * z (.outputAmplitude k))
    (∑ k, ⟨a k ^ 2, sq_nonneg _⟩ * trainableVariance n)
    (initializationProbabilitySpace n r)
  simpa using HasSubgaussianMGF.sum_of_iIndepFun hScaled (s := Finset.univ)
    (fun k _ => (initialization_outputAmplitude_hasSubgaussianMGF n r k).const_mul (a k))

/-- A two-sided fixed-environment Gaussian tail with the exact variance
proxy. The deterministic coefficients may be chosen after freezing all
non-amplitude initialization coordinates. -/
theorem initializedAmplitude_weighted_absTail
    (n r : ℕ) (a : Fin n → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      {z | t ≤ |∑ k, a k * z (.outputAmplitude k)|} ≤
      2 * Real.exp (-t ^ 2 / (2 * (initializedAmplitudeLinearVarianceProxy n a : ℝ))) := by
  have hPos := (initializedAmplitude_weighted_hasSubgaussianMGF n r a).measure_ge_le ht
  have hNeg := (initializedAmplitude_weighted_hasSubgaussianMGF n r a).neg.measure_ge_le ht
  have hset :
      {z : InitializationCoordinate n r → ℝ |
        t ≤ |∑ k, a k * z (.outputAmplitude k)|} =
        {z | t ≤ ∑ k, a k * z (.outputAmplitude k)} ∪
          {z | t ≤ -(∑ k, a k * z (.outputAmplitude k))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    exact le_abs
  rw [hset]
  calc
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        ({z | t ≤ ∑ k, a k * z (.outputAmplitude k)} ∪
          {z | t ≤ -(∑ k, a k * z (.outputAmplitude k))}) ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        {z | t ≤ ∑ k, a k * z (.outputAmplitude k)} +
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        {z | t ≤ -(∑ k, a k * z (.outputAmplitude k))} :=
      measureReal_union_le _ _
    _ ≤ 2 * Real.exp
        (-t ^ 2 / (2 * (initializedAmplitudeLinearVarianceProxy n a : ℝ))) := by
      have hNeg' : (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real
          {z | t ≤ -(∑ k, a k * z (.outputAmplitude k))} ≤
          Real.exp (-t ^ 2 /
            (2 * (initializedAmplitudeLinearVarianceProxy n a : ℝ))) := by
        simpa only [Pi.neg_apply] using hNeg
      linarith

/-- A larger deterministic variance proxy yields a uniform two-sided tail.
This is the form needed to sum over a finite site-and-direction net. -/
theorem initializedAmplitude_weighted_absTail_of_proxy_le
    (n r : ℕ) (a : Fin n → ℝ) (v : ℝ≥0)
    (hproxy : initializedAmplitudeLinearVarianceProxy n a ≤ v)
    {t : ℝ} (ht : 0 ≤ t) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      {z | t ≤ |∑ k, a k * z (.outputAmplitude k)|} ≤
      2 * Real.exp (-t ^ 2 / (2 * (v : ℝ))) := by
  have hmgf : HasSubgaussianMGF
      (fun z : InitializationCoordinate n r → ℝ =>
        ∑ k, a k * z (.outputAmplitude k)) v
      (initializationProbabilitySpace n r) := by
    have h := initializedAmplitude_weighted_hasSubgaussianMGF n r a
    refine ⟨h.integrable_exp_mul, ?_⟩
    intro s
    calc
      mgf (fun z : InitializationCoordinate n r → ℝ =>
          ∑ k, a k * z (.outputAmplitude k))
          (initializationProbabilitySpace n r) s ≤
        Real.exp ((initializedAmplitudeLinearVarianceProxy n a : ℝ) * s ^ 2 / 2) :=
        h.mgf_le s
      _ ≤ Real.exp ((v : ℝ) * s ^ 2 / 2) := by
        apply Real.exp_le_exp.mpr
        gcongr
  have hPos := hmgf.measure_ge_le ht
  have hNeg := hmgf.neg.measure_ge_le ht
  have hset :
      {z : InitializationCoordinate n r → ℝ |
        t ≤ |∑ k, a k * z (.outputAmplitude k)|} =
        {z | t ≤ ∑ k, a k * z (.outputAmplitude k)} ∪
          {z | t ≤ -(∑ k, a k * z (.outputAmplitude k))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    exact le_abs
  rw [hset]
  have hNeg' : (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      {z | t ≤ -(∑ k, a k * z (.outputAmplitude k))} ≤
      Real.exp (-t ^ 2 / (2 * (v : ℝ))) := by
    simpa only [Pi.neg_apply] using hNeg
  calc
    (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        ({z | t ≤ ∑ k, a k * z (.outputAmplitude k)} ∪
          {z | t ≤ -(∑ k, a k * z (.outputAmplitude k))}) ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        {z | t ≤ ∑ k, a k * z (.outputAmplitude k)} +
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        {z | t ≤ -(∑ k, a k * z (.outputAmplitude k))} :=
      measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-t ^ 2 / (2 * (v : ℝ))) := by linarith

/-- Uniform Gaussian tail over any finite deterministic family of frozen
linear projections, with no coordinatewise amplitude union bound. -/
theorem initializedAmplitude_finiteNet_absTail_of_proxy_le
    {n r : ℕ} {ι : Type*} [Fintype ι]
    (a : ι → Fin n → ℝ) (v : ℝ≥0)
    (hproxy : ∀ j, initializedAmplitudeLinearVarianceProxy n (a j) ≤ v)
    {t : ℝ} (ht : 0 ≤ t) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (⋃ j : ι, {sample | t ≤ |∑ k, a j k * sample (.outputAmplitude k)|}) ≤
      (Fintype.card ι : ℝ) *
        (2 * Real.exp (-t ^ 2 / (2 * (v : ℝ)))) := by
  calc
    (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (⋃ j : ι, {sample | t ≤ |∑ k, a j k * sample (.outputAmplitude k)|}) ≤
      ∑ j : ι, (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        {sample | t ≤ |∑ k, a j k * sample (.outputAmplitude k)|} :=
      measureReal_iUnion_fintype_le _
    _ ≤ ∑ _j : ι, 2 * Real.exp (-t ^ 2 / (2 * (v : ℝ))) := by
      apply Finset.sum_le_sum
      intro j _
      exact initializedAmplitude_weighted_absTail_of_proxy_le n r (a j) v (hproxy j) ht
    _ = (Fintype.card ι : ℝ) *
        (2 * Real.exp (-t ^ 2 / (2 * (v : ℝ)))) := by simp

/-- Projection of the initialized response `V(z)` onto `u`. The physical
amplitudes are `A₀ = n⁻¹ᐟ² ξ`, so this is precisely the manuscript field. -/
def initializedResponseProjection {n r : ℕ}
    (W : Fin n → Fin r → ℝ) (B : Fin n → ℝ)
    (z u : Fin r → ℝ) (A : Fin n → ℝ) : ℝ :=
  ∑ k, ((∑ i, u i * W k i) *
    Real.cos (B k + ∑ i, W k i * z i)) * A k

/-- Quadratic projection of the initialized matrix field `H(z)` onto `u`. -/
def initializedMatrixFieldQuadratic {n r : ℕ}
    (W : Fin n → Fin r → ℝ) (B : Fin n → ℝ)
    (z u : Fin r → ℝ) (A : Fin n → ℝ) : ℝ :=
  ∑ k, ((∑ i, u i * W k i) ^ 2 *
    Real.sin (B k + ∑ i, W k i * z i)) * A k

/-- Exact fixed-site variance proxy for one response projection. -/
def initializedResponseProjectionVarianceProxy {n r : ℕ}
    (W : Fin n → Fin r → ℝ) (B : Fin n → ℝ)
    (z u : Fin r → ℝ) : ℝ≥0 :=
  initializedAmplitudeLinearVarianceProxy n
    (fun k => (∑ i, u i * W k i) * Real.cos (B k + ∑ i, W k i * z i))

/-- Exact fixed-site variance proxy for one matrix-field quadratic form. -/
def initializedMatrixFieldQuadraticVarianceProxy {n r : ℕ}
    (W : Fin n → Fin r → ℝ) (B : Fin n → ℝ)
    (z u : Fin r → ℝ) : ℝ≥0 :=
  initializedAmplitudeLinearVarianceProxy n
    (fun k => (∑ i, u i * W k i) ^ 2 * Real.sin (B k + ∑ i, W k i * z i))

/-- The response-projection variance is bounded by the row covariance
quadratic form, uniformly in the site and all outer phases. -/
theorem initializedResponseProjectionVarianceProxy_le_rowCovariance
    {n r : ℕ} (W : Fin n → Fin r → ℝ) (B : Fin n → ℝ)
    (z u : Fin r → ℝ) :
    (initializedResponseProjectionVarianceProxy W B z u : ℝ) ≤
      (trainableVariance n : ℝ) *
        ∑ k, (∑ i, u i * W k i) ^ 2 := by
  rw [initializedResponseProjectionVarianceProxy,
    coe_initializedAmplitudeLinearVarianceProxy]
  apply mul_le_mul_of_nonneg_left _ (NNReal.coe_nonneg _)
  apply Finset.sum_le_sum
  intro k _
  have hcos := Real.cos_sq_le_one (B k + ∑ i, W k i * z i)
  have hq := sq_nonneg (∑ i, u i * W k i)
  nlinarith [mul_nonneg hq (sub_nonneg.mpr hcos)]

/-- The matrix-field quadratic variance is bounded by the directional
fourth-moment sum, uniformly in the site and all outer phases. -/
theorem initializedMatrixFieldQuadraticVarianceProxy_le_rowFourth
    {n r : ℕ} (W : Fin n → Fin r → ℝ) (B : Fin n → ℝ)
    (z u : Fin r → ℝ) :
    (initializedMatrixFieldQuadraticVarianceProxy W B z u : ℝ) ≤
      (trainableVariance n : ℝ) *
        ∑ k, (∑ i, u i * W k i) ^ 4 := by
  rw [initializedMatrixFieldQuadraticVarianceProxy,
    coe_initializedAmplitudeLinearVarianceProxy]
  apply mul_le_mul_of_nonneg_left _ (NNReal.coe_nonneg _)
  apply Finset.sum_le_sum
  intro k _
  have hsin := Real.sin_sq_le_one (B k + ∑ i, W k i * z i)
  have hq := sq_nonneg ((∑ i, u i * W k i) ^ 2)
  nlinarith [mul_nonneg hq (sub_nonneg.mpr hsin)]

/-- The fixed-site response projection has an exact Gaussian tail. -/
theorem initializedResponseProjection_absTail
    {n r : ℕ} (W : Fin n → Fin r → ℝ) (B : Fin n → ℝ)
    (z u : Fin r → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      {sample | t ≤ |initializedResponseProjection W B z u
        (initializationOutputAmplitudeVector n r sample)|} ≤
      2 * Real.exp (-t ^ 2 /
        (2 * (initializedResponseProjectionVarianceProxy W B z u : ℝ))) := by
  simpa only [initializedResponseProjection, initializedResponseProjectionVarianceProxy,
    initializationOutputAmplitudeVector] using
    (initializedAmplitude_weighted_absTail n r
      (fun k => (∑ i, u i * W k i) *
        Real.cos (B k + ∑ i, W k i * z i)) ht)

/-- The fixed-site matrix-field quadratic form has an exact Gaussian tail. -/
theorem initializedMatrixFieldQuadratic_absTail
    {n r : ℕ} (W : Fin n → Fin r → ℝ) (B : Fin n → ℝ)
    (z u : Fin r → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      {sample | t ≤ |initializedMatrixFieldQuadratic W B z u
        (initializationOutputAmplitudeVector n r sample)|} ≤
      2 * Real.exp (-t ^ 2 /
        (2 * (initializedMatrixFieldQuadraticVarianceProxy W B z u : ℝ))) := by
  simpa only [initializedMatrixFieldQuadratic, initializedMatrixFieldQuadraticVarianceProxy,
    initializationOutputAmplitudeVector] using
    (initializedAmplitude_weighted_absTail n r
      (fun k => (∑ i, u i * W k i) ^ 2 *
        Real.sin (B k + ∑ i, W k i * z i)) ht)

/-- On the manuscript row-covariance event, every fixed-site response
projection has variance at most `2/(9r)` times the squared direction norm. -/
theorem initializedResponseProjectionVarianceProxy_le_of_rowCovariance
    {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (W : Fin n → Fin r → ℝ) (B : Fin n → ℝ)
    (z u : Fin r → ℝ)
    (hrow : ∑ k, (∑ i, u i * W k i) ^ 2 ≤
      2 * (n : ℝ) / (3 * (r : ℝ)) * ∑ i, u i ^ 2) :
    (initializedResponseProjectionVarianceProxy W B z u : ℝ) ≤
      2 / (9 * (r : ℝ)) * ∑ i, u i ^ 2 := by
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast hn
  calc
    (initializedResponseProjectionVarianceProxy W B z u : ℝ) ≤
        (trainableVariance n : ℝ) * ∑ k, (∑ i, u i * W k i) ^ 2 :=
      initializedResponseProjectionVarianceProxy_le_rowCovariance W B z u
    _ ≤ (trainableVariance n : ℝ) *
        (2 * (n : ℝ) / (3 * (r : ℝ)) * ∑ i, u i ^ 2) := by
      exact mul_le_mul_of_nonneg_left hrow (NNReal.coe_nonneg _)
    _ = 2 / (9 * (r : ℝ)) * ∑ i, u i ^ 2 := by
      rw [trainableVariance_coe]
      field_simp
      ring

/-- On the manuscript directional fourth-moment event, every fixed-site
matrix-field quadratic has variance at most `2/(3r²)` times `‖u‖⁴`. -/
theorem initializedMatrixFieldQuadraticVarianceProxy_le_of_rowFourth
    {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (W : Fin n → Fin r → ℝ) (B : Fin n → ℝ)
    (z u : Fin r → ℝ)
    (hfourth : ∑ k, (∑ i, u i * W k i) ^ 4 ≤
      2 * (n : ℝ) / (r : ℝ) ^ 2 * (∑ i, u i ^ 2) ^ 2) :
    (initializedMatrixFieldQuadraticVarianceProxy W B z u : ℝ) ≤
      2 / (3 * (r : ℝ) ^ 2) * (∑ i, u i ^ 2) ^ 2 := by
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast hn
  have hrreal : 0 < (r : ℝ) := by exact_mod_cast hr
  calc
    (initializedMatrixFieldQuadraticVarianceProxy W B z u : ℝ) ≤
        (trainableVariance n : ℝ) * ∑ k, (∑ i, u i * W k i) ^ 4 :=
      initializedMatrixFieldQuadraticVarianceProxy_le_rowFourth W B z u
    _ ≤ (trainableVariance n : ℝ) *
        (2 * (n : ℝ) / (r : ℝ) ^ 2 * (∑ i, u i ^ 2) ^ 2) := by
      exact mul_le_mul_of_nonneg_left hfourth (NNReal.coe_nonneg _)
    _ = 2 / (3 * (r : ℝ) ^ 2) * (∑ i, u i ^ 2) ^ 2 := by
      rw [trainableVariance_coe]
      field_simp

/-- Exact finite-net union bound for scalar response projections. The sites
and directions are deterministic after conditioning on the environment. -/
theorem initializedResponseProjection_finiteNet_absTail
    {n r : ℕ} {ι : Type*} [Fintype ι]
    (W : Fin n → Fin r → ℝ) (B : Fin n → ℝ)
    (site direction : ι → Fin r → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (⋃ j : ι, {sample | t ≤ |initializedResponseProjection W B
        (site j) (direction j) (initializationOutputAmplitudeVector n r sample)|}) ≤
      ∑ j : ι, 2 * Real.exp (-t ^ 2 /
        (2 * (initializedResponseProjectionVarianceProxy W B
          (site j) (direction j) : ℝ))) := by
  calc
    (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (⋃ j : ι, {sample | t ≤ |initializedResponseProjection W B
          (site j) (direction j) (initializationOutputAmplitudeVector n r sample)|}) ≤
      ∑ j : ι, (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        {sample | t ≤ |initializedResponseProjection W B
          (site j) (direction j) (initializationOutputAmplitudeVector n r sample)|} :=
      measureReal_iUnion_fintype_le _
    _ ≤ ∑ j : ι, 2 * Real.exp (-t ^ 2 /
        (2 * (initializedResponseProjectionVarianceProxy W B
          (site j) (direction j) : ℝ))) := by
      apply Finset.sum_le_sum
      intro j _
      exact initializedResponseProjection_absTail W B (site j) (direction j) ht

/-- Exact finite-net union bound for scalar matrix-field quadratic forms. A
unit-sphere net can be substituted for `direction` in this theorem. -/
theorem initializedMatrixFieldQuadratic_finiteNet_absTail
    {n r : ℕ} {ι : Type*} [Fintype ι]
    (W : Fin n → Fin r → ℝ) (B : Fin n → ℝ)
    (site direction : ι → Fin r → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (⋃ j : ι, {sample | t ≤ |initializedMatrixFieldQuadratic W B
        (site j) (direction j) (initializationOutputAmplitudeVector n r sample)|}) ≤
      ∑ j : ι, 2 * Real.exp (-t ^ 2 /
        (2 * (initializedMatrixFieldQuadraticVarianceProxy W B
          (site j) (direction j) : ℝ))) := by
  calc
    (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (⋃ j : ι, {sample | t ≤ |initializedMatrixFieldQuadratic W B
          (site j) (direction j) (initializationOutputAmplitudeVector n r sample)|}) ≤
      ∑ j : ι, (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        {sample | t ≤ |initializedMatrixFieldQuadratic W B
          (site j) (direction j) (initializationOutputAmplitudeVector n r sample)|} :=
      measureReal_iUnion_fintype_le _
    _ ≤ ∑ j : ι, 2 * Real.exp (-t ^ 2 /
        (2 * (initializedMatrixFieldQuadraticVarianceProxy W B
          (site j) (direction j) : ℝ))) := by
      apply Finset.sum_le_sum
      intro j _
      exact initializedMatrixFieldQuadratic_absTail W B (site j) (direction j) ht

/-- On the manuscript row-covariance event, a finite net of deterministic
sites and unit-ball directions has the dimension-free Gaussian response tail. -/
theorem initializedResponseProjection_finiteNet_absTail_of_rowCovariance
    {n r : ℕ} {ι : Type*} [Fintype ι]
    (hn : 0 < n) (hr : 0 < r)
    (W : Fin n → Fin r → ℝ) (B : Fin n → ℝ)
    (site direction : ι → Fin r → ℝ)
    (hunit : ∀ j, ∑ i, direction j i ^ 2 ≤ 1)
    (hrow : ∀ j, ∑ k, (∑ i, direction j i * W k i) ^ 2 ≤
      2 * (n : ℝ) / (3 * (r : ℝ)) * ∑ i, direction j i ^ 2)
    {t : ℝ} (ht : 0 ≤ t) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (⋃ j : ι, {sample | t ≤ |initializedResponseProjection W B
        (site j) (direction j) (initializationOutputAmplitudeVector n r sample)|}) ≤
      (Fintype.card ι : ℝ) *
        (2 * Real.exp (-t ^ 2 / (2 * (2 / (9 * (r : ℝ)))))) := by
  let a : ι → Fin n → ℝ := fun j k =>
    (∑ i, direction j i * W k i) *
      Real.cos (B k + ∑ i, W k i * site j i)
  let v : ℝ≥0 := ⟨2 / (9 * (r : ℝ)), by positivity⟩
  have hproxy (j : ι) : initializedAmplitudeLinearVarianceProxy n (a j) ≤ v := by
    apply NNReal.coe_le_coe.mp
    change (initializedResponseProjectionVarianceProxy W B (site j) (direction j) : ℝ) ≤
      2 / (9 * (r : ℝ))
    have h := initializedResponseProjectionVarianceProxy_le_of_rowCovariance
      hn hr W B (site j) (direction j) (hrow j)
    have hfactor : 0 ≤ 2 / (9 * (r : ℝ)) := by positivity
    nlinarith [mul_nonneg hfactor (sub_nonneg.mpr (hunit j))]
  have hv : (v : ℝ) = 2 / (9 * (r : ℝ)) := rfl
  have h := initializedAmplitude_finiteNet_absTail_of_proxy_le (r := r) a v hproxy ht
  rw [hv] at h
  simpa only [a, initializedResponseProjection,
    initializationOutputAmplitudeVector] using h

/-- On the manuscript directional fourth-moment event, a finite net of
deterministic sites and unit-ball directions has the matrix-field quadratic
Gaussian tail at variance scale `r⁻²`. -/
theorem initializedMatrixFieldQuadratic_finiteNet_absTail_of_rowFourth
    {n r : ℕ} {ι : Type*} [Fintype ι]
    (hn : 0 < n) (hr : 0 < r)
    (W : Fin n → Fin r → ℝ) (B : Fin n → ℝ)
    (site direction : ι → Fin r → ℝ)
    (hunit : ∀ j, ∑ i, direction j i ^ 2 ≤ 1)
    (hfourth : ∀ j, ∑ k, (∑ i, direction j i * W k i) ^ 4 ≤
      2 * (n : ℝ) / (r : ℝ) ^ 2 * (∑ i, direction j i ^ 2) ^ 2)
    {t : ℝ} (ht : 0 ≤ t) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (⋃ j : ι, {sample | t ≤ |initializedMatrixFieldQuadratic W B
        (site j) (direction j) (initializationOutputAmplitudeVector n r sample)|}) ≤
      (Fintype.card ι : ℝ) *
        (2 * Real.exp (-t ^ 2 / (2 * (2 / (3 * (r : ℝ) ^ 2))))) := by
  let a : ι → Fin n → ℝ := fun j k =>
    (∑ i, direction j i * W k i) ^ 2 *
      Real.sin (B k + ∑ i, W k i * site j i)
  let v : ℝ≥0 := ⟨2 / (3 * (r : ℝ) ^ 2), by positivity⟩
  have hproxy (j : ι) : initializedAmplitudeLinearVarianceProxy n (a j) ≤ v := by
    apply NNReal.coe_le_coe.mp
    change (initializedMatrixFieldQuadraticVarianceProxy W B (site j) (direction j) : ℝ) ≤
      2 / (3 * (r : ℝ) ^ 2)
    have h := initializedMatrixFieldQuadraticVarianceProxy_le_of_rowFourth
      hn hr W B (site j) (direction j) (hfourth j)
    have hfactor : 0 ≤ 2 / (3 * (r : ℝ) ^ 2) := by positivity
    have hsum0 : 0 ≤ ∑ i, direction j i ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsq : (∑ i, direction j i ^ 2) ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg hsum0 (sub_nonneg.mpr (hunit j))]
    nlinarith [mul_nonneg hfactor (sub_nonneg.mpr hsq)]
  have hv : (v : ℝ) = 2 / (3 * (r : ℝ) ^ 2) := rfl
  have h := initializedAmplitude_finiteNet_absTail_of_proxy_le (r := r) a v hproxy ht
  rw [hv] at h
  simpa only [a, initializedMatrixFieldQuadratic,
    initializationOutputAmplitudeVector] using h

/-- Deterministic endpoint modulus of a response projection, valid for every
amplitude vector. This is the analytic input for extending a value-net event
to nearby hidden values without any independence assumption. -/
theorem abs_initializedResponseProjection_sub_le_phaseModulus
    {n r : ℕ} (W : Fin n → Fin r → ℝ) (B : Fin n → ℝ)
    (z z' u : Fin r → ℝ) (A : Fin n → ℝ) :
    |initializedResponseProjection W B z u A -
      initializedResponseProjection W B z' u A| ≤
      ∑ k, |(∑ i, u i * W k i) * A k| *
        |(B k + ∑ i, W k i * z i) -
          (B k + ∑ i, W k i * z' i)| := by
  have hdiff : initializedResponseProjection W B z u A -
      initializedResponseProjection W B z' u A =
      ∑ k, ((∑ i, u i * W k i) * A k) *
        (Real.cos (B k + ∑ i, W k i * z i) -
          Real.cos (B k + ∑ i, W k i * z' i)) := by
    unfold initializedResponseProjection
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hdiff]
  calc
    |∑ k, ((∑ i, u i * W k i) * A k) *
        (Real.cos (B k + ∑ i, W k i * z i) -
          Real.cos (B k + ∑ i, W k i * z' i))| ≤
      ∑ k, |((∑ i, u i * W k i) * A k) *
        (Real.cos (B k + ∑ i, W k i * z i) -
          Real.cos (B k + ∑ i, W k i * z' i))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, |(∑ i, u i * W k i) * A k| *
        |(B k + ∑ i, W k i * z i) -
          (B k + ∑ i, W k i * z' i)| := by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (Real.abs_cos_sub_cos_le _ _) (abs_nonneg _)

/-- Deterministic endpoint modulus of a matrix-field quadratic form. -/
theorem abs_initializedMatrixFieldQuadratic_sub_le_phaseModulus
    {n r : ℕ} (W : Fin n → Fin r → ℝ) (B : Fin n → ℝ)
    (z z' u : Fin r → ℝ) (A : Fin n → ℝ) :
    |initializedMatrixFieldQuadratic W B z u A -
      initializedMatrixFieldQuadratic W B z' u A| ≤
      ∑ k, |((∑ i, u i * W k i) ^ 2) * A k| *
        |(B k + ∑ i, W k i * z i) -
          (B k + ∑ i, W k i * z' i)| := by
  have hdiff : initializedMatrixFieldQuadratic W B z u A -
      initializedMatrixFieldQuadratic W B z' u A =
      ∑ k, (((∑ i, u i * W k i) ^ 2) * A k) *
        (Real.sin (B k + ∑ i, W k i * z i) -
          Real.sin (B k + ∑ i, W k i * z' i)) := by
    unfold initializedMatrixFieldQuadratic
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hdiff]
  calc
    |∑ k, (((∑ i, u i * W k i) ^ 2) * A k) *
        (Real.sin (B k + ∑ i, W k i * z i) -
          Real.sin (B k + ∑ i, W k i * z' i))| ≤
      ∑ k, |(((∑ i, u i * W k i) ^ 2) * A k) *
        (Real.sin (B k + ∑ i, W k i * z i) -
          Real.sin (B k + ∑ i, W k i * z' i))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, |((∑ i, u i * W k i) ^ 2) * A k| *
        |(B k + ∑ i, W k i * z i) -
          (B k + ∑ i, W k i * z' i)| := by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le _ _) (abs_nonneg _)

/-- Finite-dimensional Cauchy--Schwarz in the coordinate form used by the
hidden-value endpoint modulus. -/
theorem abs_fin_dot_le_sqrt_energy_mul_sqrt_energy
    {r : ℕ} (u w : Fin r → ℝ) :
    |∑ i, u i * w i| ≤
      Real.sqrt (∑ i, u i ^ 2) * Real.sqrt (∑ i, w i ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r)) u w
  have hu : 0 ≤ ∑ i, u i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsqrt := Real.sqrt_le_sqrt h
  simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_mul hu] using hsqrt

/-- A unit-energy outer row makes its phase one-Lipschitz in the hidden
value's Euclidean norm. -/
theorem abs_frozenOuterPhase_sub_le_sqrt_hiddenDistanceSq
    {n r : ℕ} (W : Fin n → Fin r → ℝ) (B : Fin n → ℝ)
    (z z' : Fin r → ℝ) (k : Fin n)
    (hrow : ∑ i, W k i ^ 2 ≤ 1) :
    |(B k + ∑ i, W k i * z i) -
      (B k + ∑ i, W k i * z' i)| ≤
      Real.sqrt (∑ i, (z i - z' i) ^ 2) := by
  have hphase : (B k + ∑ i, W k i * z i) -
      (B k + ∑ i, W k i * z' i) =
      ∑ i, (z i - z' i) * W k i := by
    calc
      (B k + ∑ i, W k i * z i) - (B k + ∑ i, W k i * z' i) =
          (∑ i, W k i * z i) - (∑ i, W k i * z' i) := by ring
      _ = ∑ i, (W k i * z i - W k i * z' i) := by rw [Finset.sum_sub_distrib]
      _ = ∑ i, (z i - z' i) * W k i := by
        apply Finset.sum_congr rfl
        intro i _
        ring
  rw [hphase]
  have h := abs_fin_dot_le_sqrt_energy_mul_sqrt_energy
    (fun i => z i - z' i) (W k)
  have hrowSqrt : Real.sqrt (∑ i, W k i ^ 2) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt hrow
  calc
    |∑ i, (z i - z' i) * W k i| ≤
        Real.sqrt (∑ i, (z i - z' i) ^ 2) *
          Real.sqrt (∑ i, W k i ^ 2) := h
    _ ≤ Real.sqrt (∑ i, (z i - z' i) ^ 2) := by
      nlinarith [Real.sqrt_nonneg (∑ i, (z i - z' i) ^ 2)]

/-- Both a unit-energy row and a unit-energy test direction give a scalar
response endpoint modulus depending only on the amplitude `ℓ¹` norm. -/
theorem abs_initializedResponseProjection_sub_le_hiddenDistance
    {n r : ℕ} (W : Fin n → Fin r → ℝ) (B : Fin n → ℝ)
    (z z' u : Fin r → ℝ) (A : Fin n → ℝ)
    (hrow : ∀ k, ∑ i, W k i ^ 2 ≤ 1)
    (hunit : ∑ i, u i ^ 2 ≤ 1) :
    |initializedResponseProjection W B z u A -
      initializedResponseProjection W B z' u A| ≤
      (∑ k, |A k|) * Real.sqrt (∑ i, (z i - z' i) ^ 2) := by
  let D := Real.sqrt (∑ i, (z i - z' i) ^ 2)
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have huSqrt : Real.sqrt (∑ i, u i ^ 2) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt hunit
  calc
    |initializedResponseProjection W B z u A -
        initializedResponseProjection W B z' u A| ≤
      ∑ k, |(∑ i, u i * W k i) * A k| *
        |(B k + ∑ i, W k i * z i) -
          (B k + ∑ i, W k i * z' i)| :=
      abs_initializedResponseProjection_sub_le_phaseModulus W B z z' u A
    _ ≤ ∑ k, |A k| * D := by
      apply Finset.sum_le_sum
      intro k _
      have hwSqrt : Real.sqrt (∑ i, W k i ^ 2) ≤ 1 := by
        simpa using Real.sqrt_le_sqrt (hrow k)
      have hq : |∑ i, u i * W k i| ≤ 1 := by
        calc
          |∑ i, u i * W k i| ≤
              Real.sqrt (∑ i, u i ^ 2) * Real.sqrt (∑ i, W k i ^ 2) :=
            abs_fin_dot_le_sqrt_energy_mul_sqrt_energy u (W k)
          _ ≤ 1 := by nlinarith [Real.sqrt_nonneg (∑ i, u i ^ 2),
            Real.sqrt_nonneg (∑ i, W k i ^ 2)]
      have hcoef : |(∑ i, u i * W k i) * A k| ≤ |A k| := by
        rw [abs_mul]
        nlinarith [abs_nonneg (A k)]
      have hphase := abs_frozenOuterPhase_sub_le_sqrt_hiddenDistanceSq
        W B z z' k (hrow k)
      change |(B k + ∑ i, W k i * z i) -
        (B k + ∑ i, W k i * z' i)| ≤ D at hphase
      exact mul_le_mul hcoef hphase (abs_nonneg _) (abs_nonneg _)
    _ = (∑ k, |A k|) * D := by rw [Finset.sum_mul]

/-- The same endpoint modulus controls each matrix-field quadratic form. -/
theorem abs_initializedMatrixFieldQuadratic_sub_le_hiddenDistance
    {n r : ℕ} (W : Fin n → Fin r → ℝ) (B : Fin n → ℝ)
    (z z' u : Fin r → ℝ) (A : Fin n → ℝ)
    (hrow : ∀ k, ∑ i, W k i ^ 2 ≤ 1)
    (hunit : ∑ i, u i ^ 2 ≤ 1) :
    |initializedMatrixFieldQuadratic W B z u A -
      initializedMatrixFieldQuadratic W B z' u A| ≤
      (∑ k, |A k|) * Real.sqrt (∑ i, (z i - z' i) ^ 2) := by
  let D := Real.sqrt (∑ i, (z i - z' i) ^ 2)
  have huSqrt : Real.sqrt (∑ i, u i ^ 2) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt hunit
  calc
    |initializedMatrixFieldQuadratic W B z u A -
        initializedMatrixFieldQuadratic W B z' u A| ≤
      ∑ k, |((∑ i, u i * W k i) ^ 2) * A k| *
        |(B k + ∑ i, W k i * z i) -
          (B k + ∑ i, W k i * z' i)| :=
      abs_initializedMatrixFieldQuadratic_sub_le_phaseModulus W B z z' u A
    _ ≤ ∑ k, |A k| * D := by
      apply Finset.sum_le_sum
      intro k _
      have hwSqrt : Real.sqrt (∑ i, W k i ^ 2) ≤ 1 := by
        simpa using Real.sqrt_le_sqrt (hrow k)
      have hq : |∑ i, u i * W k i| ≤ 1 := by
        calc
          |∑ i, u i * W k i| ≤
              Real.sqrt (∑ i, u i ^ 2) * Real.sqrt (∑ i, W k i ^ 2) :=
            abs_fin_dot_le_sqrt_energy_mul_sqrt_energy u (W k)
          _ ≤ 1 := by nlinarith [Real.sqrt_nonneg (∑ i, u i ^ 2),
            Real.sqrt_nonneg (∑ i, W k i ^ 2)]
      have hq2 : |∑ i, u i * W k i| ^ 2 ≤ 1 := by
        exact pow_le_one₀ (abs_nonneg _) hq
      have hcoef : |((∑ i, u i * W k i) ^ 2) * A k| ≤ |A k| := by
        rw [abs_mul, abs_pow]
        nlinarith [abs_nonneg (A k)]
      have hphase := abs_frozenOuterPhase_sub_le_sqrt_hiddenDistanceSq
        W B z z' k (hrow k)
      change |(B k + ∑ i, W k i * z i) -
        (B k + ∑ i, W k i * z' i)| ≤ D at hphase
      exact mul_le_mul hcoef hphase (abs_nonneg _) (abs_nonneg _)
    _ = (∑ k, |A k|) * D := by rw [Finset.sum_mul]

/-- The manuscript amplitude-energy event `‖A₀‖ ≤ 2` supplies the
`2√n` endpoint-modulus coefficient. -/
theorem sum_abs_amplitude_le_two_sqrt_width
    {n : ℕ} (A : Fin n → ℝ)
    (henergy : ∑ k, A k ^ 2 ≤ 4) :
    (∑ k, |A k|) ≤ 2 * Real.sqrt (n : ℝ) := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin n))
    (fun k => |A k|) (fun _ => (1 : ℝ))
  have hsum : ∑ k, |A k| ≤
      Real.sqrt (∑ k, A k ^ 2) * Real.sqrt (n : ℝ) := by
    simpa only [mul_one, sq_abs, one_pow, Finset.sum_const_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] using hcs
  have hsqrt : Real.sqrt (∑ k, A k ^ 2) ≤ 2 := by
    have h := Real.sqrt_le_sqrt henergy
    norm_num at h
    exact h
  nlinarith [Real.sqrt_nonneg (n : ℝ)]

/-- Manuscript-scale endpoint modulus for the response projection on the
outer-row and amplitude-energy events. -/
theorem abs_initializedResponseProjection_sub_le_two_sqrt_width_mul_distance
    {n r : ℕ} (W : Fin n → Fin r → ℝ) (B : Fin n → ℝ)
    (z z' u : Fin r → ℝ) (A : Fin n → ℝ)
    (hrow : ∀ k, ∑ i, W k i ^ 2 ≤ 1)
    (hunit : ∑ i, u i ^ 2 ≤ 1)
    (henergy : ∑ k, A k ^ 2 ≤ 4) :
    |initializedResponseProjection W B z u A -
      initializedResponseProjection W B z' u A| ≤
      2 * Real.sqrt (n : ℝ) *
        Real.sqrt (∑ i, (z i - z' i) ^ 2) := by
  calc
    |initializedResponseProjection W B z u A -
        initializedResponseProjection W B z' u A| ≤
      (∑ k, |A k|) * Real.sqrt (∑ i, (z i - z' i) ^ 2) :=
      abs_initializedResponseProjection_sub_le_hiddenDistance W B z z' u A hrow hunit
    _ ≤ 2 * Real.sqrt (n : ℝ) * Real.sqrt (∑ i, (z i - z' i) ^ 2) :=
      mul_le_mul_of_nonneg_right (sum_abs_amplitude_le_two_sqrt_width A henergy)
        (Real.sqrt_nonneg _)

/-- Manuscript-scale endpoint modulus for matrix-field quadratic forms on
the same events. -/
theorem abs_initializedMatrixFieldQuadratic_sub_le_two_sqrt_width_mul_distance
    {n r : ℕ} (W : Fin n → Fin r → ℝ) (B : Fin n → ℝ)
    (z z' u : Fin r → ℝ) (A : Fin n → ℝ)
    (hrow : ∀ k, ∑ i, W k i ^ 2 ≤ 1)
    (hunit : ∑ i, u i ^ 2 ≤ 1)
    (henergy : ∑ k, A k ^ 2 ≤ 4) :
    |initializedMatrixFieldQuadratic W B z u A -
      initializedMatrixFieldQuadratic W B z' u A| ≤
      2 * Real.sqrt (n : ℝ) *
        Real.sqrt (∑ i, (z i - z' i) ^ 2) := by
  calc
    |initializedMatrixFieldQuadratic W B z u A -
        initializedMatrixFieldQuadratic W B z' u A| ≤
      (∑ k, |A k|) * Real.sqrt (∑ i, (z i - z' i) ^ 2) :=
      abs_initializedMatrixFieldQuadratic_sub_le_hiddenDistance W B z z' u A hrow hunit
    _ ≤ 2 * Real.sqrt (n : ℝ) * Real.sqrt (∑ i, (z i - z' i) ^ 2) :=
      mul_le_mul_of_nonneg_right (sum_abs_amplitude_le_two_sqrt_width A henergy)
        (Real.sqrt_nonneg _)

end

end MMNNTrain
