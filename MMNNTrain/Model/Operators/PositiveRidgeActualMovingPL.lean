import MMNNTrain.Model.Operators.PositiveRidgeMovingCoercivity
import MMNNTrain.Dynamics.Descent.ActualTangentOperatorFeatureDrift
import MMNNTrain.Model.Operators.L2TangentCoordinateEnergy
import MMNNTrain.Model.Operators.FiniteSourceRidgeQuadraticSpectral
import MMNNTrain.Model.Operators.L2TangentRange
import MMNNTrain.Model.Operators.NormalizedL2TangentEnergyBridge

/-!
# Actual population-gradient PL from a fixed smooth spectral low filter

The manuscript's smooth low filter is fixed at the entry tangent operator.
Its small action on the current residual and a small moving-operator drift
imply the PL inequality for the literal four-block population gradient; the
rational ridge variant is retained as a reusable comparison interface.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The pointwise cutoff contract used by the manuscript's smooth spectral
low filter.  Smoothness is irrelevant to the PL comparison itself; the four
scalar facts here are precisely the bounds/plateaus stated before
`lem: reduction i`. -/
structure TeXSmoothSpectralCutoff (chi : ℝ → ℝ) : Prop where
  bounded : ∀ t : ℝ, 0 ≤ t → 0 ≤ chi t ∧ chi t ≤ 1
  one_below_one : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → chi t = 1
  zero_above_two : ∀ t : ℝ, 2 ≤ t → chi t = 0
  half_through_three_halves : ∀ t : ℝ, 1 ≤ t → t ≤ 3 / 2 → 1 / 2 ≤ chi t

/-- The manuscript's smooth spectral low filter for the normalized tangent
operator.  `L2TangentRange` supplies its finite-dimensional range carrier,
so users do not have to pass hidden spectral-finiteness data. -/
noncomputable def normalizedTangentSmoothSpectralLowFilter
    {n r : ℕ} (fixed : FixedParameters n r)
    (entry : TrainableParameters n r) (chi : ℝ → ℝ) (mu : ℝ)
    (f : Lp ℝ 2 normalizedIntervalMeasure) : Lp ℝ 2 normalizedIntervalMeasure := by
  let K := normalizedL2TangentOperator fixed entry
  let U := l2TangentCoordinateSpan fixed entry
  letI : FiniteDimensional ℝ U := by
    unfold U l2TangentCoordinateSpan
    exact FiniteDimensional.span_of_finite ℝ
      (Set.finite_range (tangentCoordinateFeatureL2 fixed entry))
  have hrange : K.toLinearMap.range ≤ U := by
    intro y hy
    obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hy
    exact normalizedL2TangentOperator_mem_l2TangentCoordinateSpan fixed entry x
  letI : FiniteDimensional ℝ K.toLinearMap.range :=
    Submodule.finiteDimensional_of_le hrange
  exact finiteRangeSmoothSpectralMultiplier K
    (normalizedL2TangentOperator_isSelfAdjoint fixed entry) chi mu f

/-- Bundled version of the manuscript's smooth low filter.  The bundled map
is used when composing the filter with the moving tangent operators in the
fixed-filter recurrence. -/
noncomputable def normalizedTangentSmoothSpectralLowFilterCLM
    {n r : ℕ} (fixed : FixedParameters n r)
    (entry : TrainableParameters n r) (chi : ℝ → ℝ) (mu : ℝ) :
    Lp ℝ 2 normalizedIntervalMeasure →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure := by
  let K := normalizedL2TangentOperator fixed entry
  let U := l2TangentCoordinateSpan fixed entry
  letI : FiniteDimensional ℝ U := by
    unfold U l2TangentCoordinateSpan
    exact FiniteDimensional.span_of_finite ℝ
      (Set.finite_range (tangentCoordinateFeatureL2 fixed entry))
  have hrange : K.toLinearMap.range ≤ U := by
    intro y hy
    obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hy
    exact normalizedL2TangentOperator_mem_l2TangentCoordinateSpan fixed entry x
  letI : FiniteDimensional ℝ K.toLinearMap.range :=
    Submodule.finiteDimensional_of_le hrange
  exact finiteRangeSmoothSpectralMultiplierCLM K
    (normalizedL2TangentOperator_isSelfAdjoint fixed entry) chi mu

/-- The bundled and pointwise smooth low filters have the same action. -/
theorem normalizedTangentSmoothSpectralLowFilterCLM_apply
    {n r : ℕ} (fixed : FixedParameters n r)
    (entry : TrainableParameters n r) (chi : ℝ → ℝ) (mu : ℝ) (f :
      Lp ℝ 2 normalizedIntervalMeasure) :
    normalizedTangentSmoothSpectralLowFilterCLM fixed entry chi mu f =
      normalizedTangentSmoothSpectralLowFilter fixed entry chi mu f := by
  let K := normalizedL2TangentOperator fixed entry
  let U := l2TangentCoordinateSpan fixed entry
  letI : FiniteDimensional ℝ U := by
    unfold U l2TangentCoordinateSpan
    exact FiniteDimensional.span_of_finite ℝ
      (Set.finite_range (tangentCoordinateFeatureL2 fixed entry))
  have hrange : K.toLinearMap.range ≤ U := by
    intro y hy
    obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hy
    exact normalizedL2TangentOperator_mem_l2TangentCoordinateSpan fixed entry x
  letI : FiniteDimensional ℝ K.toLinearMap.range :=
    Submodule.finiteDimensional_of_le hrange
  exact finiteRangeSmoothSpectralMultiplierCLM_apply K
    (normalizedL2TangentOperator_isSelfAdjoint fixed entry) chi mu f

/-- The bounded cutoff makes the bundled smooth tangent low filter a
contraction. -/
theorem normalizedTangentSmoothSpectralLowFilterCLM_opNorm_le_one
    {n r : ℕ} (fixed : FixedParameters n r) (entry : TrainableParameters n r)
    (chi : ℝ → ℝ) (mu : ℝ) (hmu : 0 < mu)
    (hcut : TeXSmoothSpectralCutoff chi) :
    ‖normalizedTangentSmoothSpectralLowFilterCLM fixed entry chi mu‖ ≤ 1 := by
  let K := normalizedL2TangentOperator fixed entry
  let U := l2TangentCoordinateSpan fixed entry
  let : FiniteDimensional ℝ U := by
    unfold U l2TangentCoordinateSpan
    exact FiniteDimensional.span_of_finite ℝ
      (Set.finite_range (tangentCoordinateFeatureL2 fixed entry))
  have hrange : K.toLinearMap.range ≤ U := by
    intro y hy
    obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hy
    exact normalizedL2TangentOperator_mem_l2TangentCoordinateSpan fixed entry x
  let : FiniteDimensional ℝ K.toLinearMap.range :=
    Submodule.finiteDimensional_of_le hrange
  have hzero : chi 0 = 1 := by
    exact hcut.one_below_one 0 le_rfl (by norm_num)
  simpa only [normalizedTangentSmoothSpectralLowFilterCLM, K] using
    finiteRangeSmoothSpectralMultiplierCLM_opNorm_le_one K
      (normalizedL2TangentOperator_isSelfAdjoint fixed entry)
      (normalizedL2TangentOperator_quadratic_nonneg fixed entry)
      chi hzero (fun t ht ↦ hcut.bounded t ht) hmu

/-- The bounded, compactly supported cutoff contract implies the scalar
resolvent domination `chi(t)^2 ≤ 3/(1+t)` used by the finite-rank filter
estimate. -/
theorem TeXSmoothSpectralCutoff.squared_le_three_div_one_add
    {chi : ℝ → ℝ} (hcut : TeXSmoothSpectralCutoff chi)
    {t : ℝ} (ht : 0 ≤ t) : chi t ^ 2 ≤ 3 / (1 + t) := by
  by_cases htop : t < 2
  · have hrange := hcut.bounded t ht
    have hchiSq : chi t ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg (chi t - 1)]
    have hdenom : 0 < 1 + t := by linarith
    have hscalar : 1 ≤ 3 / (1 + t) := by
      apply (le_div_iff₀ hdenom).2
      linarith
    exact hchiSq.trans hscalar
  · rw [hcut.zero_above_two t (le_of_not_gt htop)]
    have hdenom : 0 ≤ 1 + t := by linarith
    simpa using div_nonneg (by norm_num : (0 : ℝ) ≤ 3) hdenom

/-- The manuscript smooth filter's squared norm is controlled by the
positive-resolvent quadratic form of the normalized entry tangent operator.
This is the pointwise bridge used to import the strict-reference entry ridge. -/
theorem normalizedTangentSmoothSpectralLowFilter_sq_norm_le_resolvent_quadratic
    {n r : ℕ} (fixed : FixedParameters n r) (entry : TrainableParameters n r)
    (chi : ℝ → ℝ) (hcut : TeXSmoothSpectralCutoff chi)
    {mu : ℝ} (hmu : 0 < mu) (f : Lp ℝ 2 normalizedIntervalMeasure) :
    ‖normalizedTangentSmoothSpectralLowFilter fixed entry chi mu f‖ ^ 2 ≤
      3 * mu * inner ℝ
        (positiveRidgeResolvent (normalizedL2TangentOperator fixed entry)
          (normalizedL2TangentOperator_quadratic_nonneg fixed entry) hmu f) f := by
  let K := normalizedL2TangentOperator fixed entry
  let U := l2TangentCoordinateSpan fixed entry
  letI : FiniteDimensional ℝ U := by
    unfold U l2TangentCoordinateSpan
    exact FiniteDimensional.span_of_finite ℝ
      (Set.finite_range (tangentCoordinateFeatureL2 fixed entry))
  have hrange : K.toLinearMap.range ≤ U := by
    intro y hy
    obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hy
    exact normalizedL2TangentOperator_mem_l2TangentCoordinateSpan fixed entry x
  letI : FiniteDimensional ℝ K.toLinearMap.range :=
    Submodule.finiteDimensional_of_le hrange
  have hchiZero : chi 0 = 1 := by
    exact hcut.one_below_one 0 (by norm_num) (by norm_num)
  have hchiBound : ∀ t : ℝ, 0 ≤ t → chi t ^ 2 ≤ 3 / (1 + t) := by
    intro t ht
    exact hcut.squared_le_three_div_one_add ht
  simpa only [K, normalizedTangentSmoothSpectralLowFilter] using
    finiteRangeSmoothSpectralMultiplier_sq_norm_le_resolvent_quadratic
      K (normalizedL2TangentOperator_isSelfAdjoint fixed entry)
      (normalizedL2TangentOperator_quadratic_nonneg fixed entry)
      chi hchiZero hchiBound hmu f

/-- Scalar form of the manuscript's high/low spectral split.  Below
`3 mu / 2`, the prescribed cutoff is at least one half; above it, the
quadratic form itself pays the threshold. -/
private theorem tex_smooth_cutoff_scalar_split (chi : ℝ → ℝ)
    (hcut : TeXSmoothSpectralCutoff chi) {mu kappa : ℝ}
    (hmu : 0 < mu) (hkappa : 0 ≤ kappa) :
    3 * mu / 2 ≤ kappa + 6 * mu * chi (kappa / mu) ^ 2 := by
  by_cases hhigh : 3 * mu / 2 ≤ kappa
  · nlinarith [sq_nonneg (chi (kappa / mu))]
  · have hratio_nonneg : 0 ≤ kappa / mu := div_nonneg hkappa hmu.le
    have hratio_lt : kappa / mu < 3 / 2 := by
      apply (div_lt_iff₀ hmu).2
      nlinarith
    have hchi : 1 / 2 ≤ chi (kappa / mu) := by
      by_cases hlow : kappa / mu ≤ 1
      · rw [hcut.one_below_one _ hratio_nonneg hlow]
        norm_num
      · exact hcut.half_through_three_halves _ (le_of_not_ge hlow)
          hratio_lt.le
    have hchisq : (1 / 2 : ℝ) ^ 2 ≤ chi (kappa / mu) ^ 2 := by
      nlinarith [sq_nonneg (chi (kappa / mu) - 1 / 2)]
    nlinarith

/-- Eigenbasis proof of the sharp-threshold estimate encoded by the smooth
cutoff.  The orthogonal complement of the finite range is the zero eigenspace
and is retained by `chi 0 = 1`; on the range the scalar split above is summed
over the finite orthonormal eigenbasis.  This is the reusable analytic
interface for TeX `lem: reduction i` and the later moving-kernel consumers in
`lem: decay ii/iii`. -/
private theorem finiteRangeSmoothSpectralMultiplier_energy_lower
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (K : H →L[ℝ] H) [FiniteDimensional ℝ K.toLinearMap.range]
    (hself : IsSelfAdjoint K)
    (hpositive : ∀ f : H, 0 ≤ inner ℝ (K f) f)
    (chi : ℝ → ℝ) {mu : ℝ} (hmu : 0 < mu)
    (hcut : TeXSmoothSpectralCutoff chi) (f : H) :
    3 * mu / 2 * ‖f‖ ^ 2 ≤ inner ℝ (K f) f +
      6 * mu * ‖finiteRangeSmoothSpectralMultiplier K hself chi mu f‖ ^ 2 := by
  let U := K.toLinearMap.range
  have hU : ∀ x ∈ U, K.toLinearMap x ∈ U := by
    intro x hx
    exact LinearMap.mem_range_self K.toLinearMap x
  let KU : U →L[ℝ] U := K.restrict hU
  have hKU : (KU : U →ₗ[ℝ] U).IsSymmetric := by
    change (K.toLinearMap.restrict hU).IsSymmetric
    exact hself.isSymmetric.restrict_invariant hU
  let b := hKU.eigenvectorBasis rfl
  let kappa := hKU.eigenvalues rfl
  have heigenU (i : Fin (Module.finrank ℝ U)) :
      KU (b i) = kappa i • b i := hKU.apply_eigenvectorBasis rfl i
  have hkappa (i : Fin (Module.finrank ℝ U)) : 0 ≤ kappa i := by
    have heigen : K (b i : H) = kappa i • (b i : H) :=
      congrArg Subtype.val (heigenU i)
    have hnonneg := hpositive (b i : H)
    rw [heigen, real_inner_smul_left, real_inner_self_eq_norm_sq] at hnonneg
    have hnorm : ‖(b i : H)‖ = 1 := by
      simpa only [Submodule.norm_coe] using b.orthonormal.norm_eq_one i
    simpa [hnorm] using hnonneg
  let v : U := U.orthogonalProjectionOnto f
  let q : H := Uᗮ.starProjection f
  let p : H := v
  let w : U := finiteSpectralCutoff b
    (fun i ↦ chi (kappa i / mu)) v
  let a : Fin (Module.finrank ℝ U) → ℝ := fun i ↦ inner ℝ (b i) v
  have hp : p ∈ U := v.2
  have hq : q ∈ Uᗮ := Submodule.starProjection_apply_mem Uᗮ f
  have hsplit : f = p + q := by
    dsimp [p, q, v]
    simpa only [Submodule.starProjection_apply] using
      (U.starProjection_add_starProjection_orthogonal f).symm
  have hKq : K q = 0 := by
    have hker : q ∈ K.toLinearMap.ker := by
      rw [← hself.isSymmetric.orthogonal_range]
      exact hq
    exact LinearMap.mem_ker.mp hker
  have hKp_mem : K p ∈ U := LinearMap.mem_range_self K.toLinearMap p
  have hKp_q : inner ℝ (K p) q = 0 := (U.mem_orthogonal q).mp hq (K p) hKp_mem
  have hp_q : inner ℝ p q = 0 := (U.mem_orthogonal q).mp hq p hp
  have henergy_split : inner ℝ (K f) f = inner ℝ (K p) p := by
    calc
      inner ℝ (K f) f = inner ℝ (K (p + q)) (p + q) := by rw [hsplit]
      _ = inner ℝ (K p) p + inner ℝ (K p) q +
          inner ℝ (K q) p + inner ℝ (K q) q := by
        simp only [map_add, inner_add_left, inner_add_right]
        ring
      _ = inner ℝ (K p) p := by simp [hKq, hKp_q]
  have henergy_basis : inner ℝ (K p) p =
      ∑ i, kappa i * (a i) ^ 2 := by
    change inner ℝ (KU v) v = _
    have hKU_repr : KU v = ∑ i, (kappa i * a i) • b i := by
      calc
        KU v = KU (∑ i, inner ℝ (b i) v • b i) :=
          congrArg KU (b.sum_repr' v).symm
        _ = ∑ i, (kappa i * a i) • b i := by
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro i _
          dsimp [a]
          rw [map_smul, heigenU, smul_smul]
          congr 1
          ring
    rw [hKU_repr, ← b.sum_repr' v, b.orthonormal.inner_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [starRingEnd_apply, star_trivial]
    dsimp [a]
    ring
  have hnorm_basis : ‖p‖ ^ 2 = ∑ i, (a i) ^ 2 := by
    change ‖v‖ ^ 2 = _
    rw [← real_inner_self_eq_norm_sq, ← b.sum_repr' v, b.orthonormal.inner_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [starRingEnd_apply, star_trivial]
    dsimp [a]
    ring
  have hfilter : finiteRangeSmoothSpectralMultiplier K hself chi mu f =
      (w : H) + q := by
    change (U.subtypeL
        (finiteSpectralCutoff b (fun i ↦ chi (kappa i / mu))
          (U.orthogonalProjectionOnto f))) +
        chi 0 • Uᗮ.starProjection f = (w : H) + q
    have hzero : chi 0 = 1 := hcut.one_below_one 0 (by norm_num) (by norm_num)
    rw [hzero]
    simp only [one_smul, Submodule.subtypeL_apply, w, q, v]
  have hfilter_basis : ‖(w : H)‖ ^ 2 =
      ∑ i, chi (kappa i / mu) ^ 2 * (a i) ^ 2 := by
    change ‖finiteSpectralCutoff b (fun i ↦ chi (kappa i / mu)) v‖ ^ 2 = _
    rw [← real_inner_self_eq_norm_sq, finiteSpectralCutoff,
      b.orthonormal.inner_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [starRingEnd_apply, star_trivial]
    dsimp [a]
    ring
  have hfilter_mem : (w : H) ∈ U := w.2
  have hw_q : inner ℝ (w : H) q = 0 := (U.mem_orthogonal q).mp hq (w : H) hfilter_mem
  have hnorm_split : ‖f‖ ^ 2 = ‖p‖ ^ 2 + ‖q‖ ^ 2 := by
    rw [hsplit]
    simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero p q hp_q
  have hfilter_norm_split :
      ‖finiteRangeSmoothSpectralMultiplier K hself chi mu f‖ ^ 2 =
        ‖(w : H)‖ ^ 2 + ‖q‖ ^ 2 := by
    rw [hfilter]
    simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
      (w : H) q hw_q
  have hcoeff_split :
      (3 * mu / 2) * (∑ i, (a i) ^ 2) ≤
        (∑ i, kappa i * (a i) ^ 2) +
          6 * mu * (∑ i, chi (kappa i / mu) ^ 2 * (a i) ^ 2) := by
    calc
      (3 * mu / 2) * (∑ i, (a i) ^ 2) =
          ∑ i, (3 * mu / 2) * (a i) ^ 2 := by rw [Finset.mul_sum]
      _ ≤ ∑ i, (kappa i + 6 * mu * chi (kappa i / mu) ^ 2) * (a i) ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_right
          (tex_smooth_cutoff_scalar_split chi hcut hmu (hkappa i))
          (sq_nonneg (a i))
      _ = ∑ i, (kappa i * (a i) ^ 2 +
          6 * mu * (chi (kappa i / mu) ^ 2 * (a i) ^ 2)) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = (∑ i, kappa i * (a i) ^ 2) +
          ∑ i, 6 * mu * (chi (kappa i / mu) ^ 2 * (a i) ^ 2) :=
        Finset.sum_add_distrib
      _ = (∑ i, kappa i * (a i) ^ 2) +
          6 * mu * (∑ i, chi (kappa i / mu) ^ 2 * (a i) ^ 2) := by
        rw [← Finset.mul_sum]
  have hmu_nonneg : 0 ≤ mu := hmu.le
  have hq_bound : (3 * mu / 2) * ‖q‖ ^ 2 ≤ 6 * mu * ‖q‖ ^ 2 := by
    nlinarith [sq_nonneg (‖q‖)]
  calc
    (3 * mu / 2) * ‖f‖ ^ 2 =
        (3 * mu / 2) * ‖p‖ ^ 2 + (3 * mu / 2) * ‖q‖ ^ 2 := by
          rw [hnorm_split, mul_add]
    _ ≤ inner ℝ (K p) p + 6 * mu * ‖(w : H)‖ ^ 2 +
          6 * mu * ‖q‖ ^ 2 := by
      rw [hnorm_basis, henergy_basis, hfilter_basis]
      nlinarith [hcoeff_split]
    _ ≤ inner ℝ (K f) f +
          6 * mu * ‖finiteRangeSmoothSpectralMultiplier K hself chi mu f‖ ^ 2 := by
      rw [henergy_split, hfilter_norm_split]
      ring_nf
      nlinarith [sq_nonneg (‖q‖)]

private theorem normalizedTangentSmoothSpectralLowFilter_energy_lower
    {n r : ℕ} (fixed : FixedParameters n r)
    (entry : TrainableParameters n r) (chi : ℝ → ℝ) {mu : ℝ}
    (hmu : 0 < mu) (hcut : TeXSmoothSpectralCutoff chi)
    (f : Lp ℝ 2 normalizedIntervalMeasure) :
    3 * mu / 2 * ‖f‖ ^ 2 ≤
      inner ℝ (normalizedL2TangentOperator fixed entry f) f +
        6 * mu * ‖normalizedTangentSmoothSpectralLowFilter
          fixed entry chi mu f‖ ^ 2 := by
  let K := normalizedL2TangentOperator fixed entry
  let U := l2TangentCoordinateSpan fixed entry
  letI : FiniteDimensional ℝ U := by
    unfold U l2TangentCoordinateSpan
    exact FiniteDimensional.span_of_finite ℝ
      (Set.finite_range (tangentCoordinateFeatureL2 fixed entry))
  have hrange : K.toLinearMap.range ≤ U := by
    intro y hy
    obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hy
    exact normalizedL2TangentOperator_mem_l2TangentCoordinateSpan fixed entry x
  letI : FiniteDimensional ℝ K.toLinearMap.range :=
    Submodule.finiteDimensional_of_le hrange
  have hsplit := finiteRangeSmoothSpectralMultiplier_energy_lower K
    (normalizedL2TangentOperator_isSelfAdjoint fixed entry)
    (normalizedL2TangentOperator_quadratic_nonneg fixed entry) chi hmu hcut f
  simpa only [K, normalizedTangentSmoothSpectralLowFilter] using hsplit

/-- Smooth-`χ` version of the manuscript moving-kernel PL bridge.  It uses
the normalized tangent operator (the paper's `K₀`) and its actual spectral
multiplier; its hypotheses are the relative low-residual and one-eighth
operator-drift margins from TeX `lem: reduction i`.  The recurrence/capture
lemmas in `lem: decay ii/iii` are the intended consumers. -/
theorem populationGradient_pl_of_smoothSpectralLowFilter_and_movingKernel
    {n r : ℕ} (fixed : FixedParameters n r) (target : RealTrigPolynomial)
    (entry parameters : TrainableParameters n r) (hn : n ≠ 0)
    {mu : ℝ} (hmu : 0 < mu) (chi : ℝ → ℝ)
    (hcut : TeXSmoothSpectralCutoff chi)
    (hmove : ‖normalizedL2TangentOperator fixed parameters -
        normalizedL2TangentOperator fixed entry‖ ≤ mu / 8)
    (hlow : ‖normalizedTangentSmoothSpectralLowFilter fixed entry chi mu
        (residualL2 fixed parameters target.continuous_eval)‖ ≤
      ‖residualL2 fixed parameters target.continuous_eval‖ / 8) :
    (n : ℝ) * mu * populationLoss fixed parameters target.eval ≤
      trainableNormSq (populationGradient fixed parameters target.eval) := by
  let e := residualL2 fixed parameters target.continuous_eval
  let K₀ := normalizedL2TangentOperator fixed entry
  let K := normalizedL2TangentOperator fixed parameters
  have hspec := normalizedTangentSmoothSpectralLowFilter_energy_lower
    fixed entry chi hmu hcut e
  have hfilter_sq :
      ‖normalizedTangentSmoothSpectralLowFilter fixed entry chi mu e‖ ^ 2 ≤
        ‖e‖ ^ 2 / 64 := by
    have hP : 0 ≤ ‖normalizedTangentSmoothSpectralLowFilter fixed entry chi mu e‖ :=
      norm_nonneg _
    have he : 0 ≤ ‖e‖ / 8 := by positivity
    have hsquare :=
      (sq_le_sq₀ hP he).2 hlow
    nlinarith [hsquare]
  have hmove_inner : inner ℝ ((K₀ - K) e) e ≤ mu / 8 * ‖e‖ ^ 2 := by
    calc
      inner ℝ ((K₀ - K) e) e ≤ ‖(K₀ - K) e‖ * ‖e‖ := real_inner_le_norm _ _
      _ ≤ ‖K₀ - K‖ * ‖e‖ ^ 2 := by
        calc
          ‖(K₀ - K) e‖ * ‖e‖ ≤ (‖K₀ - K‖ * ‖e‖) * ‖e‖ :=
            mul_le_mul_of_nonneg_right ((K₀ - K).le_opNorm e) (norm_nonneg e)
          _ = ‖K₀ - K‖ * ‖e‖ ^ 2 := by ring
      _ ≤ mu / 8 * ‖e‖ ^ 2 := by
        rw [norm_sub_rev]
        exact mul_le_mul_of_nonneg_right hmove (sq_nonneg _)
  have hdecomp : inner ℝ (K₀ e) e = inner ℝ (K e) e + inner ℝ ((K₀ - K) e) e := by
    rw [sub_apply, inner_sub_left]
    ring
  rw [hdecomp] at hspec
  have hcoercive : mu / 2 * ‖e‖ ^ 2 ≤ inner ℝ (K e) e := by
    have hfilter_charge :
        6 * mu * ‖normalizedTangentSmoothSpectralLowFilter fixed entry chi mu e‖ ^ 2 ≤
          6 * mu * (‖e‖ ^ 2 / 64) :=
      mul_le_mul_of_nonneg_left hfilter_sq (by positivity)
    nlinarith [hspec, hmove_inner, hfilter_charge]
  have hnorm : ‖e‖ ^ 2 = 2 * populationLoss fixed parameters target.eval := by
    rw [← real_inner_self_eq_norm_sq]
    exact residualL2_inner_self_eq_two_populationLoss
      fixed parameters target.continuous_eval
  have hcoercive' := hcoercive
  rw [hnorm] at hcoercive'
  have hlower : mu * populationLoss fixed parameters target.eval ≤ inner ℝ (K e) e := by
    nlinarith [hcoercive']
  exact populationGradient_pl_of_normalizedL2TangentOperator_energy_lower
    fixed parameters target.continuous_eval mu hn hlower

/-- The absolute smooth-filter threshold used in a capture argument gives
the relative hypothesis of the moving-kernel PL bridge whenever loss exceeds
`eps`; this is the thresholded form consumed by TeX `lem: decay ii/iii`. -/
theorem populationGradient_pl_above_threshold_of_smoothSpectralLowFilter
    {n r : ℕ} (fixed : FixedParameters n r) (target : RealTrigPolynomial)
    (entry parameters : TrainableParameters n r) (hn : n ≠ 0)
    {mu eps : ℝ} (hmu : 0 < mu) (heps : 0 ≤ eps)
    (habove : eps < populationLoss fixed parameters target.eval)
    (chi : ℝ → ℝ) (hcut : TeXSmoothSpectralCutoff chi)
    (hmove : ‖normalizedL2TangentOperator fixed parameters -
        normalizedL2TangentOperator fixed entry‖ ≤ mu / 8)
    (hlow : ‖normalizedTangentSmoothSpectralLowFilter fixed entry chi mu
        (residualL2 fixed parameters target.continuous_eval)‖ ≤ Real.sqrt eps / 8) :
    (n : ℝ) * mu * populationLoss fixed parameters target.eval ≤
      trainableNormSq (populationGradient fixed parameters target.eval) := by
  let e := residualL2 fixed parameters target.continuous_eval
  have hnorm : ‖e‖ ^ 2 = 2 * populationLoss fixed parameters target.eval := by
    rw [← real_inner_self_eq_norm_sq]
    exact residualL2_inner_self_eq_two_populationLoss
      fixed parameters target.continuous_eval
  have hsqrt : Real.sqrt eps ≤ ‖e‖ := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mp
    rw [Real.sq_sqrt heps, hnorm]
    linarith
  apply populationGradient_pl_of_smoothSpectralLowFilter_and_movingKernel
    fixed target entry parameters hn hmu chi hcut hmove
  exact hlow.trans (div_le_div_of_nonneg_right hsqrt (by norm_num))

/-- The quadratic form of the actual unnormalized tangent operator at the
literal residual is the four-block squared population-gradient norm. -/
theorem inner_populationL2TangentOperator_residualL2_eq_trainableNormSq
    {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) (target : RealTrigPolynomial)
    (hn : n ≠ 0) :
    inner ℝ (populationL2TangentOperator fixed parameters
        (residualL2 fixed parameters target.continuous_eval))
        (residualL2 fixed parameters target.continuous_eval) =
      trainableNormSq (populationGradient fixed parameters target.eval) := by
  rw [populationL2TangentOperator_eq_finiteRankL2EnergyOperator
    fixed parameters hn]
  rw [inner_finiteRankL2EnergyOperator_apply]
  exact sum_sq_inner_tangentCoordinateFeatureL2_residualL2_eq_trainableNormSq
    fixed parameters target.continuous_eval

/-- The `1/8` moving-kernel and low-residual margins give the actual
manuscript-scale PL inequality at any iterate. -/
theorem populationGradient_pl_of_positiveRidgeLowFilter_and_movingKernel
    {n r : ℕ} (fixed : FixedParameters n r) (target : RealTrigPolynomial)
    (entry parameters : TrainableParameters n r)
    (hn : n ≠ 0) {mu : ℝ} (hmu : 0 < mu)
    (hmove : ‖populationL2TangentOperator fixed parameters -
        populationL2TangentOperator fixed entry‖ ≤ (n : ℝ) * mu / 8)
    (hlow : ‖positiveRidgeLowFilter
        (populationL2TangentOperator fixed entry)
        (populationL2TangentOperator_quadratic_nonneg fixed entry)
        (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hmu)
        (residualL2 fixed parameters target.continuous_eval)‖ ≤
      ‖residualL2 fixed parameters target.continuous_eval‖ / 8) :
    (n : ℝ) * mu * populationLoss fixed parameters target.eval ≤
      trainableNormSq (populationGradient fixed parameters target.eval) := by
  let e := residualL2 fixed parameters target.continuous_eval
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hcoercive := positiveRidgeLowFilter_moving_coercive
    (populationL2TangentOperator fixed entry)
    (populationL2TangentOperator fixed parameters)
    (populationL2TangentOperator_isSelfAdjoint fixed entry)
    (populationL2TangentOperator_quadratic_nonneg fixed entry)
    (mul_pos hnpos hmu) hmove e hlow
  have hnorm : ‖e‖ ^ 2 = 2 * populationLoss fixed parameters target.eval := by
    rw [← real_inner_self_eq_norm_sq]
    exact residualL2_inner_self_eq_two_populationLoss
      fixed parameters target.continuous_eval
  rw [hnorm, inner_populationL2TangentOperator_residualL2_eq_trainableNormSq
    fixed parameters target hn] at hcoercive
  nlinarith

/-- The absolute low-filter threshold used in a capture argument is enough
for the relative form above whenever the current loss exceeds `eps`. -/
theorem populationGradient_pl_above_threshold_of_positiveRidgeLowFilter
    {n r : ℕ} (fixed : FixedParameters n r) (target : RealTrigPolynomial)
    (entry parameters : TrainableParameters n r)
    (hn : n ≠ 0) {mu eps : ℝ} (hmu : 0 < mu) (heps : 0 ≤ eps)
    (habove : eps < populationLoss fixed parameters target.eval)
    (hmove : ‖populationL2TangentOperator fixed parameters -
        populationL2TangentOperator fixed entry‖ ≤ (n : ℝ) * mu / 8)
    (hlow : ‖positiveRidgeLowFilter
        (populationL2TangentOperator fixed entry)
        (populationL2TangentOperator_quadratic_nonneg fixed entry)
        (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hmu)
        (residualL2 fixed parameters target.continuous_eval)‖ ≤
      Real.sqrt eps / 8) :
    (n : ℝ) * mu * populationLoss fixed parameters target.eval ≤
      trainableNormSq (populationGradient fixed parameters target.eval) := by
  let e := residualL2 fixed parameters target.continuous_eval
  have hnorm : ‖e‖ ^ 2 = 2 * populationLoss fixed parameters target.eval := by
    rw [← real_inner_self_eq_norm_sq]
    exact residualL2_inner_self_eq_two_populationLoss
      fixed parameters target.continuous_eval
  have hsqrt : Real.sqrt eps ≤ ‖e‖ := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mp
    rw [Real.sq_sqrt heps, hnorm]
    linarith
  apply populationGradient_pl_of_positiveRidgeLowFilter_and_movingKernel
    fixed target entry parameters hn hmu hmove
  exact hlow.trans (div_le_div_of_nonneg_right hsqrt (by norm_num))

#print axioms inner_populationL2TangentOperator_residualL2_eq_trainableNormSq
#print axioms normalizedTangentSmoothSpectralLowFilterCLM_apply
#print axioms TeXSmoothSpectralCutoff.squared_le_three_div_one_add
#print axioms normalizedTangentSmoothSpectralLowFilter_sq_norm_le_resolvent_quadratic
#print axioms populationGradient_pl_of_smoothSpectralLowFilter_and_movingKernel
#print axioms populationGradient_pl_above_threshold_of_smoothSpectralLowFilter
#print axioms populationGradient_pl_of_positiveRidgeLowFilter_and_movingKernel
#print axioms populationGradient_pl_above_threshold_of_positiveRidgeLowFilter

end

end MMNNTrain
