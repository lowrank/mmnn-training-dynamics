import MMNNTrain.InitializationFrozenHiddenTaylorConditionalReferenceCosineFiveRowMinorEndpointMargin
import MMNNTrain.InitializationNonAmplitudeContinuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
Joint compact-chart uniformization for the literal reference-cosine five-row
minor.  The environment and the two compactified chord endpoints are treated
as one finite-dimensional parameter.  Thus a pointwise determinant floor on a
compact environment event and the closed endpoint square gives one common
fifth-singular-value margin.

This is the deterministic compactness part of the manuscript's fifth-margin
argument.  It deliberately does not assert a probability estimate for the
pointwise determinant premise.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

private theorem continuous_uncurry_uniformFixedBlock_innerKernelCompactifiedChord_joint
    (n r : ℕ) :
    Continuous (fun pu : UniformFixedBlock n × (ℝ × ℝ × ℝ) ↦
      innerKernelCompactifiedChord
        (fixedParametersOfUniformFixedBlock (r := r) pu.1)
        pu.2.1 pu.2.2.1 pu.2.2.2) := by
  have hblock : Continuous (fun ptu : (UniformFixedBlock n × (ℝ × ℝ × ℝ)) × ℝ ↦
      ptu.1.1) :=
    continuous_fst.comp continuous_fst
  have hparameters : Continuous (fun ptu : (UniformFixedBlock n × (ℝ × ℝ × ℝ)) × ℝ ↦
      ptu.1.2) :=
    continuous_snd.comp continuous_fst
  have hfrequency (j : Fin n) :
      Continuous (fun ptu : (UniformFixedBlock n × (ℝ × ℝ × ℝ)) × ℝ ↦
        ptu.1.1.1 j) :=
    (continuous_apply j).comp (continuous_fst.comp hblock)
  have hphase (j : Fin n) :
      Continuous (fun ptu : (UniformFixedBlock n × (ℝ × ℝ × ℝ)) × ℝ ↦
        ptu.1.1.2.1 j) :=
    (continuous_apply j).comp ((continuous_fst.comp continuous_snd).comp hblock)
  have hx : Continuous (fun ptu : (UniformFixedBlock n × (ℝ × ℝ × ℝ)) × ℝ ↦
      ptu.1.2.1) :=
    continuous_fst.comp hparameters
  have hy : Continuous (fun ptu : (UniformFixedBlock n × (ℝ × ℝ × ℝ)) × ℝ ↦
      ptu.1.2.2.1) :=
    (continuous_fst.comp continuous_snd).comp hparameters
  have hz : Continuous (fun ptu : (UniformFixedBlock n × (ℝ × ℝ × ℝ)) × ℝ ↦
      ptu.1.2.2.2) :=
    (continuous_snd.comp continuous_snd).comp hparameters
  have ht : Continuous (fun ptu : (UniformFixedBlock n × (ℝ × ℝ × ℝ)) × ℝ ↦ ptu.2) :=
    continuous_snd
  have hpoint : Continuous (fun ptu : (UniformFixedBlock n × (ℝ × ℝ × ℝ)) × ℝ ↦
      ptu.1.2.2.1 + ptu.2 * (ptu.1.2.1 - ptu.1.2.2.1)) :=
    hy.add (ht.mul (hx.sub hy))
  have hderivative : Continuous (fun ptu :
      (UniformFixedBlock n × (ℝ × ℝ × ℝ)) × ℝ ↦
      innerKernelLeftDerivative
        (fixedParametersOfUniformFixedBlock (r := r) ptu.1.1)
        (ptu.1.2.2.1 + ptu.2 * (ptu.1.2.1 - ptu.1.2.2.1)) ptu.1.2.2.2) := by
    unfold innerKernelLeftDerivative
    apply continuous_const.mul
    apply continuous_finsetSum
    intro j _
    exact ((hfrequency j).mul
      (Real.continuous_cos.comp ((hfrequency j).mul hpoint |>.add (hphase j)))).mul
      (Real.continuous_sin.comp ((hfrequency j).mul hz |>.add (hphase j)))
  have hintegral : Continuous (fun pu : UniformFixedBlock n × (ℝ × ℝ × ℝ) ↦
      ∫ t in Icc (0 : ℝ) 1,
        innerKernelLeftDerivative
          (fixedParametersOfUniformFixedBlock (r := r) pu.1)
          (pu.2.2.1 + t * (pu.2.1 - pu.2.2.1)) pu.2.2.2) :=
    continuous_parametric_integral_of_continuous hderivative isCompact_Icc
  apply hintegral.congr
  intro pu
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact
    (innerKernelCompactifiedChord_eq_integral
      (fixedParametersOfUniformFixedBlock (r := r) pu.1) pu.2.1 pu.2.2.1 pu.2.2.2).symm

private theorem continuous_uncurry_nonAmplitudeEnvironmentCompactifiedChordSection_joint
    (n r : ℕ) :
    Continuous (fun et : (NonAmplitudeEnvironment n r × (ℝ × ℝ)) × Set.Icc (-1 : ℝ) 1 ↦
      nonAmplitudeEnvironmentCompactifiedChordSection n r et.1.2.1 et.1.2.2 et.1.1 et.2) := by
  let g : (NonAmplitudeEnvironment n r × (ℝ × ℝ)) × Set.Icc (-1 : ℝ) 1 →
      UniformFixedBlock n × (ℝ × ℝ × ℝ) := fun et ↦
    (uniformFixedBlockFromOuterWeightMatrixEnvironment n r
      (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r et.1.1)),
      (et.1.2.1, et.1.2.2, (et.2 : ℝ)))
  have he : Continuous (fun et :
      (NonAmplitudeEnvironment n r × (ℝ × ℝ)) × Set.Icc (-1 : ℝ) 1 ↦ et.1.1) :=
    continuous_fst.comp continuous_fst
  have hxy : Continuous (fun et :
      (NonAmplitudeEnvironment n r × (ℝ × ℝ)) × Set.Icc (-1 : ℝ) 1 ↦ et.1.2) :=
    continuous_snd.comp continuous_fst
  have hfixed : Continuous (fun et :
      (NonAmplitudeEnvironment n r × (ℝ × ℝ)) × Set.Icc (-1 : ℝ) 1 ↦
      uniformFixedBlockFromOuterWeightMatrixEnvironment n r
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r et.1.1))) :=
    (continuous_uniformFixedBlockFromOuterWeightMatrixEnvironment n r).comp
      (((continuous_outerWeightMatrixEnvironmentTuple n r).comp
        (continuous_nonAmplitudeEnvironmentLift n r)).comp he)
  have hg : Continuous g := by
    exact hfixed.prodMk
      ((continuous_fst.comp hxy).prodMk
        ((continuous_snd.comp hxy).prodMk (continuous_subtype_val.comp continuous_snd)))
  unfold nonAmplitudeEnvironmentCompactifiedChordSection
    outerWeightMatrixEnvironmentCompactifiedChordSection
  change Continuous ((fun pu : UniformFixedBlock n × (ℝ × ℝ × ℝ) ↦
    innerKernelCompactifiedChord
      (fixedParametersOfUniformFixedBlock (r := r) pu.1)
      pu.2.1 pu.2.2.1 pu.2.2.2) ∘ g)
  exact (continuous_uncurry_uniformFixedBlock_innerKernelCompactifiedChord_joint n r).comp hg

private theorem continuous_uncurry_frozenHiddenTaylorConditionalChordSineSection_joint
    {n r M : ℕ} (k : Fin n) :
    Continuous (fun et : (NonAmplitudeEnvironment n r × (ℝ × ℝ)) × Set.Icc (-1 : ℝ) 1 ↦
      frozenHiddenTaylorConditionalSineSection n r M et.1.1
        (nonAmplitudeEnvironmentCompactifiedChordSection n r et.1.2.1 et.1.2.2 et.1.1) k et.2) := by
  unfold frozenHiddenTaylorConditionalSineSection
  let data := fun e : NonAmplitudeEnvironment n r ↦
    (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e),
      initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e))
  have hdata : Continuous data := continuous_nonAmplitudeEnvironmentOuterWeightData n r
  have he : Continuous (fun et :
      (NonAmplitudeEnvironment n r × (ℝ × ℝ)) × Set.Icc (-1 : ℝ) 1 ↦ et.1.1) :=
    continuous_fst.comp continuous_fst
  have hsine : Continuous (fun et :
      (NonAmplitudeEnvironment n r × (ℝ × ℝ)) × Set.Icc (-1 : ℝ) 1 ↦
      outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M
        (data et.1.1).1 (data et.1.1).2 k et.2) := by
    change Continuous ((fun eat :
      (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) × ℝ ↦
      outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M
        eat.1.1 eat.1.2 k eat.2) ∘
      fun et : (NonAmplitudeEnvironment n r × (ℝ × ℝ)) × Set.Icc (-1 : ℝ) 1 ↦
        (data et.1.1, (et.2 : ℝ)))
    exact (continuous_uncurry_outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature
      n r M k).comp ((hdata.comp he).prodMk (continuous_subtype_val.comp continuous_snd))
  exact hsine.mul
    (continuous_uncurry_nonAmplitudeEnvironmentCompactifiedChordSection_joint n r)

private theorem frozenHiddenTaylorConditionalChordSineSectionL2_eq_parametricL2Icc_joint
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (x y : ℝ) (k : Fin n) :
    frozenHiddenTaylorConditionalSineSectionL2 n r M e
      (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
      (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) k =
      parametricL2Icc
        (fun et : (NonAmplitudeEnvironment n r × (ℝ × ℝ)) × Set.Icc (-1 : ℝ) 1 ↦
          frozenHiddenTaylorConditionalSineSection n r M et.1.1
            (nonAmplitudeEnvironmentCompactifiedChordSection n r et.1.2.1 et.1.2.2 et.1.1) k et.2)
        (continuous_uncurry_frozenHiddenTaylorConditionalChordSineSection_joint k)
        (e, (x, y)) := by
  rw [Lp.ext_iff]
  filter_upwards [
    frozenHiddenTaylorConditionalSineSectionL2_coeFn_ae n r M e
      (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
      (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) k,
    parametricL2Icc_coeFn_ae_eq_of_eq_on_sourceIcc
      (fun et : (NonAmplitudeEnvironment n r × (ℝ × ℝ)) × Set.Icc (-1 : ℝ) 1 ↦
        frozenHiddenTaylorConditionalSineSection n r M et.1.1
          (nonAmplitudeEnvironmentCompactifiedChordSection n r et.1.2.1 et.1.2.2 et.1.1) k et.2)
      (continuous_uncurry_frozenHiddenTaylorConditionalChordSineSection_joint k)
      (fun exy t ↦ frozenHiddenTaylorConditionalSineSection n r M exy.1
        (nonAmplitudeEnvironmentCompactifiedChordSection n r exy.2.1 exy.2.2 exy.1) k t)
      (by intro _ _ _; rfl) (e, (x, y))] with t hsection hlift
  rw [hsection, hlift]

/-- The frozen sine section is jointly continuous in the full non-amplitude
environment and the two compactified chord endpoints as a normalized-source
`L²` vector. -/
theorem continuous_frozenHiddenTaylorConditionalChordSineSectionL2_joint
    {n r M : ℕ} (k : Fin n) :
    Continuous (fun exy : NonAmplitudeEnvironment n r × (ℝ × ℝ) ↦
      frozenHiddenTaylorConditionalSineSectionL2 n r M exy.1
        (nonAmplitudeEnvironmentCompactifiedChordSection n r exy.2.1 exy.2.2 exy.1)
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r exy.2.1 exy.2.2 exy.1)
        k) := by
  have heq : (fun exy : NonAmplitudeEnvironment n r × (ℝ × ℝ) ↦
      frozenHiddenTaylorConditionalSineSectionL2 n r M exy.1
        (nonAmplitudeEnvironmentCompactifiedChordSection n r exy.2.1 exy.2.2 exy.1)
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r exy.2.1 exy.2.2 exy.1) k) =
      parametricL2Icc
        (fun et : (NonAmplitudeEnvironment n r × (ℝ × ℝ)) × Set.Icc (-1 : ℝ) 1 ↦
          frozenHiddenTaylorConditionalSineSection n r M et.1.1
            (nonAmplitudeEnvironmentCompactifiedChordSection n r et.1.2.1 et.1.2.2 et.1.1) k et.2)
        (continuous_uncurry_frozenHiddenTaylorConditionalChordSineSection_joint k) := by
    funext exy
    exact frozenHiddenTaylorConditionalChordSineSectionL2_eq_parametricL2Icc_joint
      exy.1 exy.2.1 exy.2.2 k
  rw [heq]
  exact continuous_parametricL2Icc _
    (continuous_uncurry_frozenHiddenTaylorConditionalChordSineSection_joint k)

private theorem continuous_frozenHiddenTaylorConditionalAllCosineResidualAnalysisMatrix_joint
    {n r M : ℕ} :
    Continuous (fun exy : NonAmplitudeEnvironment n r × (ℝ × ℝ) ↦
      frozenHiddenTaylorConditionalAllCosineResidualAnalysisMatrix
        (n := n) (r := r) (M := M) exy.1
        (nonAmplitudeEnvironmentCompactifiedChordSection n r exy.2.1 exy.2.2 exy.1)
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r exy.2.1 exy.2.2 exy.1)) := by
  apply continuous_matrix
  intro i k
  unfold frozenHiddenTaylorConditionalAllCosineResidualAnalysisMatrix
  exact ((continuous_const.mul continuous_const).mul continuous_const).mul
    (((continuous_frozenHiddenTaylorConditionalCosineFeatureL2 (n := n) (r := r) (M := M) i).comp
      continuous_fst).inner
      (continuous_frozenHiddenTaylorConditionalChordSineSectionL2_joint
        (n := n) (r := r) (M := M) k))

/-- The literal selected five-row cosine--sine analysis matrix is jointly
continuous in the environment and compactified chord endpoints. -/
theorem continuous_frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix_joint
    {n r M : ℕ} (s : Fin 5 → Fin n) :
    Continuous (fun exy : NonAmplitudeEnvironment n r × (ℝ × ℝ) ↦
      frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix
        (n := n) (r := r) (M := M) exy.1
        (nonAmplitudeEnvironmentCompactifiedChordSection n r exy.2.1 exy.2.2 exy.1)
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r exy.2.1 exy.2.2 exy.1)
        s) := by
  simpa only [frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix,
    Matrix.submatrix_apply, id_eq] using
    (continuous_frozenHiddenTaylorConditionalAllCosineResidualAnalysisMatrix_joint
      (n := n) (r := r) (M := M)).matrix_submatrix s id

/-- The selected row-Gram determinant is jointly continuous in the environment
and the two compactified chord endpoints. -/
theorem continuous_frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram_det_joint
    {n r M : ℕ} (s : Fin 5 → Fin n) :
    Continuous (fun exy : NonAmplitudeEnvironment n r × (ℝ × ℝ) ↦
      (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
        (n := n) (r := r) (M := M) exy.1
        (nonAmplitudeEnvironmentCompactifiedChordSection n r exy.2.1 exy.2.2 exy.1)
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r exy.2.1 exy.2.2 exy.1)
        s).det) := by
  unfold frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
  exact (continuous_frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix_joint
    (n := n) (r := r) (M := M) s |>.matrix_mul
      (continuous_frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix_joint
        (n := n) (r := r) (M := M) s).matrix_transpose).matrix_det

/-- Pointwise positivity of one selected determinant on a compact environment
event and the closed endpoint square gives a common fifth singular-value
margin. -/
theorem
    exists_pos_uniform_frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMargin_on_compact_endpoints
    {n r M : ℕ} (hn : n ≠ 0) (K : Set (NonAmplitudeEnvironment n r))
    (hK : IsCompact K) (hKne : K.Nonempty) (s : Fin 5 → Fin n)
    (hfrequency : ∀ e ∈ K, e ∈ nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r)
    (hdet : ∀ e ∈ K, ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
      0 < (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
        (n := n) (r := r) (M := M) e
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) s).det) :
    ∃ sigma > 0, ∀ e ∈ K, ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
      sigma ≤ LinearMap.singularValues
        (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMap
          (n := n) (r := r) (M := M) e
          (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
          (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) s) 4 := by
  let E : Set (NonAmplitudeEnvironment n r × (ℝ × ℝ)) :=
    K ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
  let D : NonAmplitudeEnvironment n r × (ℝ × ℝ) → ℝ := fun exy ↦
    (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
      (n := n) (r := r) (M := M) exy.1
      (nonAmplitudeEnvironmentCompactifiedChordSection n r exy.2.1 exy.2.2 exy.1)
      (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r exy.2.1 exy.2.2 exy.1) s).det
  have hE : IsCompact E := hK.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨e0, he0⟩ := hKne
  have hEne : E.Nonempty := ⟨(e0, (0, 0)), ⟨he0, ⟨by norm_num, by norm_num⟩⟩⟩
  have hDcont : Continuous D := by
    simpa only [D] using
      continuous_frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram_det_joint
        (n := n) (r := r) (M := M) s
  obtain ⟨exy0, hexy0, hmin⟩ := hE.exists_isMinOn hEne hDcont.continuousOn
  have hDpos : 0 < D exy0 := hdet exy0.1 hexy0.1 exy0.2.1 hexy0.2.1 exy0.2.2 hexy0.2.2
  let traceCap : ℝ := 5 / (n : ℝ)
  have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have htraceCap : 0 < traceCap := div_pos (by norm_num) hnpos
  have hratio : 0 < D exy0 / traceCap ^ 4 := div_pos hDpos (pow_pos htraceCap _)
  refine ⟨Real.sqrt (D exy0 / traceCap ^ 4), Real.sqrt_pos.2 hratio, ?_⟩
  intro e he x hx y hy
  apply
    frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMap_singularValue_four_lower_of_det_trace
      e (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
      (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) s hDpos
  · change D exy0 ≤ D (e, (x, y))
    exact hmin ⟨he, ⟨hx, hy⟩⟩
  · simpa only [traceCap] using
      trace_referenceCosineFiveRowMinorGram_compactifiedChordSection_le_five_div
        hn e x y s (hfrequency e he)
  · exact htraceCap
  · exact Real.sqrt_pos.2 hratio
  · exact le_of_eq (Real.sq_sqrt (le_of_lt hratio))

/-- On a compact environment chart and the compactified endpoint square, a
positive minor may be selected separately at each point while retaining one
common determinant floor. -/
theorem
    exists_pos_uniform_frozenHiddenTaylorConditionalReferenceCosineAdaptiveFiveRowMinor_on_compact_endpoints
    {n r M : ℕ} (K : Set (NonAmplitudeEnvironment n r))
    (hK : IsCompact K) (hKne : K.Nonempty)
    (hdet : ∀ e ∈ K, ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
      ∃ s : Fin 5 → Fin n, Function.Injective s ∧
        0 < (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
          (n := n) (r := r) (M := M) e
          (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
          (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) s).det) :
    ∃ delta > 0, ∀ e ∈ K, ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
      ∃ s : Fin 5 → Fin n, Function.Injective s ∧
        delta ≤ (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
          (n := n) (r := r) (M := M) e
          (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
          (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) s).det := by
  classical
  let E : Set (NonAmplitudeEnvironment n r × (ℝ × ℝ)) :=
    K ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
  obtain ⟨e1, he1⟩ := hKne
  have hE : IsCompact E := hK.prod (isCompact_Icc.prod isCompact_Icc)
  have hEne : E.Nonempty := ⟨(e1, (0, 0)), ⟨he1, ⟨by norm_num, by norm_num⟩⟩⟩
  let S : Finset {s : Fin 5 → Fin n // Function.Injective s} := Finset.univ
  obtain ⟨s1, hs1, _⟩ := hdet e1 he1 0 (by norm_num) 0 (by norm_num)
  let t1 : {s : Fin 5 → Fin n // Function.Injective s} := ⟨s1, hs1⟩
  have hSne : S.Nonempty := ⟨t1, Finset.mem_univ _⟩
  let D : {s : Fin 5 → Fin n // Function.Injective s} →
      NonAmplitudeEnvironment n r × (ℝ × ℝ) → ℝ := fun s exy ↦
    (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
      (n := n) (r := r) (M := M) exy.1
      (nonAmplitudeEnvironmentCompactifiedChordSection n r exy.2.1 exy.2.2 exy.1)
      (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r exy.2.1 exy.2.2 exy.1)
      s.1).det
  let F : NonAmplitudeEnvironment n r × (ℝ × ℝ) → ℝ := fun exy ↦
    S.sup' hSne fun s ↦ D s exy
  have hDcont (s : {s : Fin 5 → Fin n // Function.Injective s}) : Continuous (D s) := by
    simpa only [D] using
      continuous_frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram_det_joint
        (n := n) (r := r) (M := M) s.1
  have hFcont : Continuous F := by
    simpa only [F] using Continuous.finset_sup'_apply hSne (fun s _ ↦ hDcont s)
  obtain ⟨exy0, hexy0, hmin⟩ := hE.exists_isMinOn hEne hFcont.continuousOn
  obtain ⟨s0, hs0, hD0pos⟩ :=
    hdet exy0.1 hexy0.1 exy0.2.1 hexy0.2.1 exy0.2.2 hexy0.2.2
  let t0 : {s : Fin 5 → Fin n // Function.Injective s} := ⟨s0, hs0⟩
  have ht0 : t0 ∈ S := Finset.mem_univ _
  have hF0pos : 0 < F exy0 := by
    have hle : D t0 exy0 ≤ F exy0 := Finset.le_sup' (fun s ↦ D s exy0) ht0
    exact lt_of_lt_of_le (by simpa only [D, t0] using hD0pos) hle
  refine ⟨F exy0, hF0pos, ?_⟩
  intro e he x hx y hy
  obtain ⟨t, ht, hFt⟩ := Finset.exists_mem_eq_sup' hSne (fun s ↦ D s (e, (x, y)))
  refine ⟨t.1, t.2, ?_⟩
  calc
    F exy0 ≤ F (e, (x, y)) := hmin ⟨he, ⟨hx, hy⟩⟩
    _ = D t (e, (x, y)) := hFt

/-- The adaptive compact-chart determinant floor and the standard trace bound
give a common singular-value margin, although the selected rows may vary with
the environment and chord endpoints. -/
theorem
    exists_pos_uniform_frozenHiddenTaylorConditionalReferenceCosineAdaptiveFiveRowMinorSingularMargin_on_compact_endpoints
    {n r M : ℕ} (hn : n ≠ 0) (K : Set (NonAmplitudeEnvironment n r))
    (hK : IsCompact K) (hKne : K.Nonempty)
    (hfrequency : ∀ e ∈ K, e ∈ nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r)
    (hdet : ∀ e ∈ K, ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
      ∃ s : Fin 5 → Fin n, Function.Injective s ∧
        0 < (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
          (n := n) (r := r) (M := M) e
          (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
          (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) s).det) :
    ∃ sigma > 0, ∀ e ∈ K, ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
      ∃ s : Fin 5 → Fin n, Function.Injective s ∧
        sigma ≤ LinearMap.singularValues
          (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMap
            (n := n) (r := r) (M := M) e
            (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
            (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) s) 4 := by
  obtain ⟨delta, hdelta, hminor⟩ :=
    exists_pos_uniform_frozenHiddenTaylorConditionalReferenceCosineAdaptiveFiveRowMinor_on_compact_endpoints
      K hK hKne hdet
  let traceCap : ℝ := 5 / (n : ℝ)
  have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have htraceCap : 0 < traceCap := div_pos (by norm_num) hnpos
  have hratio : 0 < delta / traceCap ^ 4 := div_pos hdelta (pow_pos htraceCap _)
  refine ⟨Real.sqrt (delta / traceCap ^ 4), Real.sqrt_pos.2 hratio, ?_⟩
  intro e he x hx y hy
  obtain ⟨s, hs, hsdet⟩ := hminor e he x hx y hy
  refine ⟨s, hs, ?_⟩
  apply
    frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMap_singularValue_four_lower_of_det_trace
      e (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
      (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) s hdelta hsdet
  · simpa only [traceCap] using
      trace_referenceCosineFiveRowMinorGram_compactifiedChordSection_le_five_div
        hn e x y s (hfrequency e he)
  · exact htraceCap
  · exact Real.sqrt_pos.2 hratio
  · exact le_of_eq (Real.sq_sqrt (le_of_lt hratio))

end

end MMNNTrain
