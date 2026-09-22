import MMNNTrain.InitializationFrozenHiddenTaylorConditionalReferenceCosineFiveRowMinorCompactMargin
import MMNNTrain.InnerKernelCompactifiedChordJoint
import MMNNTrain.ParametricL2Icc

/-!
Endpoint continuity and compact-chart uniformization for a literal
reference-cosine five-row minor.  This is the deterministic compactified
chord part of the manuscript's fifth-margin step: it turns pointwise
positivity on the closed endpoint square into one singular-value margin.
It does not prove that pointwise positivity or any environment tail.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

private theorem continuous_uncurry_nonAmplitudeCompactifiedChordSection_endpoints
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) :
    Continuous (fun xyt : (ℝ × ℝ) × (Set.Icc (-1 : ℝ) 1) ↦
      nonAmplitudeEnvironmentCompactifiedChordSection n r xyt.1.1 xyt.1.2 e xyt.2) := by
  unfold nonAmplitudeEnvironmentCompactifiedChordSection
    outerWeightMatrixEnvironmentCompactifiedChordSection
  let fixed := fixedParametersOfUniformFixedBlock (r := r)
    (uniformFixedBlockFromOuterWeightMatrixEnvironment n r
      (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e)))
  change Continuous ((fun xyz : ℝ × ℝ × ℝ ↦
    innerKernelCompactifiedChord fixed xyz.1 xyz.2.1 xyz.2.2) ∘
      fun xyt : (ℝ × ℝ) × (Set.Icc (-1 : ℝ) 1) ↦
        (xyt.1.1, xyt.1.2, (xyt.2 : ℝ)))
  exact (continuous_innerKernelCompactifiedChord_joint fixed).comp
    ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)))

private theorem continuous_uncurry_frozenHiddenTaylorConditionalChordSineSection_endpoints
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (k : Fin n) :
    Continuous (fun xyt : (ℝ × ℝ) × (Set.Icc (-1 : ℝ) 1) ↦
      frozenHiddenTaylorConditionalSineSection n r M e
        (nonAmplitudeEnvironmentCompactifiedChordSection n r xyt.1.1 xyt.1.2 e) k xyt.2) := by
  unfold frozenHiddenTaylorConditionalSineSection
  let data := (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e),
    initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e))
  have hsine : Continuous (fun xyt : (ℝ × ℝ) × (Set.Icc (-1 : ℝ) 1) ↦
      outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M data.1 data.2 k xyt.2) := by
    change Continuous ((fun eat :
      (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) × ℝ ↦
      outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M
        eat.1.1 eat.1.2 k eat.2) ∘
      fun xyt : (ℝ × ℝ) × (Set.Icc (-1 : ℝ) 1) ↦ (data, (xyt.2 : ℝ)))
    exact (continuous_uncurry_outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature
      n r M k).comp (continuous_const.prodMk (continuous_subtype_val.comp continuous_snd))
  exact hsine.mul
    (continuous_uncurry_nonAmplitudeCompactifiedChordSection_endpoints e)

private theorem frozenHiddenTaylorConditionalChordSineSectionL2_eq_parametricL2Icc_endpoints
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (x y : ℝ) (k : Fin n) :
    frozenHiddenTaylorConditionalSineSectionL2 n r M e
      (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
      (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) k =
      parametricL2Icc
        (fun xyt : (ℝ × ℝ) × (Set.Icc (-1 : ℝ) 1) ↦
          frozenHiddenTaylorConditionalSineSection n r M e
            (nonAmplitudeEnvironmentCompactifiedChordSection n r xyt.1.1 xyt.1.2 e) k xyt.2)
        (continuous_uncurry_frozenHiddenTaylorConditionalChordSineSection_endpoints e k)
        (x, y) := by
  rw [Lp.ext_iff]
  filter_upwards [
    frozenHiddenTaylorConditionalSineSectionL2_coeFn_ae n r M e
      (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
      (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) k,
    parametricL2Icc_coeFn_ae_eq_of_eq_on_sourceIcc
      (fun xyt : (ℝ × ℝ) × (Set.Icc (-1 : ℝ) 1) ↦
        frozenHiddenTaylorConditionalSineSection n r M e
          (nonAmplitudeEnvironmentCompactifiedChordSection n r xyt.1.1 xyt.1.2 e) k xyt.2)
      (continuous_uncurry_frozenHiddenTaylorConditionalChordSineSection_endpoints e k)
      (fun xy t ↦ frozenHiddenTaylorConditionalSineSection n r M e
        (nonAmplitudeEnvironmentCompactifiedChordSection n r xy.1 xy.2 e) k t)
      (by intro _ _ _; rfl) (x, y)] with t hsection hlift
  rw [hsection, hlift]

/-- For a frozen complete non-amplitude environment, the compactified sine
section is continuous in its two chord endpoints as an `L²` vector. -/
theorem continuous_frozenHiddenTaylorConditionalChordSineSectionL2_endpoints
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (k : Fin n) :
    Continuous (fun xy : ℝ × ℝ ↦
      frozenHiddenTaylorConditionalSineSectionL2 n r M e
        (nonAmplitudeEnvironmentCompactifiedChordSection n r xy.1 xy.2 e)
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r xy.1 xy.2 e) k) := by
  have heq : (fun xy : ℝ × ℝ ↦
      frozenHiddenTaylorConditionalSineSectionL2 n r M e
        (nonAmplitudeEnvironmentCompactifiedChordSection n r xy.1 xy.2 e)
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r xy.1 xy.2 e) k) =
      parametricL2Icc
        (fun xyt : (ℝ × ℝ) × (Set.Icc (-1 : ℝ) 1) ↦
          frozenHiddenTaylorConditionalSineSection n r M e
            (nonAmplitudeEnvironmentCompactifiedChordSection n r xyt.1.1 xyt.1.2 e) k xyt.2)
        (continuous_uncurry_frozenHiddenTaylorConditionalChordSineSection_endpoints e k) := by
    funext xy
    exact frozenHiddenTaylorConditionalChordSineSectionL2_eq_parametricL2Icc_endpoints
      e xy.1 xy.2 k
  rw [heq]
  exact continuous_parametricL2Icc _
    (continuous_uncurry_frozenHiddenTaylorConditionalChordSineSection_endpoints e k)

private theorem continuous_frozenHiddenTaylorConditionalAllCosineResidualAnalysisMatrix_endpoints
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) :
    Continuous (fun xy : ℝ × ℝ ↦
      frozenHiddenTaylorConditionalAllCosineResidualAnalysisMatrix
        (n := n) (r := r) (M := M) e
        (nonAmplitudeEnvironmentCompactifiedChordSection n r xy.1 xy.2 e)
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r xy.1 xy.2 e)) := by
  apply continuous_matrix
  intro i k
  unfold frozenHiddenTaylorConditionalAllCosineResidualAnalysisMatrix
  exact ((continuous_const.mul continuous_const).mul continuous_const).mul
    (continuous_const.inner
      (continuous_frozenHiddenTaylorConditionalChordSineSectionL2_endpoints e k))

/-- The literal selected five-row cosine--sine analysis matrix is continuous
in the compactified chord endpoints after the environment is frozen. -/
theorem continuous_frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix_endpoints
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (s : Fin 5 → Fin n) :
    Continuous (fun xy : ℝ × ℝ ↦
      frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix
        (n := n) (r := r) (M := M) e
        (nonAmplitudeEnvironmentCompactifiedChordSection n r xy.1 xy.2 e)
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r xy.1 xy.2 e) s) := by
  simpa only [frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix,
    Matrix.submatrix_apply, id_eq] using
    (continuous_frozenHiddenTaylorConditionalAllCosineResidualAnalysisMatrix_endpoints
      (n := n) (r := r) (M := M) e).matrix_submatrix s id

/-- The selected literal row-Gram determinant is continuous in the two
compactified chord endpoints. -/
theorem continuous_frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram_det_endpoints
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (s : Fin 5 → Fin n) :
    Continuous (fun xy : ℝ × ℝ ↦
      (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
        (n := n) (r := r) (M := M) e
        (nonAmplitudeEnvironmentCompactifiedChordSection n r xy.1 xy.2 e)
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r xy.1 xy.2 e) s).det) := by
  unfold frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
  exact (continuous_frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix_endpoints
    (n := n) (r := r) (M := M) e s |>.matrix_mul
      (continuous_frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix_endpoints
        (n := n) (r := r) (M := M) e s).matrix_transpose).matrix_det

/-- Pointwise positive selected-minor determinants on the compactified endpoint
square have one uniform fifth singular-value margin. -/
theorem
    exists_pos_uniform_frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMargin_endpoints
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (s : Fin 5 → Fin n)
    (hfrequency : e ∈ nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r)
    (hdet : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
      0 < (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
        (n := n) (r := r) (M := M) e
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) s).det) :
    ∃ sigma > 0, ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
      sigma ≤ LinearMap.singularValues
        (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMap
          (n := n) (r := r) (M := M) e
          (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
          (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) s) 4 := by
  let K : Set (ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1
  let D : ℝ × ℝ → ℝ := fun xy ↦
    (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
      (n := n) (r := r) (M := M) e
      (nonAmplitudeEnvironmentCompactifiedChordSection n r xy.1 xy.2 e)
      (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r xy.1 xy.2 e) s).det
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hKne : K.Nonempty := ⟨(0, 0), ⟨by norm_num, by norm_num⟩⟩
  have hDcont : Continuous D := by
    simpa only [D] using
      continuous_frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram_det_endpoints
        (n := n) (r := r) (M := M) e s
  obtain ⟨xy0, hxy0, hmin⟩ := hK.exists_isMinOn hKne hDcont.continuousOn
  have hDpos : 0 < D xy0 := hdet xy0.1 hxy0.1 xy0.2 hxy0.2
  let traceCap : ℝ := 5 / (n : ℝ)
  have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have htraceCap : 0 < traceCap := div_pos (by norm_num) hnpos
  have hratio : 0 < D xy0 / traceCap ^ 4 := div_pos hDpos (pow_pos htraceCap _)
  refine ⟨Real.sqrt (D xy0 / traceCap ^ 4), Real.sqrt_pos.2 hratio, ?_⟩
  intro x hx y hy
  apply
    frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMap_singularValue_four_lower_of_det_trace
      e (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
      (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) s hDpos
  · change D xy0 ≤ D (x, y)
    exact hmin ⟨hx, hy⟩
  · simpa only [traceCap] using
      trace_referenceCosineFiveRowMinorGram_compactifiedChordSection_le_five_div
        hn e x y s hfrequency
  · exact htraceCap
  · exact Real.sqrt_pos.2 hratio
  · exact le_of_eq (Real.sq_sqrt (le_of_lt hratio))

end

end MMNNTrain
