import MMNNTrain.InitializationFrozenHiddenTaylorConditionalCosineKernelAdaptedGram
import MMNNTrain.InitializationFrozenHiddenTaylorConditionalCosineKernelAdaptedDomination
import MMNNTrain.FiniteRankFiveSingularValueCompactness
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
Determinant margins and the cosine-kernel-adapted fifth-power small ball.

A positive determinant of the literal adapted row Gram forces full row rank
of the adapted analysis matrix, hence positivity of its fifth singular value.
The existing compactness lemma turns a positive determinant floor into a
uniform margin whenever continuity of that scalar singular value is known.
On one frozen fibre, the same pointwise positivity supplies an economical
existential fifth-power reference-energy small-ball estimate.
-/

namespace MMNNTrain

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- A positive adapted row-Gram determinant forces maximal row rank. -/
theorem frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMatrix_rank_eq_five_of_det_pos
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r)
    (v : ℝ → ℝ) (hv : Continuous v)
    (phi : Fin 5 → Lp ℝ 2 normalizedIntervalMeasure)
    (hdet : 0 < (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
      (n := n) (r := r) (M := M) e v hv phi).det) :
    (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMatrix
      (n := n) (r := r) (M := M) e v hv phi).rank = 5 := by
  have hgramRank :
      (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
        (n := n) (r := r) (M := M) e v hv phi).rank = 5 := by
    simpa using Matrix.rank_of_det_ne_zero (ne_of_gt hdet)
  rw [frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram,
    Matrix.rank_self_mul_transpose] at hgramRank
  exact hgramRank

/-- A positive adapted row-Gram determinant makes the exact adapted analysis
map onto its five-dimensional codomain. -/
theorem surjective_frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMap_of_det_pos
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r)
    (v : ℝ → ℝ) (hv : Continuous v)
    (phi : Fin 5 → Lp ℝ 2 normalizedIntervalMeasure)
    (hdet : 0 < (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
      (n := n) (r := r) (M := M) e v hv phi).det) :
    Function.Surjective
      (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMap
        (n := n) (r := r) (M := M) e v hv phi) := by
  let A : Matrix (Fin 5) (Fin n) ℝ :=
    frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMatrix
      (n := n) (r := r) (M := M) e v hv phi
  have hrank : A.rank = 5 := by
    simpa only [A] using
      frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMatrix_rank_eq_five_of_det_pos
        e v hv phi hdet
  have htop : LinearMap.range (Matrix.toLin' A) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Matrix.toLin'_apply', Module.finrank_fin_fun]
    exact hrank
  have hsurj : Function.Surjective (Matrix.toLin' A) := LinearMap.range_eq_top.mp htop
  intro y
  obtain ⟨x, hx⟩ := hsurj ((EuclideanSpace.equiv (Fin 5) ℝ) y)
  refine ⟨(EuclideanSpace.equiv (Fin n) ℝ).symm x, ?_⟩
  change (EuclideanSpace.equiv (Fin 5) ℝ).symm ((Matrix.toLin' A) x) = y
  rw [hx, (EuclideanSpace.equiv (Fin 5) ℝ).symm_apply_apply]

/-- A positive adapted row-Gram determinant gives a positive fifth singular
value for the exact adapted residual-analysis map. -/
theorem frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMap_singularValue_four_pos_of_det_pos
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r)
    (v : ℝ → ℝ) (hv : Continuous v)
    (phi : Fin 5 → Lp ℝ 2 normalizedIntervalMeasure)
    (hdet : 0 < (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
      (n := n) (r := r) (M := M) e v hv phi).det) :
    0 < LinearMap.singularValues
      (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMap
        (n := n) (r := r) (M := M) e v hv phi) 4 := by
  rw [LinearMap.singularValues_pos_iff_lt_finrank_range]
  rw [LinearMap.range_eq_top.mpr
    (surjective_frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMap_of_det_pos
      e v hv phi hdet), finrank_top, finrank_euclideanSpace_fin]
  norm_num

/-- On a compact environment set, a positive adapted determinant floor and
continuity of the scalar fifth singular value give one uniform margin. -/
theorem exists_pos_uniform_frozenHiddenTaylorConditionalCosineKernelAdaptedMargin_of_isCompact
    {n r M : ℕ} (K : Set (NonAmplitudeEnvironment n r))
    (hK : IsCompact K) (hKne : K.Nonempty)
    (v : ℝ → ℝ) (hv : Continuous v)
    (phi : Fin 5 → Lp ℝ 2 normalizedIntervalMeasure)
    {delta : ℝ} (hdelta : 0 < delta)
    (hcontinuous : ContinuousOn (fun e ↦ LinearMap.singularValues
      (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMap
        (n := n) (r := r) (M := M) e v hv phi) 4) K)
    (hdet : ∀ e ∈ K, delta ≤
      (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
        (n := n) (r := r) (M := M) e v hv phi).det) :
    ∃ sigma > 0, ∀ e ∈ K,
      sigma ≤ LinearMap.singularValues
        (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMap
          (n := n) (r := r) (M := M) e v hv phi) 4 := by
  apply exists_pos_uniform_fifth_singularValue_lower_bound_of_isCompact
    K hK hKne
    (fun e ↦ frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMap
      (n := n) (r := r) (M := M) e v hv phi) hcontinuous
  intro e he
  exact frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMap_singularValue_four_pos_of_det_pos
    e v hv phi (hdelta.trans_le (hdet e he))

/-- A positive adapted trigonometric row-Gram determinant specializes the
reference-cosine fifth-power small ball on one frozen fibre.  The returned
`sigma` is a genuine positive fifth-singular-value margin for the exact map. -/
theorem exists_measure_map_frozenHiddenTaylorConditionalReferenceCosineEnergy_le_of_kernelAdapted_det_pos
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (target v : ℝ → ℝ) (htarget : Continuous target) (hv : Continuous v)
    {u : ℝ} (hu : 0 ≤ u)
    (hdet : 0 < (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
      (n := n) (r := r) (M := M) e v hv trigonometricFiveTests).det) :
    ∃ sigma > 0,
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationStandardizedOutputAmplitudeEuclideanVector n r))
        {xi |
          inner ℝ
            (frozenHiddenTaylorConditionalReferenceCosineCovariance n r M e
              (frozenHiddenTaylorConditionalResidualSectionL2
                n r M e xi target v htarget hv))
            (frozenHiddenTaylorConditionalResidualSectionL2
              n r M e xi target v htarget hv) ≤ u ^ 2 / 3} ≤
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5 := by
  let L : InitialAmplitudeEuclideanSpace n →ₗ[ℝ] EuclideanSpace ℝ (Fin 5) :=
    frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMap
      (n := n) (r := r) (M := M) e v hv trigonometricFiveTests
  have hL : 0 < L.singularValues 4 := by
    simpa only [L] using
      frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMap_singularValue_four_pos_of_det_pos
        e v hv trigonometricFiveTests hdet
  let sigma : ℝ := L.singularValues 4 / 2
  have hsigma : 0 < sigma := div_pos hL (by norm_num)
  have hsigmaLower : sigma ≤ L.singularValues 4 := by
    dsimp only [sigma]
    linarith
  refine ⟨sigma, hsigma, ?_⟩
  apply measure_map_frozenHiddenTaylorConditionalReferenceCosineEnergy_le_of_finiteTests
    hn e target v htarget hv
    (frozenHiddenTaylorConditionalReferenceCosineRowCombinationTests
      (n := n) (r := r) (M := M) e
      (frozenHiddenTaylorConditionalCosineKernelAdaptedRowMatrix
        (n := n) (r := r) (M := M) e trigonometricFiveTests))
    (frozenHiddenTaylorConditionalCosineKernelAdaptedFiveTests_domination hn e)
    hu hsigma
  rw [← frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMap_eq_exact]
  exact hsigmaLower

end

end MMNNTrain
