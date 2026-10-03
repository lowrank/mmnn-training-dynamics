import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorConditionalReferenceCosineFiniteMargin
import MMNNTrain.Scaffold.LinearAlgebra.FiniteRankFiveSingularValueCompactness
import MMNNTrain.Initialization.Fields.Score.InitializationEnvironmentDependentCompactifiedChordSection
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorCoefficientMeasurable
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
Fixed five-row minor route for the reference-cosine residual analysis.

The all-cosine analysis matrix has a particularly economical formulation, but
a fixed five-row minor gives a smaller analytic target: a determinant of one
literal `5 × 5` row Gram.  This file proves only the deterministic reduction.
It does not claim positivity, compactness, continuity, or probability bounds
for the selected minor.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- The coordinate-selection matrix for five distinct frozen cosine rows. -/
def frozenHiddenTaylorConditionalReferenceCosineFiveRowSelectionMatrix
    {n : ℕ} (s : Fin 5 → Fin n) : Matrix (Fin 5) (Fin n) ℝ :=
  fun i k ↦ if k = s i then 1 else 0

/-- Distinct selected cosine rows contract finite Euclidean row energy. -/
theorem frozenHiddenTaylorConditionalReferenceCosineFiveRowSelection_rowContraction
    {n : ℕ} (s : Fin 5 → Fin n) (hs : Function.Injective s) (a : Fin n → ℝ) :
    ∑ i, (∑ k,
      frozenHiddenTaylorConditionalReferenceCosineFiveRowSelectionMatrix s i k * a k) ^ 2 ≤
      ∑ k, a k ^ 2 := by
  calc
    ∑ i, (∑ k,
        frozenHiddenTaylorConditionalReferenceCosineFiveRowSelectionMatrix s i k * a k) ^ 2 =
        ∑ i, a (s i) ^ 2 := by
          apply Finset.sum_congr rfl
          intro i _
          simp [frozenHiddenTaylorConditionalReferenceCosineFiveRowSelectionMatrix]
    _ = ∑ k ∈ Finset.univ.image s, a k ^ 2 := by
      symm
      exact Finset.sum_image hs.injOn
    _ ≤ ∑ k, a k ^ 2 := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun k _ _ ↦ sq_nonneg (a k))

/-- The selected five-row coefficient matrix is the corresponding row
submatrix of the literal all-cosine analysis matrix. -/
def frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (v : ℝ → ℝ) (hv : Continuous v)
    (s : Fin 5 → Fin n) : Matrix (Fin 5) (Fin n) ℝ :=
  (frozenHiddenTaylorConditionalAllCosineResidualAnalysisMatrix
    (n := n) (r := r) (M := M) e v hv).submatrix s id

/-- Euclidean realization of the selected reference-cosine analysis minor. -/
noncomputable def frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMap
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (v : ℝ → ℝ) (hv : Continuous v)
    (s : Fin 5 → Fin n) :
    InitialAmplitudeEuclideanSpace n →ₗ[ℝ] EuclideanSpace ℝ (Fin 5) :=
  (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix
    (n := n) (r := r) (M := M) e v hv s).toEuclideanLin

/-- Coordinate formula for the selected five-row analysis minor. -/
theorem frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMap_apply
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (v : ℝ → ℝ) (hv : Continuous v)
    (s : Fin 5 → Fin n) (xi : InitialAmplitudeEuclideanSpace n) (i : Fin 5) :
    frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMap
      (n := n) (r := r) (M := M) e v hv s xi i =
      ∑ k,
        frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix
          (n := n) (r := r) (M := M) e v hv s i k *
          xi k := by
  change (Matrix.toLin'
    (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix
      (n := n) (r := r) (M := M) e v hv s)
    ((EuclideanSpace.equiv (Fin n) ℝ) xi)) i = _
  rw [Matrix.toLin'_apply]
  simp only [Matrix.mulVec]
  apply Finset.sum_congr rfl
  intro k _
  rfl

/-- The selected matrix is exactly the covariance-scaled finite-test map for
the corresponding five coordinate cosine rows. -/
theorem frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMap_eq_exact
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (v : ℝ → ℝ) (hv : Continuous v)
    (s : Fin 5 → Fin n) :
    frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMap
      (n := n) (r := r) (M := M) e v hv s =
      (Real.sqrt (1 / 3 : ℝ) •
        (RealTrigPolynomial.sourceInitialAmplitudeOutputFiniteTestPostcompose
          (frozenHiddenTaylorConditionalReferenceCosineRowCombinationTests
            (n := n) (r := r) (M := M) e
              (frozenHiddenTaylorConditionalReferenceCosineFiveRowSelectionMatrix s))).comp
          (frozenHiddenTaylorConditionalResidualSectionAmplitudeLinearMap
            n r M e v hv)).toLinearMap := by
  apply LinearMap.ext
  intro xi
  ext i
  rw [frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMap_apply]
  symm
  change Real.sqrt (1 / 3 : ℝ) *
      RealTrigPolynomial.sourceInitialAmplitudeOutputFiniteTestPostcompose
        (frozenHiddenTaylorConditionalReferenceCosineRowCombinationTests
          (n := n) (r := r) (M := M) e
            (frozenHiddenTaylorConditionalReferenceCosineFiveRowSelectionMatrix s))
        (frozenHiddenTaylorConditionalResidualSectionAmplitudeLinearMap n r M e v hv xi) i = _
  rw [sourceInitialAmplitudeOutputFiniteTestPostcompose_referenceCosineRowCombination_apply
    (m := 5) (n := n) (r := r) (M := M)]
  simp only [frozenHiddenTaylorConditionalReferenceCosineFiveRowSelectionMatrix,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [inner_frozenHiddenTaylorConditionalCosineFeature_amplitudeLinearMap_apply
    (n := n) (r := r) (M := M) e v hv xi (s i)]
  unfold frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix
  simp only [Matrix.submatrix_apply, id_eq]
  unfold frozenHiddenTaylorConditionalAllCosineResidualAnalysisMatrix
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  change _ = _ * (EuclideanSpace.equiv (Fin n) ℝ xi k)
  ring

/-- The literal five-row Gram of the selected reference-cosine minor. -/
def frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (v : ℝ → ℝ) (hv : Continuous v)
    (s : Fin 5 → Fin n) : Matrix (Fin 5) (Fin 5) ℝ :=
  frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix
    (n := n) (r := r) (M := M) e v hv s *
    (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix
      (n := n) (r := r) (M := M) e v hv s).transpose

/-- A positive selected row-Gram determinant gives maximal row rank. -/
theorem frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix_rank_eq_five_of_det_pos
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (v : ℝ → ℝ) (hv : Continuous v)
    (s : Fin 5 → Fin n)
    (hdet : 0 < (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
      (n := n) (r := r) (M := M) e v hv s).det) :
    (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix
      (n := n) (r := r) (M := M) e v hv s).rank = 5 := by
  have hne :
      (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
        (n := n) (r := r) (M := M) e v hv s).det ≠ 0 :=
    ne_of_gt hdet
  have hgramrank :
      (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
        (n := n) (r := r) (M := M) e v hv s).rank = 5 := by
    simpa using Matrix.rank_of_det_ne_zero hne
  rw [frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram,
    Matrix.rank_self_mul_transpose] at hgramrank
  exact hgramrank

/-- A positive selected row-Gram determinant makes the five-row map onto. -/
theorem surjective_frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMap_of_det_pos
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (v : ℝ → ℝ) (hv : Continuous v)
    (s : Fin 5 → Fin n)
    (hdet : 0 < (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
      (n := n) (r := r) (M := M) e v hv s).det) :
    Function.Surjective
      (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMap
        (n := n) (r := r) (M := M) e v hv s) := by
  let C : Matrix (Fin 5) (Fin n) ℝ :=
    frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix
      (n := n) (r := r) (M := M) e v hv s
  have hrank : C.rank = 5 := by
    simpa only [C] using
      frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix_rank_eq_five_of_det_pos
        e v hv s hdet
  have htop : LinearMap.range (Matrix.toLin' C) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Matrix.toLin'_apply', Module.finrank_fin_fun]
    exact hrank
  have hsurj : Function.Surjective (Matrix.toLin' C) := LinearMap.range_eq_top.mp htop
  intro y
  obtain ⟨x, hx⟩ := hsurj ((EuclideanSpace.equiv (Fin 5) ℝ) y)
  refine ⟨(EuclideanSpace.equiv (Fin n) ℝ).symm x, ?_⟩
  change (EuclideanSpace.equiv (Fin 5) ℝ).symm ((Matrix.toLin' C) x) = y
  rw [hx, (EuclideanSpace.equiv (Fin 5) ℝ).symm_apply_apply]

/-- A positive selected row-Gram determinant gives pointwise positivity of
the fifth singular value.  A uniform lower bound still needs compactness and
continuity of this literal matrix map. -/
theorem
    frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMap_singularValue_four_pos_of_det_pos
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (v : ℝ → ℝ) (hv : Continuous v)
    (s : Fin 5 → Fin n)
    (hdet : 0 < (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
      (n := n) (r := r) (M := M) e v hv s).det) :
    0 < LinearMap.singularValues
      (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMap
        (n := n) (r := r) (M := M) e v hv s) 4 := by
  rw [LinearMap.singularValues_pos_iff_lt_finrank_range]
  rw [LinearMap.range_eq_top.mpr
    (surjective_frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMap_of_det_pos
      e v hv s hdet), finrank_top, finrank_euclideanSpace_fin]
  norm_num

/-- Compact uniformization reduces the selected-five-row margin to positivity
of its literal row-Gram determinant and continuity of the finite matrix map. -/
theorem
    exists_pos_uniform_frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMargin_of_isCompact
    {n r M : ℕ} (K : Set (NonAmplitudeEnvironment n r)) (hK : IsCompact K) (hKne : K.Nonempty)
    (v : ℝ → ℝ) (hv : Continuous v) (s : Fin 5 → Fin n)
    (hcontinuous : ContinuousOn
      (fun e ↦ LinearMap.singularValues
        (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMap
          (n := n) (r := r) (M := M) e v hv s) 4) K)
    (hdet : ∀ e ∈ K,
      0 < (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
        (n := n) (r := r) (M := M) e v hv s).det) :
    ∃ sigma > 0, ∀ e ∈ K,
      sigma ≤ LinearMap.singularValues
        (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMap
          (n := n) (r := r) (M := M) e v hv s) 4 := by
  apply exists_pos_uniform_fifth_singularValue_lower_bound_of_isCompact K hK hKne
    (fun e ↦ frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMap
      (n := n) (r := r) (M := M) e v hv s) hcontinuous
  intro e he
  exact
    frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMap_singularValue_four_pos_of_det_pos
      e v hv s (hdet e he)

/-- The selected five-row minor feeds the common-event coefficient-energy
tail through its literal finite analysis matrix. -/
theorem
    measure_compactifiedChordConditionalCoefficientEnergy_le_of_referenceCosineFiveRowMinor_on
    {n r M : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial) (x y : ℝ)
    (E : Set (NonAmplitudeEnvironment n r)) (hE : MeasurableSet E)
    (s : Fin 5 → Fin n) (hs : Function.Injective s)
    (hfrequency : ∀ e ∈ E, e ∈ nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r)
    {covarianceRadius biasCap envelopeRadius q sigma u : ℝ}
    (hcovarianceRadius : 0 < covarianceRadius) (hbiasCap : 0 ≤ biasCap)
    (hbias : ∀ e ∈ E, |outerWeightMatrixEnvironmentOutputBias n r
      (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))| ≤ biasCap)
    (henvelopeRadius : 0 < envelopeRadius) (hu : 0 ≤ u) (hsigma : 0 < sigma)
    (hbudget : q + covarianceRadius *
      (biasCap + target.coefficientSum + envelopeRadius) ^ 2 ≤ u ^ 2 / 3)
    (hsingular : ∀ e ∈ E, sigma ≤ LinearMap.singularValues
      (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMap
        (n := n) (r := r) (M := M) e
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) s) 4) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | compactifiedChordConditionalCoefficientEnergy n r M target x y
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤ q} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r) Eᶜ +
        (ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / covarianceRadius ^ 2) +
          ENNReal.ofReal ((1 / 3 : ℝ) / envelopeRadius ^ 2) +
          (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5) := by
  apply measure_compactifiedChordConditionalCoefficientEnergy_le_of_rowCombination_frequencyUnit_on
    hn target x y E hE hfrequency
    (fun _ ↦ frozenHiddenTaylorConditionalReferenceCosineFiveRowSelectionMatrix s)
    hcovarianceRadius hbiasCap
    (fun _ _ a ↦
      frozenHiddenTaylorConditionalReferenceCosineFiveRowSelection_rowContraction s hs a)
    hbias henvelopeRadius hu hsigma hbudget
  intro e he
  rw [← frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMap_eq_exact
    (n := n) (r := r) (M := M)]
  exact hsingular e he

end

end MMNNTrain
