import MMNNTrain.InitializationOuterFeatureMatrixAnchorSupport
import MMNNTrain.InitializationReferenceCosineAnchorColumnEvent
import MMNNTrain.InitializationReferenceCosineAnchorColumnContinuity
import MMNNTrain.InitializationReferenceCosineAnchorColumnRank

/-!
Topological witness reduction for the literal anchor-column determinant.

The remaining analytic input is a continuous positive determinant witness and,
for the eventual tail, a quantitative lower bound on its neighbourhood mass.
-/

namespace MMNNTrain

open Filter MeasureTheory ProbabilityTheory Set

noncomputable section

private theorem ae_mem_outerFeatureEnvironmentAnchor_frequencyUnit
    (n r : ℕ) (S : Finset (Fin n)) :
    ∀ᵐ p ∂((initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureEnvironmentAnchorMap n r S)),
      p.1 ∈ outerFeatureMatrixEnvironmentInnerFrequencyUnitEvent n r := by
  rw [ae_map_iff
    (continuous_initializationOuterFeatureEnvironmentAnchorMap n r S).aemeasurable
    ((measurableSet_outerFeatureMatrixEnvironmentInnerFrequencyUnitEvent n r).preimage
      measurable_fst)]
  filter_upwards [ae_mem_allInnerFrequencyUnitEvent n r] with z hz
  change ∀ q : Fin n, |z (.innerFrequency q)| ≤ 1
  exact hz

/-- A continuous strictly positive literal anchor-column determinant at one
supported point gives a positive-probability measurable anchor-margin event.
This is nonquantitative and hence is not yet the inverse-logarithmic tail. -/
theorem exists_pos_measure_anchorColumnMarginEvent_of_mem_support_of_continuous_det
    {n r M : ℕ} (S : Finset (Fin n)) (x y : ℝ) (s : Fin 5 → Fin n)
    {p : ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) × (S → ℝ × (Fin r → ℝ))}
    (hsupport : p ∈ ((initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureEnvironmentAnchorMap n r S)).support)
    (hcontinuous : Continuous (fun q :
      ((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) × (S → ℝ × (Fin r → ℝ)) ↦
      (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram
        (M := M) q.1 S q.2 x y s).det))
    (hdet : 0 < (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram
      (M := M) p.1 S p.2 x y s).det) :
    ∃ a : ℝ, 0 < a ∧ 0 <
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureEnvironmentAnchorMap n r S))
        (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGramMarginEvent
          (n := n) (r := r) (M := M) S x y a s) := by
  let μ := (initializationProbabilitySpace n r :
    Measure (InitializationCoordinate n r → ℝ)).map
      (initializationOuterFeatureEnvironmentAnchorMap n r S)
  let f := fun q : ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) × (S → ℝ × (Fin r → ℝ)) ↦
    (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram
      (M := M) q.1 S q.2 x y s).det
  let a := f p / 2
  let U := {q | a < f q}
  have ha : 0 < a := by
    dsimp only [a, f]
    linarith
  have hUopen : IsOpen U := by
    dsimp only [U]
    exact isOpen_lt continuous_const (by simpa only [f] using hcontinuous)
  have hpU : p ∈ U := by
    dsimp only [U, a]
    exact half_lt_self hdet
  have hUpos : 0 < μ U := by
    exact (Measure.mem_support_iff_forall p).mp (by simpa only [μ] using hsupport)
      U (hUopen.mem_nhds hpU)
  have hdetPos : 0 < μ {q | a ≤ f q} := by
    apply hUpos.trans_le
    exact measure_mono fun q hq ↦ show a ≤ f q from hq.le
  have hfrequency : ∀ᵐ q ∂μ,
      q.1 ∈ outerFeatureMatrixEnvironmentInnerFrequencyUnitEvent n r := by
    simpa only [μ] using ae_mem_outerFeatureEnvironmentAnchor_frequencyUnit n r S
  refine ⟨a, ha, ?_⟩
  change 0 < μ ({q | q.1 ∈ outerFeatureMatrixEnvironmentInnerFrequencyUnitEvent n r} ∩
    {q | a ≤ f q})
  rw [show μ ({q | q.1 ∈ outerFeatureMatrixEnvironmentInnerFrequencyUnitEvent n r} ∩
      {q | a ≤ f q}) = μ {q | a ≤ f q} from
    Measure.measure_inter_eq_of_ae hfrequency]
  exact hdetPos

/-- A supported linear-independent anchor block gives a positive-probability
literal margin event, using the compiled finite Gram criterion. -/
theorem exists_pos_measure_anchorColumnMarginEvent_of_mem_support_of_rows_independent
    {n r M : ℕ} (S : Finset (Fin n)) (x y : ℝ) (s : Fin 5 → Fin n)
    {p : ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) × (S → ℝ × (Fin r → ℝ))}
    (hsupport : p ∈ ((initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureEnvironmentAnchorMap n r S)).support)
    (hli : LinearIndependent ℝ
      (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnMatrix
        (M := M) p.1 S p.2 x y s).transpose.col) :
    ∃ a : ℝ, 0 < a ∧ 0 <
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureEnvironmentAnchorMap n r S))
        (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGramMarginEvent
          (n := n) (r := r) (M := M) S x y a s) := by
  apply exists_pos_measure_anchorColumnMarginEvent_of_mem_support_of_continuous_det S x y s hsupport
  · exact continuous_uncurry_frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram_det
      S x y s
  · exact
      frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram_det_pos_of_rows_independent
        p.1 S p.2 x y s hli

/-- The preceding reduction specialized to an explicit interior initialization
witness.  The determinant continuity and positivity remain analytic inputs. -/
theorem exists_pos_measure_anchorColumnMarginEvent_of_interior_witness
    {n r M : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (S : Finset (Fin n)) (x y : ℝ)
    (s : Fin 5 → Fin n)
    {e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ}
    {anchor : S → ℝ × (Fin r → ℝ)}
    (hfrequency : ∀ j, e ⟨.innerFrequency j, by
      simp [initializationOuterFeatureCoordinates, initializationOuterBiasCoordinates,
        initializationOuterWeightCoordinates]⟩ ∈ Set.Ioo (-1 : ℝ) 1)
    (hphase : ∀ j, e ⟨.innerPhase j, by
      simp [initializationOuterFeatureCoordinates, initializationOuterBiasCoordinates,
        initializationOuterWeightCoordinates]⟩ ∈ Set.Ioo (-1 : ℝ) 1)
    (hanchorPhase : ∀ k, (anchor k).1 ∈ Set.Ioo (-Real.pi) Real.pi)
    (hcontinuous : Continuous (fun q :
      ((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) × (S → ℝ × (Fin r → ℝ)) ↦
      (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram
        (M := M) q.1 S q.2 x y s).det))
    (hdet : 0 < (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram
      (M := M) e S anchor x y s).det) :
    ∃ a : ℝ, 0 < a ∧ 0 <
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureEnvironmentAnchorMap n r S))
        (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGramMarginEvent
          (n := n) (r := r) (M := M) S x y a s) := by
  apply exists_pos_measure_anchorColumnMarginEvent_of_mem_support_of_continuous_det S x y s
  · exact mem_support_initializationOuterFeatureEnvironmentAnchorMap hn hr S
      hfrequency hphase hanchorPhase
  · exact hcontinuous
  · exact hdet

/-- An interior positive determinant witness gives a positive-probability
anchor margin; continuity is supplied by the finite compact-source splice. -/
theorem exists_pos_measure_anchorColumnMarginEvent_of_interior_det_witness
    {n r M : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (S : Finset (Fin n)) (x y : ℝ)
    (s : Fin 5 → Fin n)
    {e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ}
    {anchor : S → ℝ × (Fin r → ℝ)}
    (hfrequency : ∀ j, e ⟨.innerFrequency j, by
      simp [initializationOuterFeatureCoordinates, initializationOuterBiasCoordinates,
        initializationOuterWeightCoordinates]⟩ ∈ Set.Ioo (-1 : ℝ) 1)
    (hphase : ∀ j, e ⟨.innerPhase j, by
      simp [initializationOuterFeatureCoordinates, initializationOuterBiasCoordinates,
        initializationOuterWeightCoordinates]⟩ ∈ Set.Ioo (-1 : ℝ) 1)
    (hanchorPhase : ∀ k, (anchor k).1 ∈ Set.Ioo (-Real.pi) Real.pi)
    (hdet : 0 < (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram
      (M := M) e S anchor x y s).det) :
    ∃ a : ℝ, 0 < a ∧ 0 <
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureEnvironmentAnchorMap n r S))
        (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGramMarginEvent
          (n := n) (r := r) (M := M) S x y a s) := by
  exact exists_pos_measure_anchorColumnMarginEvent_of_interior_witness hn hr S x y s
    hfrequency hphase hanchorPhase
    (continuous_uncurry_frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram_det S x y s)
    hdet

end

end MMNNTrain
