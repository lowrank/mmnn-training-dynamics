import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorPointKernelAdaptedGramMeasurability
import MMNNTrain.Initialization.Fields.Score.InitializationActualPointScoreCommonSectionAtlas

/-!
# Determinant event for the literal point-kernel conditional-energy route

The environment event is defined by measurable point-Gram determinant floors,
not by measurable singular values.  The raw point-chart margin event implies
these determinant floors on the finite grid through its literal point-Gram
comparison with the general-width triple reference.  A trace cap of `20`
then recovers the singular-value input to conditional coefficient energy.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- A measurable candidate environment event for the literal point-kernel
conditional-energy estimate: an output-bias cap and a determinant floor for
the actual point-adapted Gram at every grid node. -/
def initializationPointKernelConditionalEnergyDeterminantEnvironmentGoodSet
    {n r m M : ℕ} (grid : Fin m → ℝ) (biasCap delta : ℝ) :
    Set (NonAmplitudeEnvironment n r) :=
  {e | |outerWeightMatrixEnvironmentOutputBias n r
      (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))| ≤ biasCap ∧
    ∀ j : Fin m, delta ≤
      (initializationFrozenHiddenTaylorPointKernelAdaptedAnalysisGram n r M e (grid j)).det}

/-- The determinant/bias environment event is measurable, using source-
integral measurability of each literal point Gram determinant. -/
theorem measurableSet_initializationPointKernelConditionalEnergyDeterminantEnvironmentGoodSet
    {n r m M : ℕ} (grid : Fin m → ℝ) (biasCap delta : ℝ) :
    MeasurableSet
      (initializationPointKernelConditionalEnergyDeterminantEnvironmentGoodSet
        (n := n) (r := r) (m := m) (M := M) grid biasCap delta) := by
  unfold initializationPointKernelConditionalEnergyDeterminantEnvironmentGoodSet
  apply MeasurableSet.inter
  · exact measurableSet_le
      (((continuous_abs.measurable.comp
        (measurable_outerWeightMatrixEnvironmentOutputBias n r)).comp
          ((measurable_outerWeightMatrixEnvironmentTuple n r).comp
            (measurable_nonAmplitudeEnvironmentLift n r))))
      measurable_const
  · change MeasurableSet {e : NonAmplitudeEnvironment n r | ∀ j : Fin m, delta ≤
      (initializationFrozenHiddenTaylorPointKernelAdaptedAnalysisGram n r M e
        (grid j)).det}
    rw [← Set.iInter_ofPred]
    apply MeasurableSet.iInter
    intro j
    exact measurableSet_le measurable_const
      (measurable_initializationFrozenHiddenTaylorPointKernelAdaptedAnalysisGram_det
        (n := n) (r := r) (M := M) (grid j))

/-- On a determinant-good environment, the trace cap `20` turns the point
Gram determinant floor into the fifth singular-value margin required by the
conditional coefficient-energy lemma. -/
theorem initializationPointKernelConditionalEnergyDeterminantEnvironmentGoodSet_margin
    {n r m M : ℕ} (hn : n ≠ 0) (grid : Fin m → ℝ) (biasCap delta sigma : ℝ)
    (hdelta : 0 < delta) (hsigma : 0 < sigma)
    (hsigmaSq : sigma ^ 2 ≤ delta / 20 ^ 4)
    {e : NonAmplitudeEnvironment n r}
    (he : e ∈ initializationPointKernelConditionalEnergyDeterminantEnvironmentGoodSet
      (n := n) (r := r) (m := m) (M := M) grid biasCap delta) :
    ∀ j : Fin m, sigma ≤ LinearMap.singularValues
      (initializationFrozenHiddenTaylorPointKernelAdaptedAnalysisMap n r M e (grid j)) 4 := by
  intro j
  let x := grid j
  let G := initializationFrozenHiddenTaylorPointKernelAdaptedAnalysisGram n r M e x
  have hdet : delta ≤ G.det := by
    simpa only [G, x] using he.2 j
  have hsection : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      |uniformSineFeatureCompactDensityExtension
        (nonAmplitudeEnvironmentPointKernelCompactSection n r x e) y| ≤ 2 := by
    intro y hy
    calc
      |uniformSineFeatureCompactDensityExtension
          (nonAmplitudeEnvironmentPointKernelCompactSection n r x e) y| ≤
          ‖nonAmplitudeEnvironmentPointKernelCompactSection n r x e‖ :=
        abs_uniformSineFeatureCompactDensityExtension_le_norm _ _
      _ ≤ 2 := norm_nonAmplitudeEnvironmentPointKernelCompactSection_le_two hn e x
  have hG : G.PosSemidef := by
    dsimp only [G, x, initializationFrozenHiddenTaylorPointKernelAdaptedAnalysisGram]
    exact frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram_posSemidef e
      (uniformSineFeatureCompactDensityExtension
        (nonAmplitudeEnvironmentPointKernelCompactSection n r x e))
      (continuous_uniformSineFeatureCompactDensityExtension
        (nonAmplitudeEnvironmentPointKernelCompactSection n r x e))
      trigonometricFiveTests
  have htrace : G.trace ≤ 20 := by
    exact trace_initializationFrozenHiddenTaylorPointKernelAdaptedAnalysisGram_le_twenty
      hn e x hsection
  have hgamma : 0 < delta / 20 ^ 4 := by positivity
  have hquad (a : Fin 5 → ℝ) :
      (delta / 20 ^ 4) * dotProduct a a ≤ dotProduct a (G.mulVec a) := by
    exact Matrix.quadratic_lower_fin_five_of_posSemidef_det_lower_trace_upper
      G hG hdet htrace (by norm_num) a
  exact
    initializationFrozenHiddenTaylorPointKernelAdaptedAnalysisMap_singularValue_four_lower_of_quadratic
      hn e x hgamma (by simpa only [G, x] using hquad) hsigma hsigmaSq

/-- The raw point-chart actual-margin event pulls back the smaller measurable
determinant event, at each point of a finite grid contained in the source
chart.  Its determinant floor is the same half-reference floor used in the
raw margin error budget. -/
theorem
    initializationPointKernelActualMargin_subset_preimage_detEnvironmentGoodSet
    {n r m sourceN chartN referenceN M : ℕ}
    (hn : n ≠ 0) (hsourceN : 0 < sourceN) (hchartN : 0 < chartN)
    (B A W H deviation tau xEpsilon cosineEpsilon sineEpsilon d biasCap : ℝ)
    (hxEpsilon : 0 ≤ xEpsilon) (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hsmall : initializationFrozenHiddenTaylorGaussianChordUniformError n r M H ≤ 1)
    (hd : 0 < d)
    (hdetRef : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      d ≤ (initializationGaussianChordReferenceTripleKernelFiveTestMatrixGeneral n r
        (uniformSineFeatureLimitPointCompactSection x)).det)
    (hbudget : 600 * initializationPointKernelAdaptedActualMarginError n r sourceN
        referenceN M H deviation tau xEpsilon cosineEpsilon sineEpsilon *
      (1 + initializationPointKernelAdaptedActualMarginError n r sourceN referenceN M H
        deviation tau xEpsilon cosineEpsilon sineEpsilon) ^ 4 ≤ d / (2 * 3 ^ 5))
    (hBcap : B ≤ biasCap) (grid : Fin m → ℝ)
    (hgridChart : ∀ j, grid j ∈ compactifiedChordSourceGrid chartN)
    (hgridIcc : ∀ j, grid j ∈ Set.Icc (-1 : ℝ) 1) :
    initializationPointKernelAdaptedActualMarginGoodEvent
        n r sourceN chartN referenceN M B A W H deviation tau
          xEpsilon cosineEpsilon sineEpsilon ⊆
      (nonAmplitudeEnvironmentTuple n r) ⁻¹'
        initializationPointKernelConditionalEnergyDeterminantEnvironmentGoodSet
          (n := n) (r := r) (m := m) (M := M)
          grid biasCap (d / (2 * 3 ^ 5)) := by
  intro z hz
  have hfrequencyRaw : z ∈ allInnerFrequencyUnitEvent n r := hz.1
  have htail : z ∉ initializationPointKernelSquareUniformTailEvent n r sourceN xEpsilon :=
    hz.2.1
  have hcosine : z ∈ initializationFrozenHiddenTaylorCosineImageReferenceGoodEvent
      n r referenceN M B A W H deviation tau cosineEpsilon := hz.2.2.1
  have hnoSine : ∀ j : Fin m,
      z ∉ initializationFrozenHiddenTaylorGeneralReferenceWeightedSineCovarianceBadEvent
        n r M (uniformSineFeatureLimitPointCompactSection (grid j)) sineEpsilon := by
    intro j hbad
    exact hz.2.2.2 (Set.mem_iUnion.mpr ⟨grid j,
      Set.mem_iUnion.mpr ⟨hgridChart j, hbad⟩⟩)
  have hfullEntry : z ∈ fullEntryEvent n r B A W H := by
    rcases hcosine with ⟨hreference, _⟩
    rcases hreference with ⟨hfactorial, _⟩
    exact hfactorial.1
  have hbias : |outerWeightMatrixEnvironmentOutputBias n r
      (outerWeightMatrixEnvironmentTuple n r
        (nonAmplitudeEnvironmentLift n r (nonAmplitudeEnvironmentTuple n r z)))| ≤ biasCap := by
    rw [outerWeightMatrixEnvironmentOutputBias_nonAmplitudeLift_eq_raw]
    have hdecoded : |(decodeInitialization z).2.outputBias| ≤ B :=
      (fullEntryEvent_decoded_outputBlock_bounds B A W H z hfullEntry).1
    rw [decodeInitialization_outputBias] at hdecoded
    exact hdecoded.trans hBcap
  have hfrequency : nonAmplitudeEnvironmentTuple n r z ∈
      nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r :=
    (mem_nonAmplitudeEnvironmentInnerFrequencyUnitEvent_iff z).mpr hfrequencyRaw
  have hdetAt (j : Fin m) : d / (2 * 3 ^ 5) ≤
      (initializationFrozenHiddenTaylorPointKernelAdaptedAnalysisGram n r M
        (nonAmplitudeEnvironmentTuple n r z) (grid j)).det := by
    let w := uniformSineFeatureLimitPointCompactSection (grid j)
    let G := initializationFrozenHiddenTaylorPointKernelAdaptedAnalysisGram n r M
      (nonAmplitudeEnvironmentTuple n r z) (grid j)
    have hnotSine : z ∉
        initializationFrozenHiddenTaylorGeneralReferenceWeightedSineCovarianceBadEvent
          n r M w sineEpsilon := by
      simpa only [w] using hnoSine j
    have hjoint : z ∈ initializationFrozenHiddenTaylorGeneralWidthReferenceWeightedJointGoodEvent
        n r referenceN M B A W H deviation tau w cosineEpsilon sineEpsilon := by
      change z ∈ initializationFrozenHiddenTaylorCosineImageReferenceGoodEvent
          n r referenceN M B A W H deviation tau cosineEpsilon ∩
        (initializationFrozenHiddenTaylorGeneralReferenceWeightedSineCovarianceBadEvent
          n r M w sineEpsilon)ᶜ
      exact ⟨hcosine, hnotSine⟩
    have hclose (i k : Fin 5) : |G i k - (1 / 3 : ℝ) *
        initializationGaussianChordReferenceTripleKernelFiveTestMatrixGeneral n r w i k| ≤
        initializationPointKernelAdaptedActualMarginError n r sourceN referenceN M H
          deviation tau xEpsilon cosineEpsilon sineEpsilon := by
      have hpoint := abs_frozenHiddenTaylorPointKernelAdaptedGram_sub_third_triple_le_of_mem
        (n := n) (r := r) (N := referenceN) (M := M) (sourceN := sourceN)
        hn hsourceN B A W H deviation tau xEpsilon cosineEpsilon sineEpsilon hxEpsilon
        (z := z) (grid j) hcenter hsmall hfrequency (hgridIcc j) htail hjoint i k
      have hnonneg : 0 ≤ xEpsilon + 8 / (sourceN : ℝ) + 1 / (n : ℝ) := by
        positivity
      calc
        |G i k - (1 / 3 : ℝ) *
            initializationGaussianChordReferenceTripleKernelFiveTestMatrixGeneral n r w i k| ≤
          xEpsilon + 8 / (sourceN : ℝ) + 1 / (n : ℝ) +
            (2 * (cosineEpsilon + 2 *
              (initializationFrozenHiddenTaylorGaussianChordUniformError n r M H +
                (deviation +
                  initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                    n r referenceN tau))) +
              (sineEpsilon +
                (initializationFrozenHiddenTaylorGaussianChordUniformError n r M H +
                  (deviation +
                    initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                      n r referenceN tau)))) / 3 := by
          simpa [G, w, initializationFrozenHiddenTaylorPointKernelAdaptedAnalysisGram] using hpoint
        _ ≤ initializationPointKernelAdaptedActualMarginError n r sourceN referenceN M H
            deviation tau xEpsilon cosineEpsilon sineEpsilon := by
          dsimp [initializationPointKernelAdaptedActualMarginError]
          nlinarith
    have hdetRefAt : d ≤
        (initializationGaussianChordReferenceTripleKernelFiveTestMatrixGeneral n r w).det := by
      exact hdetRef (grid j) (hgridIcc j)
    have htransfer := generalTripleReference_det_lower_of_entrywise_close n r w
      (norm_uniformSineFeatureLimitPointCompactSection_le_one (grid j)) G hdetRefAt hclose
    have hbudget' : 600 * initializationPointKernelAdaptedActualMarginError n r sourceN
        referenceN M H deviation tau xEpsilon cosineEpsilon sineEpsilon *
      (1 + initializationPointKernelAdaptedActualMarginError n r sourceN referenceN M H
        deviation tau xEpsilon cosineEpsilon sineEpsilon) ^ 4 ≤ d / (2 * 3 ^ 5) :=
      hbudget
    have hhalf : d / 3 ^ 5 - d / (2 * 3 ^ 5) = d / (2 * 3 ^ 5) := by ring
    rw [← hhalf]
    calc
      d / 3 ^ 5 - d / (2 * 3 ^ 5) ≤
          d / 3 ^ 5 - 600 * initializationPointKernelAdaptedActualMarginError n r
            sourceN referenceN M H deviation tau xEpsilon cosineEpsilon sineEpsilon *
            (1 + initializationPointKernelAdaptedActualMarginError n r sourceN referenceN M H
              deviation tau xEpsilon cosineEpsilon sineEpsilon) ^ 4 := by
        linarith [hbudget']
      _ ≤ G.det := by simpa only [G, w] using htransfer
  refine ⟨hbias, ?_⟩
  intro j
  exact hdetAt j

/-- The pushed-forward complement of the measurable determinant environment
event is bounded by the complete existing raw point-chart failure ledger.
In particular, every charge already inside the raw cosine-image complement,
including its amplitude-cap cost, remains present. -/
theorem measure_map_initializationPointKernelConditionalEnergyDeterminantEnvironmentGoodSet_compl_le
    {n r m sourceN chartN referenceN M : ℕ}
    (hn : n ≠ 0) (hsourceN : 0 < sourceN) (hchartN : 0 < chartN)
    (B A W H deviation tau xEpsilon cosineEpsilon sineEpsilon d biasCap : ℝ)
    (hxEpsilon : 0 ≤ xEpsilon) (hcosineEpsilon : 0 < cosineEpsilon)
    (hsineEpsilon : 0 ≤ sineEpsilon) (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hsmall : initializationFrozenHiddenTaylorGaussianChordUniformError n r M H ≤ 1)
    (hd : 0 < d)
    (hdetRef : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      d ≤ (initializationGaussianChordReferenceTripleKernelFiveTestMatrixGeneral n r
        (uniformSineFeatureLimitPointCompactSection x)).det)
    (hbudget : 600 * initializationPointKernelAdaptedActualMarginError n r sourceN
        referenceN M H deviation tau xEpsilon cosineEpsilon sineEpsilon *
      (1 + initializationPointKernelAdaptedActualMarginError n r sourceN referenceN M H
        deviation tau xEpsilon cosineEpsilon sineEpsilon) ^ 4 ≤ d / (2 * 3 ^ 5))
    (hBcap : B ≤ biasCap) (grid : Fin m → ℝ)
    (hgridChart : ∀ j, grid j ∈ compactifiedChordSourceGrid chartN)
    (hgridIcc : ∀ j, grid j ∈ Set.Icc (-1 : ℝ) 1) :
    ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r))
        (initializationPointKernelConditionalEnergyDeterminantEnvironmentGoodSet
          (n := n) (r := r) (m := m) (M := M)
          grid biasCap (d / (2 * 3 ^ 5)))ᶜ ≤
      ENNReal.ofReal ((((sourceN + 1 : ℕ) : ℝ) ^ 2) *
        (2 * Real.exp (-((n : ℝ) * xEpsilon) ^ 2 /
          (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
            boundedIntervalSubgaussianVariance (-1) 1)))) +
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationFrozenHiddenTaylorCosineImageReferenceGoodEvent
          n r referenceN M B A W H deviation tau cosineEpsilon)ᶜ +
      ∑ x ∈ compactifiedChordSourceGrid chartN,
        ENNReal.ofReal (∑ _ij : Fin 5 × Fin 5,
          4 * Real.exp (-(2 * sineEpsilon) ^ 2 /
            (2 * ∑ _k : Fin n,
              boundedIntervalSubgaussianVariance 0 ((n : ℝ)⁻¹ * (2 * 1) ^ 2)))) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := nonAmplitudeEnvironmentTuple n r
  let C := initializationPointKernelAdaptedActualMarginGoodEvent
    n r sourceN chartN referenceN M B A W H deviation tau xEpsilon cosineEpsilon sineEpsilon
  let D := initializationPointKernelConditionalEnergyDeterminantEnvironmentGoodSet
    (n := n) (r := r) (m := m) (M := M)
    grid biasCap (d / (2 * 3 ^ 5))
  have hD : MeasurableSet D := by
    exact measurableSet_initializationPointKernelConditionalEnergyDeterminantEnvironmentGoodSet
      (n := n) (r := r) (m := m) (M := M) grid biasCap _
  have hsubset : C ⊆ X ⁻¹' D := by
    exact
      initializationPointKernelActualMargin_subset_preimage_detEnvironmentGoodSet
      hn hsourceN hchartN B A W H deviation tau xEpsilon cosineEpsilon sineEpsilon d biasCap
      hxEpsilon hcenter hsmall hd hdetRef hbudget hBcap grid hgridChart hgridIcc
  let hcond := initialization_standardizedOutputAmplitudeEuclideanVector_hasCondDistrib n r
  have hX : AEMeasurable X μ := hcond.aemeasurable_fst
  have hmap : μ (X ⁻¹' Dᶜ) = (μ.map X) Dᶜ := by
    rw [← Measure.map_apply_of_aemeasurable hX hD.compl]
  have hbadSubset : X ⁻¹' Dᶜ ⊆ Cᶜ := by
    intro z hz hC
    exact hz (hsubset hC)
  calc
    (μ.map X) Dᶜ = μ (X ⁻¹' Dᶜ) := hmap.symm
    _ ≤ μ Cᶜ := measure_mono hbadSubset
    _ ≤ _ := measure_initializationPointKernelAdaptedActualMarginGoodEvent_compl_le
      referenceN M B A W H deviation tau xEpsilon cosineEpsilon sineEpsilon
      hn hsourceN hchartN hxEpsilon hcosineEpsilon hsineEpsilon

end

end MMNNTrain
