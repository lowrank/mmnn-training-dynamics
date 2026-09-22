import MMNNTrain.InitializationReferenceCosineAnchorCompactUniformFiberMass
import MMNNTrain.InitializationReferenceCosineAnchorTwoBlockAdaptiveTail

/-!
Two-block tail from compact anchor witnesses.

This is the exact qualitative composition of compact anchor uniformization and
the existing disjoint-block amplifier. It intentionally leaves the probability
of the compact common-environment event and the width dependence of its fiber
mass to the remaining analytic determinant-tail argument.
-/

namespace MMNNTrain

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- Two compact, pointwise interior anchor-witness families produce the
literal two-block adaptive-minor tail. The result is qualitative: `q` is the
larger of the two compact fiber failure charges, not a claimed inverse-log
bound. -/
theorem exists_referenceCosineAdaptiveFiveRowMinor_tail_of_twoCompactAnchorWitnesses
    {n r M : ℕ} (hn : n ≠ 0) (hr : r ≠ 0)
    (S T : Finset (Fin n)) (hST : Disjoint S T) (x y : ℝ)
    (sS sT : Fin 5 → Fin n) (hsS : Function.Injective sS)
    (hsT : Function.Injective sT) (hanchorS : ∀ i, sS i ∈ S)
    (hanchorT : ∀ i, sT i ∈ T)
    {K : Set ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)}
    (hKmeasurable : MeasurableSet K) (hKcompact : IsCompact K) (hKne : K.Nonempty)
    (hfrequency : ∀ e ∈ K,
      e ∈ outerFeatureMatrixEnvironmentInnerFrequencyUnitEvent n r)
    (hpointS : ∀ e ∈ K, ∃ anchor : S → ℝ × (Fin r → ℝ),
      (∀ k, (anchor k).1 ∈ Set.Ioo (-Real.pi) Real.pi) ∧
        0 < (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram
          (M := M) e S anchor x y sS).det)
    (hpointT : ∀ e ∈ K, ∃ anchor : T → ℝ × (Fin r → ℝ),
      (∀ k, (anchor k).1 ∈ Set.Ioo (-Real.pi) Real.pi) ∧
        0 < (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram
          (M := M) e T anchor x y sT).det) :
    ∃ aS : ℝ, 0 < aS ∧ ∃ cS : ℝ≥0∞, 0 < cS ∧
      ∃ aT : ℝ, 0 < aT ∧ ∃ cT : ℝ≥0∞, 0 < cT ∧ ∃ q : ℝ≥0∞,
        q = max (1 - cS) (1 - cT) ∧ ∀ {d : ℝ},
          d ≤ (aS / (5 * (S.card : ℝ) * ((n : ℝ)⁻¹) ^ 2) ^ 4) ^ 5 →
          d ≤ (aT / (5 * (T.card : ℝ) * ((n : ℝ)⁻¹) ^ 2) ^ 4) ^ 5 →
          (initializationProbabilitySpace n r :
            Measure (InitializationCoordinate n r → ℝ)).map
              (nonAmplitudeEnvironmentTuple n r)
              (frozenHiddenTaylorConditionalReferenceCosineAdaptiveFiveRowMinorDetEvent
                (n := n) (r := r) (M := M) x y d)ᶜ ≤
            (initializationProbabilitySpace n r :
              Measure (InitializationCoordinate n r → ℝ)).map
                (outerFeatureMatrixEnvironmentTuple n r) Kᶜ + q * q := by
  obtain ⟨aS, haS, cS, hcS, hfailureS⟩ :=
    exists_pos_uniform_anchorColumnMargin_failure_of_isCompact
      (M := M) hn hr S x y sS hKcompact hKne hfrequency hpointS
  obtain ⟨aT, haT, cT, hcT, hfailureT⟩ :=
    exists_pos_uniform_anchorColumnMargin_failure_of_isCompact
      (M := M) hn hr T x y sT hKcompact hKne hfrequency hpointT
  have hkernelS :=
    ae_initializationOuterFeatureMatrixConditionalKernel_anchorMargin_failure_le_of_forall_on
      (M := M) S x y aS sS hfailureS
  have hkernelT :=
    ae_initializationOuterFeatureMatrixConditionalKernel_anchorMargin_failure_le_of_forall_on
      (M := M) T x y aT sT hfailureT
  let q : ℝ≥0∞ := max (1 - cS) (1 - cT)
  have hsmallS : ∀ᵐ e ∂(initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
        (outerFeatureMatrixEnvironmentTuple n r),
      e ∈ K → initializationOuterFeatureMatrixConditionalKernel n r e
        ((initializationOuterFeatureAnchorProjection (r := r) S) ⁻¹'
          (Prod.mk e ⁻¹'
            frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGramMarginEvent
              (n := n) (r := r) (M := M) S x y aS sS)ᶜ) ≤ q := by
    filter_upwards [hkernelS] with e he hmem
    exact (he hmem).trans (le_max_left _ _)
  have hsmallT : ∀ᵐ e ∂(initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
        (outerFeatureMatrixEnvironmentTuple n r),
      e ∈ K → initializationOuterFeatureMatrixConditionalKernel n r e
        ((initializationOuterFeatureAnchorProjection (r := r) T) ⁻¹'
          (Prod.mk e ⁻¹'
            frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGramMarginEvent
              (n := n) (r := r) (M := M) T x y aT sT)ᶜ) ≤ q := by
    filter_upwards [hkernelT] with e he hmem
    exact (he hmem).trans (le_max_right _ _)
  refine ⟨aS, haS, cS, hcS, aT, haT, cT, hcT, q, rfl, ?_⟩
  intro d hfloorS hfloorT
  exact measure_map_referenceCosineAdaptiveFiveRowMinorDetEvent_compl_le_two_anchor_blocks
    (M := M) hn S T hST x y sS sT hsS hsT hanchorS hanchorT haS.le haT.le
    hfloorS hfloorT hKmeasurable hsmallS hsmallT

end

end MMNNTrain
