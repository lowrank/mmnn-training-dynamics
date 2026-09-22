import MMNNTrain.InitializationFrozenHiddenTaylorConditionalReferenceCosineFiveRowMinorAdaptiveBias
import MMNNTrain.InitializationReferenceCosineAnchorColumnEvent
import MMNNTrain.InitializationReferenceCosineAnchorColumnTraceBound
import MMNNTrain.InitializationReferenceCosineAnchorDirectAdaptiveTail

/-! The energy tail from a literal anchor margin, without row concentration. -/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- A literal anchor-column margin supplies the common-energy tail with no complementary-row
concentration charge. -/
theorem measure_compactifiedEnergy_anchorColumnDirectMargin_frequencyUnit_outputBias
    {n r M : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial) (x y : ℝ)
    (S : Finset (Fin n)) (s : Fin 5 → Fin n) (hs : Function.Injective s)
    (hanchor : ∀ i, s i ∈ S) {a q delta covarianceRadius biasCap envelopeRadius sigma u : ℝ}
    (ha : 0 ≤ a) (hdelta : 0 < delta) (hcovarianceRadius : 0 < covarianceRadius)
    (hbiasCap : 0 ≤ biasCap) (henvelopeRadius : 0 < envelopeRadius) (hu : 0 ≤ u)
    (hsigma : 0 < sigma)
    (henergy : q + covarianceRadius *
      (biasCap + target.coefficientSum + envelopeRadius) ^ 2 ≤ u ^ 2 / 3)
    (hsigmaSq : sigma ^ 2 ≤ delta / (5 / (n : ℝ)) ^ 4)
    (hfloor : delta ≤ (a / (5 * (S.card : ℝ) * ((n : ℝ)⁻¹) ^ 2) ^ 4) ^ 5) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | compactifiedChordConditionalCoefficientEnergy n r M target x y
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤ q} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (fun z ↦ (outerFeatureMatrixEnvironmentTuple n r z,
            initializationOuterFeatureAnchorRows n r S z))
          (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGramMarginEvent
            (n := n) (r := r) (M := M) S x y a s)ᶜ +
        ENNReal.ofReal (2 * Real.exp (-biasCap ^ 2 / (2 * (trainableVariance n : ℝ)))) +
          (ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / covarianceRadius ^ 2) +
            ENNReal.ofReal ((1 / 3 : ℝ) / envelopeRadius ^ 2) +
            (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5) := by
  let traceCap : ℝ := 5 * (S.card : ℝ) * ((n : ℝ)⁻¹) ^ 2
  have htraceCap : 0 < traceCap := by
    have hnreal : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hSnonempty : S.Nonempty := ⟨s 0, hanchor 0⟩
    have hScard : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hSnonempty
    exact mul_pos (mul_pos (by norm_num) hScard) (sq_pos_of_pos (inv_pos.mpr hnreal))
  have hminor :=
    measure_map_referenceCosineAdaptiveFiveRowMinorDetEvent_compl_le_of_direct_anchor_margin
    S x y s hs hanchor ha
      (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGramMarginEvent
        (n := n) (r := r) (M := M) S x y a s)
      (measurableSet_frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGramMarginEvent
        (n := n) (r := r) (M := M) S x y a s)
      (fun p hp ↦ hp.2)
      (fun p hp ↦ trace_frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram_le
        (M := M) hn p.1 hp.1 S p.2 x y s)
      (by simpa only [traceCap] using htraceCap) (by simpa only [traceCap] using hfloor)
  have htail := measure_compactifiedEnergy_adaptiveMinor_frequencyUnit_outputBias
    (r := r) (M := M) hn target x y hdelta hcovarianceRadius hbiasCap henvelopeRadius hu hsigma
      henergy hsigmaSq
  exact htail.trans (add_le_add (add_le_add hminor (le_refl _)) (le_refl _))

end

end MMNNTrain
