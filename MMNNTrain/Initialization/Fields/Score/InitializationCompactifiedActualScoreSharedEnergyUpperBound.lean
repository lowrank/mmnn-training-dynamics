import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedChordConditionalAmplitudeTailTransport
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorWeightedCosineEnergy
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryCompactifiedFiniteNet
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationNonAmplitudeFrequencySupport

/-!
# Upper bound for the shared compactified-score coefficient energy

This deterministic cap sits below both the shared-energy probability ledger
and the adaptive covariance atlas, avoiding a dependency cycle between them.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- A coordinate cap and an unmultiplied residual cap bound the common
coefficient energy simultaneously at every compactified endpoint. -/
theorem initializationCommonSectionEnergy_compactifiedChord_le_of_shared_caps
    {n r M : ℕ} (hn : n ≠ 0) (z : InitializationCoordinate n r → ℝ)
    (target : RealTrigPolynomial) {amplitudeCap residualCap : ℝ}
    (hamplitudeCap : 0 ≤ amplitudeCap)
    (hfrequency : nonAmplitudeEnvironmentTuple n r z ∈
      nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r)
    (hamplitude : ∀ k, |EuclideanSpace.equiv (Fin n) ℝ
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z) k| ≤ amplitudeCap)
    (hresidual : ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z) target.eval
      (fun _ ↦ 1) target.continuous_eval continuous_const‖ ≤ residualCap)
    (p : CompactifiedChordEndpoint) :
    initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy n r M target.eval
      (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily
        n r 5 p.1.1 p.1.2)
      (outerWeightMatrixEnvironmentTuple n r z,
        (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M z).fst) ≤ amplitudeCap ^ 2 * residualCap ^ 2 := by
  rw [initializationCommonSectionEnergy_compactifiedChord_eq_conditional hn]
  have hcap := compactifiedChordConditionalCoefficientEnergy_le_of_standardized_cap
    (M := M) hn (nonAmplitudeEnvironmentTuple n r z)
    (initializationStandardizedOutputAmplitudeEuclideanVector n r z)
    target p.1.1 p.1.2 hamplitudeCap hamplitude
  have hsection :
      ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) target.eval
        (nonAmplitudeEnvironmentCompactifiedChordSection n r p.1.1 p.1.2
          (nonAmplitudeEnvironmentTuple n r z)) target.continuous_eval
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r p.1.1 p.1.2
          (nonAmplitudeEnvironmentTuple n r z))‖ ≤
        ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M
          (nonAmplitudeEnvironmentTuple n r z)
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z) target.eval
          (fun _ ↦ 1) target.continuous_eval continuous_const‖ := by
    let z' := nonAmplitudeEnvironmentAmplitudeLift n r
      (nonAmplitudeEnvironmentTuple n r z)
      (physicalInitialAmplitudeOfEuclidean
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z))
    let oe := outerWeightMatrixEnvironmentTuple n r z'
    let A := initializationOuterWeightMatrix n r z'
    let v := nonAmplitudeEnvironmentCompactifiedChordSection n r p.1.1 p.1.2
      (nonAmplitudeEnvironmentTuple n r z)
    let fv := outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2
      n r M oe A target.eval v target.continuous_eval
      (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r p.1.1 p.1.2
        (nonAmplitudeEnvironmentTuple n r z))
    let fone := outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2
      n r M oe A target.eval (fun _ ↦ 1) target.continuous_eval continuous_const
    change ‖fv‖ ≤ ‖fone‖
    have hbound : ‖fv‖ ≤ 1 * ‖fone‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2_coeFn_ae
        n r M oe A target.eval v target.continuous_eval
          (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r p.1.1 p.1.2
            (nonAmplitudeEnvironmentTuple n r z)),
        outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2_coeFn_ae
          n r M oe A target.eval (fun _ ↦ 1) target.continuous_eval continuous_const]
        with s hs hone
      rw [hs, hone]
      simp only [outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSection,
        Real.norm_eq_abs, mul_one, abs_mul, one_mul]
      simpa only [v, mul_one] using
        mul_le_mul_of_nonneg_left
          (abs_nonAmplitudeEnvironmentCompactifiedChordSection_le_one_of_mem hn
            (nonAmplitudeEnvironmentTuple n r z) hfrequency p.1.1 p.1.2 s)
          (abs_nonneg (outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual
            n r M oe A target.eval s))
    simpa only [one_mul] using hbound
  calc
    compactifiedChordConditionalCoefficientEnergy n r M target p.1.1 p.1.2
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤
      amplitudeCap ^ 2 * ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) target.eval
        (nonAmplitudeEnvironmentCompactifiedChordSection n r p.1.1 p.1.2
          (nonAmplitudeEnvironmentTuple n r z)) target.continuous_eval
        (by
          unfold nonAmplitudeEnvironmentCompactifiedChordSection
          exact continuous_outerWeightMatrixEnvironmentCompactifiedChordSection n r
            p.1.1 p.1.2 (outerWeightMatrixEnvironmentTuple n r
              (nonAmplitudeEnvironmentLift n r (nonAmplitudeEnvironmentTuple n r z))))‖ ^ 2 :=
      hcap
    _ ≤ amplitudeCap ^ 2 * residualCap ^ 2 := by
      gcongr
      exact hsection.trans hresidual

#print axioms initializationCommonSectionEnergy_compactifiedChord_le_of_shared_caps

end

end MMNNTrain
