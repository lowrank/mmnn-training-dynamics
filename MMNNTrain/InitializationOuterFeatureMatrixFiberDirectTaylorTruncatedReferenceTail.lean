import MMNNTrain.InitializationDirectTaylorTargetBasisTestReferenceTransfer
import MMNNTrain.InitializationOuterFeatureMatrixFiberDirectTaylorTruncatedReferenceBridge
import MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordReferenceTailMesh

/-!
The direct-Taylor truncated fiber mean has a literal deterministic-reference
tail.  The proof combines the pathwise Taylor/row-truncation comparison with
the compactified Gaussian-chord reference tail; no random-center wrapper is
introduced.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- The deterministic entry radius supplied by the direct-Taylor comparison
and the compactified Gaussian-chord approximation. -/
def initializationDirectTaylorTruncatedMeanReferenceRadius
    {n r N : ℕ} (target : RealTrigPolynomial) (M : ℕ) (W H deviation tau : ℝ) : ℝ :=
  target.directTaylorTargetBasisTestActualErrorCap (n := n) (r := r) M W H +
    (2 * ∑ _k : Fin n,
      (|(Real.sqrt (n : ℝ))⁻¹| * target.centeredTargetL2BasisRepresentativeEnvelope) *
        (|(Real.sqrt (n : ℝ))⁻¹| * target.centeredTargetL2BasisRepresentativeEnvelope)) *
      (∑ _k : Fin n, ∑ _l : Fin r,
        2 * Real.exp (-W ^ 2 / (2 * (outerWeightVariance r : ℝ)))) +
    (deviation + initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
      n r N tau) * target.centeredTargetL2BasisRepresentativeEnvelope *
      target.centeredTargetL2BasisRepresentativeEnvelope

/-- A direct-Taylor mean-reference failure is covered by the common
environment failure or by the compactified Gaussian-chord reference tail. -/
theorem initializationDirectTaylorTruncatedMeanReferenceTailEvent_subset_environment_union_chord
    {n r M N : ℕ} (target : RealTrigPolynomial) (k : Fin n)
    (hn : n ≠ 0) (hN : 0 < N) (W H deviation tau : ℝ)
    (hW : 0 ≤ W) (hH : 0 ≤ H) (hdeviation : 0 ≤ deviation) (htau : 0 ≤ tau)
    (hdeviation_lt_reference : ∀ x ∈ compactifiedChordSourceGrid N,
      ∀ y ∈ compactifiedChordSourceGrid N,
        deviation < initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y)
    :
    initializationDirectTaylorCompressionTargetGramTruncatedMeanReferenceTailEvent
        target n r M W
        (initializationDirectTaylorTruncatedMeanReferenceRadius
          (n := n) (r := r) (N := N) target M W H deviation tau)
        (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r) ⊆
      (outerFeatureMatrixEnvironmentTuple n r) ⁻¹'
          (outerFeatureMatrixFiberDirectTaylorEnvironmentGoodEvent n r H)ᶜ ∪
        initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCompactifiedEvent
          n r N deviation tau := by
  intro z hz
  by_cases henvironment : outerFeatureMatrixEnvironmentTuple n r z ∈
      outerFeatureMatrixFiberDirectTaylorEnvironmentGoodEvent n r H
  · by_cases hchord : z ∈
        initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCompactifiedEvent
          n r N deviation tau
    · exact Or.inr hchord
    · exfalso
      simp only [initializationDirectTaylorCompressionTargetGramTruncatedMeanReferenceTailEvent,
        finiteTwoGramEntryDeviationBadEvent, finiteTwoEntryBadEvent, Set.mem_iUnion,
        Set.mem_ofPred_eq] at hz
      rcases hz with ⟨i, j, hfar⟩
      have happrox : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
          |outerFeatureMatrixFiberGaussianChordKernel
              (outerFeatureMatrixEnvironmentTuple n r z) x y -
            initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y| ≤
          deviation + initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
            n r N tau := by
        intro x hx y hy
        by_contra hbad
        apply hchord
        exact ⟨x, hx, y, hy, lt_of_not_ge hbad⟩
      have hmean :=
        abs_outerFeatureMatrixFiberDirectTaylorTruncatedMean_sub_populationReference_le_of_mem
        (epsilon := deviation +
          initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
            n r N tau) hn (outerFeatureMatrixEnvironmentTuple n r z) target M hW hH
        (by
          have hmesh : 0 ≤
              initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                n r N tau := by
            unfold initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
            positivity
          exact add_nonneg hdeviation hmesh)
        (by simpa using henvironment) happrox i j
      have hcap := target.sum_directTaylorGramEntrySummandConditionalErrorCap_le_actualErrorCap
        (n := n) (r := r) M hW hH i j
      have hbound :
          |target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedMean
              (outerFeatureMatrixEnvironmentTuple n r z) M
              (outerFeatureMatrixFiberOuterWeightRowGoodSet r W) i j -
            initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
              target n r i j| ≤
          initializationDirectTaylorTruncatedMeanReferenceRadius
            (n := n) (r := r) (N := N) target M W H deviation tau := by
        calc
          _ ≤
              (∑ _k : Fin n,
                target.outerFeatureMatrixFiberDirectTaylorGramEntrySummandConditionalErrorCap
                  (n := n) (r := r) M W H i j) +
              (2 * ∑ _k : Fin n,
                (|(Real.sqrt (n : ℝ))⁻¹| *
                  target.centeredTargetL2BasisRepresentativeEnvelope) *
                (|(Real.sqrt (n : ℝ))⁻¹| *
                  target.centeredTargetL2BasisRepresentativeEnvelope)) *
                (∑ _k : Fin n, ∑ _l : Fin r,
                  2 * Real.exp (-W ^ 2 / (2 * (outerWeightVariance r : ℝ)))) +
              (deviation +
                initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                  n r N tau) * target.centeredTargetL2BasisRepresentativeEnvelope *
                target.centeredTargetL2BasisRepresentativeEnvelope := hmean
          _ ≤ target.directTaylorTargetBasisTestActualErrorCap (n := n) (r := r) M W H +
              (2 * ∑ _k : Fin n,
                (|(Real.sqrt (n : ℝ))⁻¹| *
                  target.centeredTargetL2BasisRepresentativeEnvelope) *
                (|(Real.sqrt (n : ℝ))⁻¹| *
                  target.centeredTargetL2BasisRepresentativeEnvelope)) *
                (∑ _k : Fin n, ∑ _l : Fin r,
                  2 * Real.exp (-W ^ 2 / (2 * (outerWeightVariance r : ℝ)))) +
              (deviation +
                initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                  n r N tau) * target.centeredTargetL2BasisRepresentativeEnvelope *
                target.centeredTargetL2BasisRepresentativeEnvelope := by
            linarith [hcap]
          _ ≤ target.directTaylorTargetBasisTestActualErrorCap (n := n) (r := r) M W H +
              (2 * ∑ _k : Fin n,
                (|(Real.sqrt (n : ℝ))⁻¹| *
                  target.centeredTargetL2BasisRepresentativeEnvelope) *
                (|(Real.sqrt (n : ℝ))⁻¹| *
                  target.centeredTargetL2BasisRepresentativeEnvelope)) *
                (∑ _k : Fin n, ∑ _l : Fin r,
                  2 * Real.exp (-W ^ 2 / (2 * (outerWeightVariance r : ℝ)))) +
              (deviation +
                initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                  n r N tau) * target.centeredTargetL2BasisRepresentativeEnvelope *
                target.centeredTargetL2BasisRepresentativeEnvelope := by
            rfl
          _ = initializationDirectTaylorTruncatedMeanReferenceRadius
              (n := n) (r := r) (N := N) target M W H deviation tau :=
            rfl
      exact (not_lt_of_ge hbound) hfar
  · exact Or.inl henvironment

/-- The direct-Taylor truncated fiber mean has an explicit reference tail
charged by the common environment and compactified chord failures. -/
theorem measureReal_initializationDirectTaylorTruncatedMeanReferenceTail_le
    {n r M N : ℕ} (target : RealTrigPolynomial) (k : Fin n)
    (hn : n ≠ 0) (hr : 0 < r) (hN : 0 < N)
    (profileEpsilon deviation tau W H : ℝ) (hprofileEpsilon : 0 ≤ profileEpsilon)
    (hdeviation : 0 ≤ deviation) (htau : 0 ≤ tau) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hdeviation_lt_reference : ∀ x ∈ compactifiedChordSourceGrid N,
      ∀ y ∈ compactifiedChordSourceGrid N,
        deviation < initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      (initializationDirectTaylorCompressionTargetGramTruncatedMeanReferenceTailEvent
        target n r M W
        (initializationDirectTaylorTruncatedMeanReferenceRadius
          (n := n) (r := r) (N := N) target M W H deviation tau)
        (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r)) ≤
      2 * Real.exp (-H ^ 2 / (2 * (trainableVariance n : ℝ))) +
        (∑ _i : Fin r, 2 * Real.exp (-H ^ 2 / (2 * (trainableVariance n : ℝ)))) +
        (∑ _i : Fin r, ∑ _j : Fin n,
          2 * Real.exp (-H ^ 2 / (2 * (trainableVariance n : ℝ)))) +
        (∑ x ∈ compactifiedChordSourceGrid N, ∑ y : compactifiedChordSourceGrid N,
          initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCharge
            n r x y profileEpsilon deviation +
          2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2))) := by
  have hsubset :=
    initializationDirectTaylorTruncatedMeanReferenceTailEvent_subset_environment_union_chord
      (M := M) target k hn hN W H deviation tau hW hH hdeviation htau hdeviation_lt_reference
  have htuple : Measurable (outerFeatureMatrixEnvironmentTuple n r) := by
    unfold outerFeatureMatrixEnvironmentTuple
    exact measurable_pi_lambda _ fun j ↦
      measurable_pi_apply (j : InitializationCoordinate n r)
  have henv :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        ((outerFeatureMatrixEnvironmentTuple n r) ⁻¹'
          (outerFeatureMatrixFiberDirectTaylorEnvironmentGoodEvent n r H)ᶜ) ≤
        2 * Real.exp (-H ^ 2 / (2 * (trainableVariance n : ℝ))) +
          (∑ _i : Fin r, 2 * Real.exp (-H ^ 2 / (2 * (trainableVariance n : ℝ)))) +
          (∑ _i : Fin r, ∑ _j : Fin n,
            2 * Real.exp (-H ^ 2 / (2 * (trainableVariance n : ℝ)))) := by
    rw [← map_measureReal_apply]
    · exact measureReal_map_outerFeatureMatrixEnvironmentTuple_environmentGoodEvent_compl_le hH
    · exact htuple
    · exact (measurableSet_outerFeatureMatrixFiberDirectTaylorEnvironmentGoodEvent n r H).compl
  calc
    _ ≤ (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (((outerFeatureMatrixEnvironmentTuple n r) ⁻¹'
            (outerFeatureMatrixFiberDirectTaylorEnvironmentGoodEvent n r H)ᶜ) ∪
          initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCompactifiedEvent
            n r N deviation tau) :=
      measureReal_mono hsubset (measure_ne_top _ _)
    _ ≤ (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          ((outerFeatureMatrixEnvironmentTuple n r) ⁻¹'
            (outerFeatureMatrixFiberDirectTaylorEnvironmentGoodEvent n r H)ᶜ) +
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          (initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCompactifiedEvent
            n r N deviation tau) :=
      measureReal_union_le _ _
    _ ≤ _ := by
      exact add_le_add henv
        (referenceAbsTail_compactified_measureReal_le k hn hr hN profileEpsilon deviation tau
          hprofileEpsilon hdeviation hdeviation_lt_reference htau)

end RealTrigPolynomial

end

end MMNNTrain
