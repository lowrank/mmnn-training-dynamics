import MMNNTrain.InitializationAmplitudeProjectedGaussian
import MMNNTrain.InitializationParametricConditionalLaw

/-!
The fixed-environment conditional-Gaussian split.  Once a non-amplitude
environment and its threshold projectors are fixed, every measurable
selection from the high amplitude component is independent of the paired
small/null amplitude remainder.  This does not condition on a random,
environment-dependent projector or prove an adaptive concentration bound.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- At a fixed complementary environment, the high projected standardized
amplitude is independent of the paired small/null projected remainder. -/
theorem initialization_sourceHighProjectedAmplitude_indepFun_sourceSmallNullProjectedAmplitude
    {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r) (M : ℕ)
    (τ : ℝ) (hτ : 0 < τ) :
    IndepFun
      (fun z => sourceThresholdSingularProjection e M τ 0
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z))
      (fun z =>
        (sourceThresholdSingularProjection e M τ 1
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z),
         sourceThresholdSingularProjection e M τ 2
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  let X : Fin 3 → (InitializationCoordinate n r → ℝ) →
      InitialAmplitudeEuclideanSpace n :=
    fun i z => sourceThresholdSingularProjection e M τ i
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z)
  have hX := initialization_sourceThresholdProjectedAmplitude_iIndepFun
    hn e M τ hτ
  have hmeas : ∀ i, AEMeasurable (X i)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
    intro i
    dsimp [X]
    exact (initialization_sourceThresholdProjectedAmplitude_hasGaussianLaw
      e M τ).aemeasurable.eval i
  have hsmallNull : IndepFun (fun z => (X 1 z, X 2 z)) (X 0)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) :=
    hX.indepFun_prodMk₀ hmeas 1 2 0 (by decide) (by decide)
  simpa only [X] using hsmallNull.symm

/-- Any measurable fixed-environment reference selection from the high
projected amplitude remains independent of the small/null Gaussian pair. -/
theorem initialization_sourceHighSelection_indepFun_sourceSmallNullProjectedAmplitude
    {n r : ℕ} {E : Type*} [MeasurableSpace E]
    (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r) (M : ℕ)
    (τ : ℝ) (hτ : 0 < τ) (selection : InitialAmplitudeEuclideanSpace n → E)
    (hselection : Measurable selection) :
    IndepFun
      (fun z => selection (sourceThresholdSingularProjection e M τ 0
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)))
      (fun z =>
        (sourceThresholdSingularProjection e M τ 1
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z),
         sourceThresholdSingularProjection e M τ 2
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  have h := initialization_sourceHighProjectedAmplitude_indepFun_sourceSmallNullProjectedAmplitude
    hn e M τ hτ
  simpa only [Function.comp_def, id_eq] using h.comp hselection measurable_id

/-- At a fixed complementary environment, the high spectral amplitude and the
small/null pair are independent under the law of the standardized amplitude
itself.  This is the fiber statement needed by a later conditional kernel; it
does not provide the missing joint measurability of the environment-dependent
hard spectral projectors. -/
theorem initialization_sourceHighProjectedAmplitude_indepFun_sourceSmallNullProjectedAmplitude_law
    {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r) (M : ℕ)
    (τ : ℝ) (hτ : 0 < τ) :
    IndepFun
      (fun xi ↦ sourceThresholdSingularProjection e M τ 0 xi)
      (fun xi ↦
        (sourceThresholdSingularProjection e M τ 1 xi,
         sourceThresholdSingularProjection e M τ 2 xi))
      ((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
        (initializationStandardizedOutputAmplitudeEuclideanVector n r)) := by
  have hphysical : Measurable (initializationOutputAmplitudeVector n r) := by
    change Measurable (fun z : InitializationCoordinate n r → ℝ ↦
      fun k ↦ z (.outputAmplitude k))
    exact measurable_pi_lambda _ fun k ↦ measurable_pi_apply _
  have hstandardized : Measurable (initializationStandardizedOutputAmplitudeVector n r) :=
    (initialAmplitudeStandardizationContinuousLinearMap n).continuous.measurable.comp hphysical
  have hinput : Measurable (initializationStandardizedOutputAmplitudeEuclideanVector n r) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.continuous.measurable.comp
      hstandardized
  apply indepFun_map_of_indepFun_comp hinput
  · exact (sourceThresholdSingularProjection e M τ 0).continuous.measurable
  · exact ((sourceThresholdSingularProjection e M τ 1).continuous.measurable).prodMk
      (sourceThresholdSingularProjection e M τ 2).continuous.measurable
  · simpa only [Function.comp_def] using
      initialization_sourceHighProjectedAmplitude_indepFun_sourceSmallNullProjectedAmplitude
        hn e M τ hτ

end

end MMNNTrain
