import MMNNTrain.InitializationFixedReferenceGaussianSplit

/-!
The conditional-law interface for the fixed-environment high/small/null
amplitude split.  Its only analytic premise is joint measurability of the
environment-dependent spectral pair.  In particular, it does not assert that
the hard threshold projectors currently used by the source satisfy that
premise, nor does it apply the split to the post-first-kick field.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The high amplitude together with the paired small/null remainder at one
fixed complementary environment. -/
noncomputable def sourceThresholdProjectedAmplitudePair {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (τ : ℝ) :
    InitialAmplitudeEuclideanSpace n →
      InitialAmplitudeEuclideanSpace n ×
        (InitialAmplitudeEuclideanSpace n × InitialAmplitudeEuclideanSpace n) :=
  fun xi ↦
    (sourceThresholdSingularProjection e M τ 0 xi,
      (sourceThresholdSingularProjection e M τ 1 xi,
        sourceThresholdSingularProjection e M τ 2 xi))

/-- The conditional law of the three-sector amplitude pair when only the
complementary initialization environment is exposed. -/
noncomputable def initializationSourceThresholdProjectedAmplitudePairConditionalKernel
    (n r M : ℕ) (τ : ℝ) :
    Kernel (NonAmplitudeEnvironment n r)
      (InitialAmplitudeEuclideanSpace n ×
        (InitialAmplitudeEuclideanSpace n × InitialAmplitudeEuclideanSpace n)) :=
  ((Kernel.id ×ₖ Kernel.const (NonAmplitudeEnvironment n r)
    ((initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
      (initializationStandardizedOutputAmplitudeEuclideanVector n r))).map
    (fun ex ↦ sourceThresholdProjectedAmplitudePair ex.1 M τ ex.2))

/-- A measurable three-sector pair has the displayed conditional law given
the complementary environment. -/
theorem initialization_sourceThresholdProjectedAmplitudePair_hasCondDistrib
    (n r M : ℕ) (τ : ℝ) (hpair : Measurable
      (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
        sourceThresholdProjectedAmplitudePair ex.1 M τ ex.2)) :
    HasCondDistrib
      (fun z : InitializationCoordinate n r → ℝ ↦
        sourceThresholdProjectedAmplitudePair (nonAmplitudeEnvironmentTuple n r z) M τ
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z))
      (nonAmplitudeEnvironmentTuple n r)
      (initializationSourceThresholdProjectedAmplitudePairConditionalKernel n r M τ)
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) := by
  have henvironment : Measurable (nonAmplitudeEnvironmentTuple n r) := by
    unfold nonAmplitudeEnvironmentTuple
    exact measurable_pi_lambda _ fun j ↦ measurable_pi_apply (j : InitializationCoordinate n r)
  have hphysical : Measurable (initializationOutputAmplitudeVector n r) := by
    change Measurable (fun z : InitializationCoordinate n r → ℝ ↦
      fun k ↦ z (.outputAmplitude k))
    exact measurable_pi_lambda _ fun k ↦ measurable_pi_apply _
  have hstandardized : Measurable (initializationStandardizedOutputAmplitudeVector n r) :=
    (initialAmplitudeStandardizationContinuousLinearMap n).continuous.measurable.comp hphysical
  have hamp : Measurable (initializationStandardizedOutputAmplitudeEuclideanVector n r) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.continuous.measurable.comp
      hstandardized
  have hindependent :=
    initialization_standardizedOutputAmplitudeEuclideanVector_indepFun_nonAmplitudeEnvironmentTuple
      n r
  simpa only [initializationSourceThresholdProjectedAmplitudePairConditionalKernel] using
    IndepFun.hasCondDistrib_parametric_map hindependent
      henvironment hamp
      (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
        sourceThresholdProjectedAmplitudePair ex.1 M τ ex.2)
      hpair

/-- Every fiber of the conditional pair kernel is the pushforward of the
standardized amplitude law by the corresponding fixed-environment pair. -/
theorem initializationSourceThresholdProjectedAmplitudePairConditionalKernel_apply
    (n r M : ℕ) (τ : ℝ) (hpair : Measurable
      (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
        sourceThresholdProjectedAmplitudePair ex.1 M τ ex.2))
    (e : NonAmplitudeEnvironment n r) :
    initializationSourceThresholdProjectedAmplitudePairConditionalKernel n r M τ e =
      ((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
        (initializationStandardizedOutputAmplitudeEuclideanVector n r)).map
        (sourceThresholdProjectedAmplitudePair e M τ) := by
  ext s hs
  rw [initializationSourceThresholdProjectedAmplitudePairConditionalKernel,
    Kernel.map_apply' _ hpair e hs,
    Kernel.id_prod_apply' _ e (hpair hs), Kernel.const_apply,
    Measure.map_apply (hpair.comp (measurable_const.prodMk measurable_id)) hs]

/-- The two components of every conditional pair-kernel fiber are
independent.  This is a genuine fiber conclusion; joint measurability remains
the explicit premise used to construct the kernel. -/
theorem initialization_sourceThresholdProjectedAmplitudePairConditionalKernel_fiber_indep
    {n r : ℕ} (hn : n ≠ 0) (M : ℕ) (τ : ℝ) (hτ : 0 < τ)
    (hpair : Measurable
      (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
        sourceThresholdProjectedAmplitudePair ex.1 M τ ex.2))
    (e : NonAmplitudeEnvironment n r) :
    IndepFun Prod.fst Prod.snd
      (initializationSourceThresholdProjectedAmplitudePairConditionalKernel n r M τ e) := by
  rw [initializationSourceThresholdProjectedAmplitudePairConditionalKernel_apply n r M τ hpair e]
  apply indepFun_map_of_indepFun_comp
    (hpair.comp (measurable_const.prodMk measurable_id)) measurable_fst measurable_snd
  simpa only [Function.comp_def, sourceThresholdProjectedAmplitudePair] using
    initialization_sourceHighProjectedAmplitude_indepFun_sourceSmallNullProjectedAmplitude_law
      hn e M τ hτ

/-- After observing the complementary environment and the high amplitude, the
small/null amplitude pair has its explicit conditional law.  This packages
the conditional independence step used by an eventual adapted reference-field
argument; it does not establish the required joint measurability premise. -/
theorem initialization_sourceSmallNullProjectedAmplitude_hasCondDistrib_given_environment_high
    {n r : ℕ} (hn : n ≠ 0) (M : ℕ) (τ : ℝ) (hτ : 0 < τ)
    (hpair : Measurable
      (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
        sourceThresholdProjectedAmplitudePair ex.1 M τ ex.2)) :
    HasCondDistrib
      (fun z : InitializationCoordinate n r → ℝ ↦
        (sourceThresholdProjectedAmplitudePair (nonAmplitudeEnvironmentTuple n r z) M τ
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)).snd)
      (fun z : InitializationCoordinate n r → ℝ ↦
        (nonAmplitudeEnvironmentTuple n r z,
          (sourceThresholdProjectedAmplitudePair (nonAmplitudeEnvironmentTuple n r z) M τ
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z)).fst))
      (Kernel.prodMkRight (InitialAmplitudeEuclideanSpace n)
        (initializationSourceThresholdProjectedAmplitudePairConditionalKernel n r M τ).snd)
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let environment := nonAmplitudeEnvironmentTuple n r
  let pair := fun z : InitializationCoordinate n r → ℝ ↦
    sourceThresholdProjectedAmplitudePair (environment z) M τ
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z)
  let κ := initializationSourceThresholdProjectedAmplitudePairConditionalKernel n r M τ
  have hphysical : Measurable (initializationOutputAmplitudeVector n r) := by
    change Measurable (fun z : InitializationCoordinate n r → ℝ ↦
      fun k ↦ z (.outputAmplitude k))
    exact measurable_pi_lambda _ fun k ↦ measurable_pi_apply _
  have hamp : Measurable (initializationStandardizedOutputAmplitudeEuclideanVector n r) := by
    exact (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.continuous.measurable.comp
      ((initialAmplitudeStandardizationContinuousLinearMap n).continuous.measurable.comp hphysical)
  let _ : IsProbabilityMeasure μ := by
    dsimp [μ]
    infer_instance
  let _ : IsProbabilityMeasure
      (μ.map (initializationStandardizedOutputAmplitudeEuclideanVector n r)) :=
    Measure.isProbabilityMeasure_map hamp.aemeasurable
  let _ : IsMarkovKernel κ := by
    rw [κ, initializationSourceThresholdProjectedAmplitudePairConditionalKernel]
    exact Kernel.IsMarkovKernel.map _ hpair
  have hconditional : HasCondDistrib pair environment κ μ := by
    simpa only [pair, environment, κ, μ] using
      initialization_sourceThresholdProjectedAmplitudePair_hasCondDistrib n r M τ hpair
  simpa only [pair, environment, κ, μ] using
    HasCondDistrib.snd_given_fst_of_fiber_indep μ environment pair κ hconditional
      (fun e ↦
        initialization_sourceThresholdProjectedAmplitudePairConditionalKernel_fiber_indep
          hn M τ hτ hpair e)

end

end MMNNTrain
