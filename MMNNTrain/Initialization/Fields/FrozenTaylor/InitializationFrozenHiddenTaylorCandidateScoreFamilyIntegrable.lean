import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorCandidateScoreFamilyComparison

/-!
Continuity-based integrability for the exact and finite hidden-Taylor score
integrands appearing in finite-family comparison.  This removes only those
analytic side conditions on the normalized compact source interval.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

private theorem continuous_initialOuterFeatureFromEnvironment_forCandidateScoreFamily
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (k : Fin n) :
    Continuous (fun x ↦ initialOuterFeatureFromEnvironment e k x) := by
  have hEq : (fun x ↦ initialOuterFeatureFromEnvironment e k x) =
      outerFeature (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 k := by
    funext x
    rw [← initialOuterFeatureFromEnvironment_nonAmplitudeEnvironmentTuple
      (nonAmplitudeEnvironmentLift n r e) k x,
      nonAmplitudeEnvironmentTuple_nonAmplitudeEnvironmentLift]
  rw [hEq]
  exact continuous_outerFeature _ _ k

private theorem continuous_initialOutputAmplitudeLinearMap_forCandidateScoreFamily
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (a : Fin n → ℝ) :
    Continuous (fun x ↦ initialOutputAmplitudeLinearMap e x a) := by
  unfold initialOutputAmplitudeLinearMap
  change Continuous (fun x ↦ ∑ k, a k * initialOuterFeatureFromEnvironment e k x)
  apply continuous_finsetSum Finset.univ
  intro k _
  exact continuous_const.mul
    (continuous_initialOuterFeatureFromEnvironment_forCandidateScoreFamily e k)

private theorem continuous_initialHiddenResponseLinearMap_forCandidateScoreFamily
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (a : Fin n → ℝ) (i : Fin r) :
    Continuous (fun x ↦ initialHiddenResponseLinearMap e i x a) := by
  unfold initialHiddenResponseLinearMap
  change Continuous (fun x ↦ ∑ k, a k * Real.cos (initialOuterPhaseFromEnvironment e k x) *
    initialOuterWeightFromEnvironment e k i)
  apply continuous_finsetSum Finset.univ
  intro k _
  rw [show (fun x ↦ a k * Real.cos (initialOuterPhaseFromEnvironment e k x) *
      initialOuterWeightFromEnvironment e k i) =
      fun x ↦ a k * initialHiddenResponseFeature e k i x by
        funext x
        unfold initialHiddenResponseFeature
        ring]
  exact continuous_const.mul (continuous_initialHiddenResponseFeature e k i)

private theorem continuous_outerPhaseHiddenTaylorCandidate_forCandidateScoreFamily
    {n r : ℕ} (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (k : Fin n) (M : ℕ) :
    Continuous (outerPhaseHiddenTaylorCandidate fixed trainable k M) := by
  unfold outerPhaseHiddenTaylorCandidate
  apply continuous_const.add
  apply continuous_finsetSum Finset.univ
  intro i _
  exact continuous_const.mul
    (continuous_sourcePolynomialTest
      (sourceTaylorPolynomial (hiddenCoordinate fixed trainable i) M))

private theorem continuous_initializationFullEntryHiddenTaylorOutputAmplitudeCandidate
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) (M : ℕ) :
    Continuous (initializationFullEntryHiddenTaylorOutputAmplitudeCandidate z M) := by
  unfold initializationFullEntryHiddenTaylorOutputAmplitudeCandidate
  apply continuous_finsetSum Finset.univ
  intro k _
  exact continuous_const.mul (Real.continuous_sin.comp
    (continuous_outerPhaseHiddenTaylorCandidate_forCandidateScoreFamily (decodeInitialization z).1
      (decodeInitialization z).2 k M))

private theorem continuous_initializationFullEntryHiddenTaylorResponseCandidate
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) (M : ℕ) (i : Fin r) :
    Continuous (initializationFullEntryHiddenTaylorResponseCandidate z M i) := by
  unfold initializationFullEntryHiddenTaylorResponseCandidate
  apply continuous_finsetSum Finset.univ
  intro k _
  rw [show (fun x ↦ (decodeInitialization z).2.outputAmplitude k *
      outerWeightCosineHiddenTaylorCandidate (decodeInitialization z).1
        (decodeInitialization z).2 k i M x) =
      fun x ↦ (decodeInitialization z).2.outputAmplitude k *
        (Real.cos (outerPhaseHiddenTaylorCandidate (decodeInitialization z).1
          (decodeInitialization z).2 k M x) * (decodeInitialization z).1.outerWeight k i) by
        funext x
        unfold outerWeightCosineHiddenTaylorCandidate
        rfl]
  exact continuous_const.mul ((Real.continuous_cos.comp
    (continuous_outerPhaseHiddenTaylorCandidate_forCandidateScoreFamily (decodeInitialization z).1
      (decodeInitialization z).2 k M)).mul continuous_const)

/-- A continuous target and continuous finite source sections discharge both
integrability hypotheses in the finite exact-score/Taylor-score comparison. -/
theorem initializationFrozenHiddenTaylorCandidateScoreFamilyComparison_integrable_of_continuous
    {n r q : ℕ} (z : InitializationCoordinate n r → ℝ) (M : ℕ) (target : ℝ → ℝ)
    (v : Fin q → ℝ → ℝ) (a : Fin q → Fin r) (htarget : Continuous target)
    (hv : ∀ j, Continuous (v j)) :
    (∀ j, Integrable (fun y ↦
      (initialResidualOffset (nonAmplitudeEnvironmentTuple n r z) target y +
        initialOutputAmplitudeLinearMap (nonAmplitudeEnvironmentTuple n r z) y
          (initializationOutputAmplitudeVector n r z)) *
        initialHiddenResponseLinearMap (nonAmplitudeEnvironmentTuple n r z) (a j) y
          (initializationOutputAmplitudeVector n r z) * v j y)
      normalizedIntervalMeasure) ∧
    (∀ j, Integrable (fun y ↦
      (initialResidualOffset (nonAmplitudeEnvironmentTuple n r z) target y +
        initializationFullEntryHiddenTaylorOutputAmplitudeCandidate z M y) *
        initializationFullEntryHiddenTaylorResponseCandidate z M (a j) y * v j y)
      normalizedIntervalMeasure) := by
  constructor
  · intro j
    have hcontinuous : Continuous (fun y ↦
        (initialResidualOffset (nonAmplitudeEnvironmentTuple n r z) target y +
          initialOutputAmplitudeLinearMap (nonAmplitudeEnvironmentTuple n r z) y
            (initializationOutputAmplitudeVector n r z)) *
          initialHiddenResponseLinearMap (nonAmplitudeEnvironmentTuple n r z) (a j) y
            (initializationOutputAmplitudeVector n r z) * v j y) :=
      (((continuous_const.sub htarget).add
        (continuous_initialOutputAmplitudeLinearMap_forCandidateScoreFamily
          (nonAmplitudeEnvironmentTuple n r z) (initializationOutputAmplitudeVector n r z))).mul
        (continuous_initialHiddenResponseLinearMap_forCandidateScoreFamily
          (nonAmplitudeEnvironmentTuple n r z) (initializationOutputAmplitudeVector n r z)
          (a j))).mul (hv j)
    rw [normalizedIntervalMeasure]
    exact hcontinuous.integrableOn_Icc.smul_measure (by norm_num)
  · intro j
    have hcontinuous : Continuous (fun y ↦
        (initialResidualOffset (nonAmplitudeEnvironmentTuple n r z) target y +
          initializationFullEntryHiddenTaylorOutputAmplitudeCandidate z M y) *
          initializationFullEntryHiddenTaylorResponseCandidate z M (a j) y * v j y) :=
      (((continuous_const.sub htarget).add
        (continuous_initializationFullEntryHiddenTaylorOutputAmplitudeCandidate z M)).mul
        (continuous_initializationFullEntryHiddenTaylorResponseCandidate z M (a j))).mul (hv j)
    rw [normalizedIntervalMeasure]
    exact hcontinuous.integrableOn_Icc.smul_measure (by norm_num)

end

end MMNNTrain
