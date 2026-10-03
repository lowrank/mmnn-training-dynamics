import MMNNTrain.Initialization.EntryKick.Reference.InitializationPostKickStrictReferenceCandidate
import MMNNTrain.Model.Initialization.InitializationDecodedJointRegularity
import MMNNTrain.Model.Analysis.ParametricL2Icc

/-!
Scalar regularity of the literal frozen-high one-kick reference.

The fixed and trainable parameter records deliberately have no topological
instances.  This file therefore works with the continuous finite coordinate
map of the literal frozen-high sample, proves continuity of each scalar
population-gradient coordinate by the compact-source integral lemma, and
then transfers those facts to the four literal one-kick parameter blocks.
The resulting joint continuity of the pointwise outer feature is precisely
the scalar input needed for the compact-interval `Lp` lift; that lift is kept
separate so no representation of a random `Lp` field is silently assumed.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The literal frozen-high sample, viewed as a map of its two conditioning
variables into the finite initialization coordinate space. -/
noncomputable def initializationPostFirstKickStrictFrozenHighSampleMap
    {n r : ℕ} :
    NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n →
      InitializationCoordinate n r → ℝ :=
  fun eh ↦ initializationPostFirstKickStrictFrozenHighSample eh.1 eh.2

/-- Reinserting an arbitrary physical output-amplitude vector into a fixed
non-amplitude environment is continuous in all finite coordinates. -/
theorem continuous_nonAmplitudeEnvironmentAmplitudeLift_uncurry (n r : ℕ) :
    Continuous (fun ea : NonAmplitudeEnvironment n r × (Fin n → ℝ) ↦
      nonAmplitudeEnvironmentAmplitudeLift n r ea.1 ea.2) := by
  unfold nonAmplitudeEnvironmentAmplitudeLift
  exact continuous_pi fun c ↦ by
    cases c with
    | outputAmplitude k => exact (continuous_apply k).comp continuous_snd
    | innerFrequency j => exact (continuous_apply _).comp continuous_fst
    | innerPhase j => exact (continuous_apply _).comp continuous_fst
    | outerWeight k i => exact (continuous_apply _).comp continuous_fst
    | outerBias k => exact (continuous_apply _).comp continuous_fst
    | outputBias => exact (continuous_apply _).comp continuous_fst
    | hiddenBias i => exact (continuous_apply _).comp continuous_fst
    | hiddenWeight i j => exact (continuous_apply _).comp continuous_fst

private theorem continuous_frozenHighPhysicalAmplitude {n r : ℕ} :
    Continuous (fun eh : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      (Real.sqrt (n : ℝ))⁻¹ • EuclideanSpace.equiv (Fin n) ℝ eh.2) := by
  have hequivalence : Continuous (fun eh : NonAmplitudeEnvironment n r ×
      InitialAmplitudeEuclideanSpace n ↦ EuclideanSpace.equiv (Fin n) ℝ eh.2) :=
    (EuclideanSpace.equiv (Fin n) ℝ).continuous.comp continuous_snd
  exact (continuous_const : Continuous (fun _ : NonAmplitudeEnvironment n r ×
    InitialAmplitudeEuclideanSpace n ↦ (Real.sqrt (n : ℝ))⁻¹)).smul hequivalence

/-- The literal frozen-high sample is continuous in the non-amplitude
environment and exposed high Euclidean amplitude. -/
theorem continuous_initializationPostFirstKickStrictFrozenHighSampleMap {n r : ℕ} :
    Continuous (initializationPostFirstKickStrictFrozenHighSampleMap (n := n) (r := r)) := by
  change Continuous (fun eh : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
    nonAmplitudeEnvironmentAmplitudeLift n r eh.1
      ((Real.sqrt (n : ℝ))⁻¹ • EuclideanSpace.equiv (Fin n) ℝ eh.2))
  exact (continuous_nonAmplitudeEnvironmentAmplitudeLift_uncurry n r).comp
    (continuous_fst.prodMk continuous_frozenHighPhysicalAmplitude)

/-- Every scalar coordinate of the literal frozen-high sample is continuous. -/
theorem continuous_initializationPostFirstKickStrictFrozenHighSample_coordinate
    {n r : ℕ} (c : InitializationCoordinate n r) :
    Continuous (fun eh : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      initializationPostFirstKickStrictFrozenHighSample eh.1 eh.2 c) :=
  (continuous_apply c).comp
    continuous_initializationPostFirstKickStrictFrozenHighSampleMap

private theorem continuous_frozenHigh_initial_outputBias {n r : ℕ} :
    Continuous (fun eh : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      (decodeInitialization
        (initializationPostFirstKickStrictFrozenHighSampleMap eh)).2.outputBias) := by
  change Continuous (fun eh : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
    initializationPostFirstKickStrictFrozenHighSampleMap eh .outputBias)
  exact (continuous_apply .outputBias).comp
    continuous_initializationPostFirstKickStrictFrozenHighSampleMap

private theorem continuous_frozenHigh_initial_outputAmplitude {n r : ℕ} (k : Fin n) :
    Continuous (fun eh : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      (decodeInitialization
        (initializationPostFirstKickStrictFrozenHighSampleMap eh)).2.outputAmplitude k) := by
  change Continuous (fun eh : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
    initializationPostFirstKickStrictFrozenHighSampleMap eh (.outputAmplitude k))
  exact (continuous_apply (.outputAmplitude k)).comp
    continuous_initializationPostFirstKickStrictFrozenHighSampleMap

private theorem continuous_frozenHigh_initial_hiddenBias {n r : ℕ} (i : Fin r) :
    Continuous (fun eh : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      (decodeInitialization
        (initializationPostFirstKickStrictFrozenHighSampleMap eh)).2.hiddenBias i) := by
  change Continuous (fun eh : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
    initializationPostFirstKickStrictFrozenHighSampleMap eh (.hiddenBias i))
  exact (continuous_apply (.hiddenBias i)).comp
    continuous_initializationPostFirstKickStrictFrozenHighSampleMap

private theorem continuous_frozenHigh_initial_hiddenWeight {n r : ℕ}
    (i : Fin r) (j : Fin n) :
    Continuous (fun eh : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      (decodeInitialization
        (initializationPostFirstKickStrictFrozenHighSampleMap eh)).2.hiddenWeight i j) := by
  change Continuous (fun eh : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
    initializationPostFirstKickStrictFrozenHighSampleMap eh (.hiddenWeight i j))
  exact (continuous_apply (.hiddenWeight i j)).comp
    continuous_initializationPostFirstKickStrictFrozenHighSampleMap

/-- The literal frozen-high one-kick output bias is continuous in the exposed
environment and high amplitude. -/
theorem continuous_initializationPostFirstKickStrictFrozenHighParameters_outputBias
    (target : RealTrigPolynomial) {n r : ℕ} (eta : ℝ) :
    Continuous (fun eh : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      (initializationPostFirstKickStrictFrozenHighParameters target eta eh.1 eh.2).outputBias) := by
  change Continuous (fun eh : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
    (decodeInitialization (initializationPostFirstKickStrictFrozenHighSampleMap eh)).2.outputBias -
      eta * (populationGradient
        (decodeInitialization (initializationPostFirstKickStrictFrozenHighSampleMap eh)).1
        (decodeInitialization (initializationPostFirstKickStrictFrozenHighSampleMap eh)).2
        target.eval).outputBias)
  exact (continuous_frozenHigh_initial_outputBias).sub
    (continuous_const.mul
      (continuous_decoded_populationGradient_outputBias
        initializationPostFirstKickStrictFrozenHighSampleMap
        continuous_initializationPostFirstKickStrictFrozenHighSampleMap target.continuous_eval))

/-- Every literal frozen-high one-kick output-amplitude coordinate is
continuous in the exposed environment and high amplitude. -/
theorem continuous_initializationPostFirstKickStrictFrozenHighParameters_outputAmplitude
    (target : RealTrigPolynomial) {n r : ℕ} (eta : ℝ) (k : Fin n) :
    Continuous (fun eh : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      (initializationPostFirstKickStrictFrozenHighParameters target eta eh.1 eh.2).outputAmplitude
        k) := by
  change Continuous (fun eh : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
    (decodeInitialization
      (initializationPostFirstKickStrictFrozenHighSampleMap eh)).2.outputAmplitude k -
      eta * (populationGradient
        (decodeInitialization (initializationPostFirstKickStrictFrozenHighSampleMap eh)).1
        (decodeInitialization (initializationPostFirstKickStrictFrozenHighSampleMap eh)).2
        target.eval).outputAmplitude k)
  exact (continuous_frozenHigh_initial_outputAmplitude k).sub
    (continuous_const.mul
      (continuous_decoded_populationGradient_outputAmplitude
        initializationPostFirstKickStrictFrozenHighSampleMap
        continuous_initializationPostFirstKickStrictFrozenHighSampleMap target.continuous_eval k))

/-- Every literal frozen-high one-kick hidden-bias coordinate is continuous
in the exposed environment and high amplitude. -/
theorem continuous_initializationPostFirstKickStrictFrozenHighParameters_hiddenBias
    (target : RealTrigPolynomial) {n r : ℕ} (eta : ℝ) (i : Fin r) :
    Continuous (fun eh : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      (initializationPostFirstKickStrictFrozenHighParameters target eta eh.1 eh.2).hiddenBias
        i) := by
  change Continuous (fun eh : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
    (decodeInitialization
      (initializationPostFirstKickStrictFrozenHighSampleMap eh)).2.hiddenBias i -
      eta * (populationGradient
        (decodeInitialization (initializationPostFirstKickStrictFrozenHighSampleMap eh)).1
        (decodeInitialization (initializationPostFirstKickStrictFrozenHighSampleMap eh)).2
        target.eval).hiddenBias i)
  exact (continuous_frozenHigh_initial_hiddenBias i).sub
    (continuous_const.mul
      (continuous_decoded_populationGradient_hiddenBias
        initializationPostFirstKickStrictFrozenHighSampleMap
        continuous_initializationPostFirstKickStrictFrozenHighSampleMap target.continuous_eval i))

/-- Every literal frozen-high one-kick hidden-weight coordinate is continuous
in the exposed environment and high amplitude. -/
theorem continuous_initializationPostFirstKickStrictFrozenHighParameters_hiddenWeight
    (target : RealTrigPolynomial) {n r : ℕ} (eta : ℝ) (i : Fin r) (j : Fin n) :
    Continuous (fun eh : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      (initializationPostFirstKickStrictFrozenHighParameters target eta eh.1 eh.2).hiddenWeight
        i j) := by
  change Continuous (fun eh : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
    (decodeInitialization
      (initializationPostFirstKickStrictFrozenHighSampleMap eh)).2.hiddenWeight i j -
      eta * (populationGradient
        (decodeInitialization (initializationPostFirstKickStrictFrozenHighSampleMap eh)).1
        (decodeInitialization (initializationPostFirstKickStrictFrozenHighSampleMap eh)).2
        target.eval).hiddenWeight i j)
  exact (continuous_frozenHigh_initial_hiddenWeight i j).sub
    (continuous_const.mul
      (continuous_decoded_populationGradient_hiddenWeight
        initializationPostFirstKickStrictFrozenHighSampleMap
        continuous_initializationPostFirstKickStrictFrozenHighSampleMap target.continuous_eval i j))

private theorem continuous_frozenHigh_initial_outerBias {n r : ℕ} (k : Fin n) :
    Continuous (fun eh : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      (decodeInitialization
        (initializationPostFirstKickStrictFrozenHighSampleMap eh)).1.outerBias k) := by
  change Continuous (fun eh : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
    initializationPostFirstKickStrictFrozenHighSampleMap eh (.outerBias k))
  exact (continuous_apply (.outerBias k)).comp
    continuous_initializationPostFirstKickStrictFrozenHighSampleMap

private theorem continuous_frozenHigh_initial_outerWeight {n r : ℕ}
    (k : Fin n) (i : Fin r) :
    Continuous (fun eh : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      (decodeInitialization
        (initializationPostFirstKickStrictFrozenHighSampleMap eh)).1.outerWeight k i) := by
  change Continuous (fun eh : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
    initializationPostFirstKickStrictFrozenHighSampleMap eh (.outerWeight k i))
  exact (continuous_apply (.outerWeight k i)).comp
    continuous_initializationPostFirstKickStrictFrozenHighSampleMap

private theorem continuous_uncurry_initializationPostFirstKickStrictFrozenHigh_hiddenCoordinate
    (target : RealTrigPolynomial) {n r : ℕ} (eta : ℝ) (i : Fin r) :
    Continuous (fun ehx :
      (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) × ℝ ↦
      hiddenCoordinate
        (decodeInitialization (initializationPostFirstKickStrictFrozenHighSampleMap ehx.1)).1
        (initializationPostFirstKickStrictFrozenHighParameters target eta ehx.1.1 ehx.1.2)
        i ehx.2) := by
  unfold hiddenCoordinate
  apply (continuous_initializationPostFirstKickStrictFrozenHighParameters_hiddenBias
    target eta i).comp continuous_fst |>.add
  apply continuous_finsetSum
  intro j _
  exact ((continuous_initializationPostFirstKickStrictFrozenHighParameters_hiddenWeight
    target eta i j).comp continuous_fst).mul
      (continuous_uncurry_decoded_innerFeature
        initializationPostFirstKickStrictFrozenHighSampleMap
        continuous_initializationPostFirstKickStrictFrozenHighSampleMap j)

/-- The literal frozen-high one-kick outer feature is jointly continuous in
the conditioning pair and source coordinate. -/
theorem continuous_uncurry_initializationPostFirstKickStrictFrozenHigh_outerFeature
    (target : RealTrigPolynomial) {n r : ℕ} (eta : ℝ) (k : Fin n) :
    Continuous (fun ehx :
      (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) × ℝ ↦
      outerFeature
        (decodeInitialization (initializationPostFirstKickStrictFrozenHighSampleMap ehx.1)).1
        (initializationPostFirstKickStrictFrozenHighParameters target eta ehx.1.1 ehx.1.2)
        k ehx.2) := by
  have hphase : Continuous (fun ehx :
      (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) × ℝ ↦
      outerPhase
        (decodeInitialization (initializationPostFirstKickStrictFrozenHighSampleMap ehx.1)).1
        (initializationPostFirstKickStrictFrozenHighParameters target eta ehx.1.1 ehx.1.2)
        k ehx.2) := by
    unfold outerPhase hiddenCurve
    apply (continuous_frozenHigh_initial_outerBias k).comp continuous_fst |>.add
    apply continuous_finsetSum
    intro i _
    exact ((continuous_frozenHigh_initial_outerWeight k i).comp continuous_fst).mul
      (continuous_uncurry_initializationPostFirstKickStrictFrozenHigh_hiddenCoordinate
        target eta i)
  unfold outerFeature
  exact Real.continuous_sin.comp hphase

/-- The pointwise scalar representative of the literal frozen-high candidate
applied to a fixed complementary Euclidean source vector. -/
noncomputable def initializationPostFirstKickStrictReferenceCandidatePointwise
    (target : RealTrigPolynomial) {n r : ℕ} (eta : ℝ)
    (u : InitialAmplitudeEuclideanSpace n)
    (ehx : (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) × ℝ) : ℝ :=
  (Real.sqrt (n : ℝ))⁻¹ *
    ∑ k, (EuclideanSpace.equiv (Fin n) ℝ u) k *
      outerFeature
        (decodeInitialization (initializationPostFirstKickStrictFrozenHighSampleMap ehx.1)).1
        (initializationPostFirstKickStrictFrozenHighParameters target eta ehx.1.1 ehx.1.2)
        k ehx.2

/-- The fixed-source pointwise representative is jointly continuous. -/
theorem continuous_uncurry_initializationPostFirstKickStrictReferenceCandidatePointwise
    (target : RealTrigPolynomial) {n r : ℕ} (eta : ℝ)
    (u : InitialAmplitudeEuclideanSpace n) :
    Continuous (initializationPostFirstKickStrictReferenceCandidatePointwise
      target (n := n) (r := r) eta u) := by
  unfold initializationPostFirstKickStrictReferenceCandidatePointwise
  apply continuous_const.mul
  apply continuous_finsetSum
  intro k _
  exact continuous_const.mul
    (continuous_uncurry_initializationPostFirstKickStrictFrozenHigh_outerFeature target eta k)

private theorem initializationPostFirstKickStrictReferenceCandidateFeatureMap_apply_coeFn_ae
    (target : RealTrigPolynomial) {n r : ℕ} (eta : ℝ)
    (e : NonAmplitudeEnvironment n r) (high u : InitialAmplitudeEuclideanSpace n) :
    initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e high u =ᵐ[
      normalizedIntervalMeasure]
      fun x ↦ initializationPostFirstKickStrictReferenceCandidatePointwise
        target (n := n) (r := r) eta u
        ((e, high), x) := by
  rw [initializationPostFirstKickStrictReferenceCandidateFeatureMap_apply]
  filter_upwards [Lp.coeFn_smul (Real.sqrt (n : ℝ))⁻¹
    (outerFeatureSynthesis
      (decodeInitialization (initializationPostFirstKickStrictFrozenHighSample e high)).1
      (initializationPostFirstKickStrictFrozenHighParameters target eta e high)
      (EuclideanSpace.equiv (Fin n) ℝ u)),
    outerFeatureSynthesis_coeFn_ae
      (decodeInitialization (initializationPostFirstKickStrictFrozenHighSample e high)).1
      (initializationPostFirstKickStrictFrozenHighParameters target eta e high)
      (EuclideanSpace.equiv (Fin n) ℝ u)] with x hsmul hsynthesis
  rw [hsmul]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hsynthesis]
  rfl

private theorem initializationPostFirstKickStrictReferenceCandidatePointwise_on_sourceIcc
    (target : RealTrigPolynomial) {n r : ℕ} (eta : ℝ)
    (u : InitialAmplitudeEuclideanSpace n) :
    Continuous (fun ehx :
      (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) ×
        Set.Icc (-1 : ℝ) 1 ↦
      initializationPostFirstKickStrictReferenceCandidatePointwise
        target (n := n) (r := r) eta u
        (ehx.1, ehx.2)) :=
  (continuous_uncurry_initializationPostFirstKickStrictReferenceCandidatePointwise
    target (n := n) (r := r) eta u).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

private theorem initializationPostFirstKickStrictReferenceCandidateFeatureMap_apply_eq_lift
    (target : RealTrigPolynomial) {n r : ℕ} (eta : ℝ)
    (u : InitialAmplitudeEuclideanSpace n)
    (eh : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) :
    initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta eh.1 eh.2 u =
      parametricL2Icc
        (fun ehx :
          (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) ×
            Set.Icc (-1 : ℝ) 1 ↦
          initializationPostFirstKickStrictReferenceCandidatePointwise
            target (n := n) (r := r) eta u
            (ehx.1, ehx.2))
        (initializationPostFirstKickStrictReferenceCandidatePointwise_on_sourceIcc
          target (n := n) (r := r) eta u) eh := by
  rw [Lp.ext_iff]
  filter_upwards [
    initializationPostFirstKickStrictReferenceCandidateFeatureMap_apply_coeFn_ae
      target (n := n) (r := r) eta eh.1 eh.2 u,
    parametricL2Icc_coeFn_ae_eq_of_eq_on_sourceIcc
      (fun ehx :
        (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) ×
          Set.Icc (-1 : ℝ) 1 ↦
        initializationPostFirstKickStrictReferenceCandidatePointwise
          target (n := n) (r := r) eta u
          (ehx.1, ehx.2))
      (initializationPostFirstKickStrictReferenceCandidatePointwise_on_sourceIcc
        target (n := n) (r := r) eta u)
      (fun ehx x ↦ initializationPostFirstKickStrictReferenceCandidatePointwise
        target (n := n) (r := r) eta u (ehx, x))
      (by
        intro p x hx
        rfl) eh] with x hcandidate hlift
  rw [hcandidate, hlift]

/-- For every fixed complementary source vector, the literal frozen-high
candidate feature map is jointly continuous, hence Borel measurable, in its
conditioning variables. -/
theorem continuous_initializationPostFirstKickStrictReferenceCandidateFeatureMap_apply
    (target : RealTrigPolynomial) {n r : ℕ} (eta : ℝ)
    (u : InitialAmplitudeEuclideanSpace n) :
    Continuous (fun eh : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta eh.1 eh.2 u) := by
  have heq : (fun eh : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta eh.1 eh.2 u) =
      parametricL2Icc
        (fun ehx :
          (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) ×
            Set.Icc (-1 : ℝ) 1 ↦
          initializationPostFirstKickStrictReferenceCandidatePointwise
            target (n := n) (r := r) eta u
            (ehx.1, ehx.2))
        (initializationPostFirstKickStrictReferenceCandidatePointwise_on_sourceIcc
          target (n := n) (r := r) eta u) := by
    funext eh
    exact initializationPostFirstKickStrictReferenceCandidateFeatureMap_apply_eq_lift
      target eta u eh
  rw [heq]
  exact continuous_parametricL2Icc _
    (initializationPostFirstKickStrictReferenceCandidatePointwise_on_sourceIcc
      target (n := n) (r := r) eta u)

/-- The literal frozen-high candidate supplies the measurability premise of
the strict-reference interface without an additional `Lp` random-field axiom. -/
theorem measurable_initializationPostFirstKickStrictReferenceCandidateFeatureMap_apply
    (target : RealTrigPolynomial) {n r : ℕ} (eta : ℝ)
    (u : InitialAmplitudeEuclideanSpace n) :
    Measurable (fun eh : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta eh.1 eh.2 u) :=
  (continuous_initializationPostFirstKickStrictReferenceCandidateFeatureMap_apply
    target (n := n) (r := r) eta u).measurable

/-- Finite source dimension upgrades continuity of the literal reference
columns to operator-norm continuity of the whole feature map. -/
theorem continuous_initializationPostFirstKickStrictReferenceCandidateFeatureMap_operator
    (target : RealTrigPolynomial) {n r : ℕ} (eta : ℝ) :
    Continuous (fun eh : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta eh.1 eh.2) := by
  let T := fun eh : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
    initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta eh.1 eh.2
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have heq : T = fun eh ↦ ∑ k : Fin n,
      ContinuousLinearMap.smulRightL ℝ (InitialAmplitudeEuclideanSpace n)
        (Lp ℝ 2 normalizedIntervalMeasure) (innerSL ℝ (b k)) (T eh (b k)) := by
    funext eh
    apply ContinuousLinearMap.ext
    intro x
    nth_rw 1 [← b.sum_repr' x]
    simp only [map_sum, map_smul, sum_apply,
      ContinuousLinearMap.smulRightL_apply_apply, ContinuousLinearMap.smulRight_apply]
    rfl
  change Continuous T
  rw [heq]
  apply continuous_finsetSum
  intro k _
  exact (ContinuousLinearMap.smulRightL ℝ (InitialAmplitudeEuclideanSpace n)
    (Lp ℝ 2 normalizedIntervalMeasure) (innerSL ℝ (b k))).continuous.comp
      (continuous_initializationPostFirstKickStrictReferenceCandidateFeatureMap_apply
        target eta (b k))

/-- The literal reference covariance varies continuously with its exposed
environment/high pair. Its norm sublevel sets are therefore measurable. -/
theorem continuous_finiteSourceFeatureCovariance_strictReferenceCandidate
    (target : RealTrigPolynomial) {n r : ℕ} (eta : ℝ) :
    Continuous (fun eh : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      finiteSourceFeatureCovariance
        (initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta eh.1 eh.2)) := by
  have hT := continuous_initializationPostFirstKickStrictReferenceCandidateFeatureMap_operator
    target (n := n) (r := r) eta
  exact hT.clm_comp (ContinuousLinearMap.adjoint.continuous.comp hT)

#print axioms continuous_initializationPostFirstKickStrictReferenceCandidateFeatureMap_operator
#print axioms continuous_finiteSourceFeatureCovariance_strictReferenceCandidate

end

end MMNNTrain
