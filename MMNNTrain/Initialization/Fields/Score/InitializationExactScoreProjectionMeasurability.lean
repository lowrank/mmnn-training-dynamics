import MMNNTrain.Initialization.Fields.Score.InitializationExactScoreFiveProjectionQuadraticSmallBall
import MMNNTrain.Initialization.Fields.Score.InitializationExactScoreSelectedRowGramSingularMargin
import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenQuadraticRankCertificateCandidate
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorConditionalAmplitudeFactorization
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationAmplitudeConditionalLaw
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationNonAmplitudeAmplitudeReconstruction
import MMNNTrain.Initialization.Fields.Score.InitializationPointScoreSampleMeasurability
import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedFrozenAtlasSharedCaps
import MMNNTrain.Scaffold.Probability.Conditioning.ConditionalKernelTailIntegrationOnEvent

/-!
# Joint measurability of finite exact-score projections

The exact first-kick score is an integral definition. Its finite amplitude
polynomial expansion gives joint measurability in the exposed non-amplitude
environment and standardized output-amplitude block. This is the needed
conditional-law input for fixed test sections and fixed projected directions.
-/

namespace MMNNTrain

open MeasureTheory
open ProbabilityTheory
open scoped ENNReal

noncomputable section

/-- A literal score coordinate is jointly measurable after physical-amplitude
reconstruction from the standardized Euclidean block. -/
theorem measurable_uncurry_initialHiddenKickScore_physicalEuclidean
    {n r : ℕ} (target v : ℝ → ℝ) (i : Fin r)
    (htarget : Continuous target) (hv : Continuous v) :
    Measurable (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      initialHiddenKickScore ex.1 target (physicalInitialAmplitudeOfEuclidean ex.2) v i) := by
  let a : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n → Fin n → ℝ :=
    fun ex ↦ physicalInitialAmplitudeOfEuclidean ex.2
  have ha : Measurable a :=
    measurable_physicalInitialAmplitudeOfEuclidean.comp measurable_snd
  have hformula : (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      initialHiddenKickScore ex.1 target (a ex) v i) =
      fun ex ↦
        (∑ l, a ex l * initialHiddenKickScoreLinearCoefficient ex.1 target v i l) +
          ∑ k, ∑ l, a ex k * a ex l *
            initialHiddenKickScoreQuadraticCoefficient ex.1 v i k l := by
    funext ex
    exact initialHiddenKickScore_eq_amplitude_linear_add_quadratic_of_continuous
      ex.1 target (a ex) v i htarget hv
  change Measurable (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
    initialHiddenKickScore ex.1 target (a ex) v i)
  rw [hformula]
  apply Measurable.add
  · apply Finset.measurable_sum
    intro l _
    exact ((measurable_pi_apply l).comp ha).mul
      ((measurable_initialHiddenKickScoreLinearCoefficient target v i l
        htarget.measurable hv.measurable).comp measurable_fst)
  · apply Finset.measurable_sum
    intro k _
    apply Finset.measurable_sum
    intro l _
    exact (((measurable_pi_apply k).comp ha).mul
      ((measurable_pi_apply l).comp ha)).mul
        ((measurable_initialHiddenKickScoreQuadraticCoefficient v i k l hv.measurable).comp
          measurable_fst)

/-- Five fixed linear projections of the exact score are jointly measurable
in the conditioning environment and standardized amplitude. -/
theorem measurable_uncurry_exactScoreFiveProjection_physicalEuclidean
    {n r : ℕ} (target v : ℝ → ℝ) (w : Fin 5 → Fin r → ℝ)
    (htarget : Continuous target) (hv : Continuous v) :
    Measurable (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      WithLp.toLp 2 fun j : Fin 5 ↦
        ∑ i, w j i * initialHiddenKickScore ex.1 target
          (physicalInitialAmplitudeOfEuclidean ex.2) v i) := by
  apply (EuclideanSpace.equiv (Fin 5) ℝ).symm.toContinuousLinearMap.continuous.measurable.comp
  refine measurable_pi_lambda _ fun j ↦ ?_
  apply Finset.measurable_sum
  intro i _
  exact measurable_const.mul
    (measurable_uncurry_initialHiddenKickScore_physicalEuclidean target v i htarget hv)

/-- The fixed-parameter block read from a non-amplitude environment after
inserting the zero output-amplitude vector. -/
def nonAmplitudeEnvironmentZeroAmplitudeFixed {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) : FixedParameters n r :=
  (decodeInitialization
    (nonAmplitudeEnvironmentAmplitudeLift n r e (fun _ ↦ 0))).1

/-- The inner kernel is unchanged when only the output-amplitude block is
changed in the canonical environmental reconstruction. -/
theorem innerKernel_nonAmplitudeEnvironmentAmplitudeLift_eq_zero
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (a : Fin n → ℝ)
    (x y : ℝ) :
    innerKernel (decodeInitialization (nonAmplitudeEnvironmentAmplitudeLift n r e a)).1 x y =
      innerKernel (nonAmplitudeEnvironmentZeroAmplitudeFixed e) x y := by
  simp [innerKernel, innerKernelNumerator, innerFeature,
    nonAmplitudeEnvironmentZeroAmplitudeFixed, decodeInitialization,
    nonAmplitudeEnvironmentAmplitudeLift]

/-- The exact hidden score with the inner kernel fixed by the non-amplitude
environment is jointly measurable in that environment and standardized
output-amplitude vector. -/
theorem measurable_uncurry_initialHiddenKickScore_environmentPointKernel
    {n r : ℕ} (target : ℝ → ℝ) (x : ℝ) (i : Fin r)
    (htarget : Continuous target) :
    Measurable (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      initialHiddenKickScore ex.1 target (physicalInitialAmplitudeOfEuclidean ex.2)
        (innerKernel (nonAmplitudeEnvironmentZeroAmplitudeFixed ex.1) x) i) := by
  let lift := fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
    nonAmplitudeEnvironmentAmplitudeLift n r ex.1 (physicalInitialAmplitudeOfEuclidean ex.2)
  have hlift : Measurable lift := by
    exact (measurable_nonAmplitudeEnvironmentAmplitudeLift n r).comp
      (measurable_fst.prodMk
        (measurable_physicalInitialAmplitudeOfEuclidean.comp measurable_snd))
  have hpoint :=
    (measurable_initializationHiddenKickPointScore target htarget.measurable x i).comp hlift
  have hkernel (ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) :
      innerKernel (decodeInitialization (lift ex)).1 x =
        innerKernel (nonAmplitudeEnvironmentZeroAmplitudeFixed ex.1) x := by
    funext y
    exact innerKernel_nonAmplitudeEnvironmentAmplitudeLift_eq_zero ex.1
      (physicalInitialAmplitudeOfEuclidean ex.2) x y
  have heq :
      (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
        initialHiddenKickScore ex.1 target (physicalInitialAmplitudeOfEuclidean ex.2)
          (innerKernel (nonAmplitudeEnvironmentZeroAmplitudeFixed ex.1) x) i) =
      (fun ex ↦ initialHiddenKickPointScore (nonAmplitudeEnvironmentTuple n r (lift ex))
        target (initializationOutputAmplitudeVector n r (lift ex))
        (decodeInitialization (lift ex)).1 x i) := by
    funext ex
    simp only [lift, nonAmplitudeEnvironmentTuple_nonAmplitudeEnvironmentAmplitudeLift,
      initializationOutputAmplitudeVector_nonAmplitudeEnvironmentAmplitudeLift,
      initialHiddenKickPointScore]
    rw [hkernel ex]
  rw [heq]
  exact hpoint

/-- A measurable environment event on which the literal selected row Gram
has determinant and trace margins gives a global exact point-score small
ball. The conditional amplitude tail is integrated over the non-amplitude
environment, charging its complement once. -/
theorem measure_initialHiddenKickPointScore_energy_le_sq_of_environmentRowGramMargin
    {n r : ℕ} (hn : n ≠ 0) (target : ℝ → ℝ) (x : ℝ)
    (a : Fin 5 → Fin r) {d T t remainderRadius tau W : ℝ}
    (htarget : Continuous target) (hd : 0 < d) (hT : 0 < T)
    (ht : 0 ≤ t) (hremainder : 0 ≤ remainderRadius) (htau : 0 ≤ tau)
    (hW : 0 < W) (hhalf : tau * (2 * W) / 3 ≤ 1 / 2)
    (E : Set (NonAmplitudeEnvironment n r)) (hE : MeasurableSet E)
    (hdet : ∀ e ∈ E, d ≤
      (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target
        (fun _ ↦ innerKernel (nonAmplitudeEnvironmentZeroAmplitudeFixed e) x) a e).det)
    (htrace : ∀ e ∈ E,
      (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target
        (fun _ ↦ innerKernel (nonAmplitudeEnvironmentZeroAmplitudeFixed e) x) a e).trace ≤ T)
    (hweight : ∀ e ∈ E, ∀ k i,
      |initialOuterWeightFromEnvironment e k i| ≤ W) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∑ i, (initialHiddenKickPointScore (nonAmplitudeEnvironmentTuple n r z) target
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x i) ^ 2 ≤ t ^ 2} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r) Eᶜ +
        (ENNReal.ofReal ((√(2 * Real.pi) * Real.sqrt (d / (3 * T ^ 4)))⁻¹) *
          ENNReal.ofReal (2 * (Real.sqrt 5 * t + remainderRadius))) ^ 5 +
        5 * ENNReal.ofReal
          (2 * Real.exp (-(tau * (remainderRadius / Real.sqrt 5) / 2) +
            (tau ^ 2 / 9) * (2 * W) ^ 2)) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := nonAmplitudeEnvironmentTuple n r
  let A := initializationStandardizedOutputAmplitudeEuclideanVector n r
  let ν := μ.map A
  let κ : Kernel (NonAmplitudeEnvironment n r) (InitialAmplitudeEuclideanSpace n) :=
    Kernel.const (NonAmplitudeEnvironment n r) ν
  let score : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n → Fin r → ℝ :=
    fun ex i ↦ initialHiddenKickScore ex.1 target (physicalInitialAmplitudeOfEuclidean ex.2)
      (innerKernel (nonAmplitudeEnvironmentZeroAmplitudeFixed ex.1) x) i
  let B : Set (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) :=
    {p | ∑ i, (score p i) ^ 2 ≤ t ^ 2}
  let c : ℝ≥0∞ :=
    (ENNReal.ofReal ((√(2 * Real.pi) * Real.sqrt (d / (3 * T ^ 4)))⁻¹) *
      ENNReal.ofReal (2 * (Real.sqrt 5 * t + remainderRadius))) ^ 5 +
      5 * ENNReal.ofReal
        (2 * Real.exp (-(tau * (remainderRadius / Real.sqrt 5) / 2) +
          (tau ^ 2 / 9) * (2 * W) ^ 2))
  have hμ : IsProbabilityMeasure μ := by
    dsimp only [μ]
    infer_instance
  let _ : IsProbabilityMeasure μ := hμ
  have hA : Measurable A := by
    have hphysical : Measurable (initializationOutputAmplitudeVector n r) := by
      change Measurable (fun z : InitializationCoordinate n r → ℝ ↦ fun k ↦ z (.outputAmplitude k))
      exact measurable_pi_lambda _ fun k ↦ measurable_pi_apply _
    exact (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.continuous.measurable.comp
      ((initialAmplitudeStandardizationContinuousLinearMap n).continuous.measurable.comp hphysical)
  have hν : IsProbabilityMeasure ν := by
    dsimp only [ν]
    exact Measure.isProbabilityMeasure_map hA.aemeasurable
  have hcond : HasCondDistrib A X κ μ := by
    simpa only [μ, X, A, ν, κ] using
      initialization_standardizedOutputAmplitudeEuclideanVector_hasCondDistrib n r
  have hscoremeas (i : Fin r) :
      Measurable (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
        score ex i) := by
    simpa only [score] using
      measurable_uncurry_initialHiddenKickScore_environmentPointKernel target x i htarget
  have hB : MeasurableSet B := by
    apply measurableSet_le
    · apply Finset.measurable_sum
      intro i hi
      exact (hscoremeas i).pow_const 2
    · exact measurable_const
  have hfiber (e : NonAmplitudeEnvironment n r) (he : e ∈ E) :
      κ e (Prod.mk e ⁻¹' B) ≤ c := by
    have hsection : MeasurableSet (Prod.mk e ⁻¹' B) :=
      hB.preimage (measurable_const.prodMk measurable_id)
    have hmap : ν (Prod.mk e ⁻¹' B) = μ (A ⁻¹' (Prod.mk e ⁻¹' B)) := by
      rw [Measure.map_apply hA hsection]
    have hset : A ⁻¹' (Prod.mk e ⁻¹' B) =
        {z | ∑ i, (initialHiddenKickScore e target
          (initializationOutputAmplitudeVector n r z)
          (innerKernel (nonAmplitudeEnvironmentZeroAmplitudeFixed e) x) i) ^ 2 ≤ t ^ 2} := by
      ext z
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, B, score, A]
      rw [← initializationOutputAmplitudeVector_eq_physical_standardized_forFrozenAtlas hn z]
    have htail := measure_initialHiddenKickScore_energy_le_sq_of_selectedRowGram_det_trace_outerWeightCap
      hn e target (nonAmplitudeEnvironmentZeroAmplitudeFixed e) x a htarget hd
      (hdet e he) (htrace e he) hT ht hremainder htau hW hhalf (hweight e he)
    change ν (Prod.mk e ⁻¹' B) ≤ c
    rw [hmap, hset]
    exact htail
  have hfiberAE : ∀ᵐ e ∂μ.map X, e ∈ E → κ e (Prod.mk e ⁻¹' B) ≤ c :=
    Filter.Eventually.of_forall fun e he ↦ hfiber e he
  have hglobal := HasCondDistrib.measure_preimage_pair_le_measure_map_compl_add_of_ae_on
    hcond hE hB hfiberAE
  have hscoreEq (z : InitializationCoordinate n r → ℝ) :
      (X z, A z) ∈ B ↔
        ∑ i, (initialHiddenKickPointScore (X z) target
          (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x i) ^ 2 ≤
          t ^ 2 := by
    have hkernel : innerKernel (nonAmplitudeEnvironmentZeroAmplitudeFixed (X z)) x =
        innerKernel (decodeInitialization z).1 x := by
      funext y
      rw [← nonAmplitudeEnvironmentAmplitudeLift_reconstruct z]
      exact (innerKernel_nonAmplitudeEnvironmentAmplitudeLift_eq_zero (X z)
        (initializationOutputAmplitudeVector n r z) x y).symm
    simp only [B, score, Set.mem_ofPred_eq, A]
    simp [initializationOutputAmplitudeVector_eq_physical_standardized_forFrozenAtlas hn z,
      initialHiddenKickPointScore, hkernel]
  have hsetGlobal :
      {z | (X z, A z) ∈ B} =
        {z | ∑ i, (initialHiddenKickPointScore (X z) target
          (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x i) ^ 2 ≤
          t ^ 2} := by
    ext z
    exact hscoreEq z
  have hglobal' :
      μ {z | ∑ i, (initialHiddenKickPointScore (X z) target
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x i) ^ 2 ≤ t ^ 2} ≤
        μ.map X Eᶜ + c := by
    rw [← hsetGlobal]
    exact hglobal
  simpa only [μ, X, c, add_assoc] using hglobal'

/-- A finite collection of decoded point-score tests has one common
non-amplitude failure charge. The conditional amplitude small-ball charges
are then summed over the grid, instead of repeating the environment failure
at every node. -/
theorem measure_initializationActualPointScoreFiniteGridLowerEvent_compl_le_shared_of_environmentRowGramMargin
    {n r m : ℕ} (hn : n ≠ 0) (target : ℝ → ℝ) (grid : Fin m → ℝ)
    (a : Fin 5 → Fin r) {d T t remainderRadius tau W : ℝ}
    (htarget : Continuous target) (hd : 0 < d) (hT : 0 < T)
    (ht : 0 ≤ t) (hremainder : 0 ≤ remainderRadius) (htau : 0 ≤ tau)
    (hW : 0 < W) (hhalf : tau * (2 * W) / 3 ≤ 1 / 2)
    (E : Set (NonAmplitudeEnvironment n r)) (hE : MeasurableSet E)
    (hdet : ∀ e ∈ E, ∀ j,
      d ≤ (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target
        (fun _ ↦ innerKernel (nonAmplitudeEnvironmentZeroAmplitudeFixed e) (grid j)) a e).det)
    (htrace : ∀ e ∈ E, ∀ j,
      (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target
        (fun _ ↦ innerKernel (nonAmplitudeEnvironmentZeroAmplitudeFixed e) (grid j)) a e).trace ≤ T)
    (hweight : ∀ e ∈ E, ∀ k i,
      |initialOuterWeightFromEnvironment e k i| ≤ W) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
      (initializationActualPointScoreFiniteGridLowerEvent target grid (t ^ 2))ᶜ ≤
      ((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (nonAmplitudeEnvironmentTuple n r) Eᶜ) +
        ∑ _j : Fin m,
          ((ENNReal.ofReal ((√(2 * Real.pi) * Real.sqrt (d / (3 * T ^ 4)))⁻¹) *
            ENNReal.ofReal (2 * (Real.sqrt 5 * t + remainderRadius))) ^ 5 +
          5 * ENNReal.ofReal
            (2 * Real.exp (-(tau * (remainderRadius / Real.sqrt 5) / 2) +
              (tau ^ 2 / 9) * (2 * W) ^ 2))) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := nonAmplitudeEnvironmentTuple n r
  let A := initializationStandardizedOutputAmplitudeEuclideanVector n r
  let ν := μ.map A
  let κ : Kernel (NonAmplitudeEnvironment n r) (InitialAmplitudeEuclideanSpace n) :=
    Kernel.const (NonAmplitudeEnvironment n r) ν
  let score : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n →
      Fin m → Fin r → ℝ := fun ex j i ↦
    initialHiddenKickScore ex.1 target (physicalInitialAmplitudeOfEuclidean ex.2)
      (innerKernel (nonAmplitudeEnvironmentZeroAmplitudeFixed ex.1) (grid j)) i
  let B : Set (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) :=
    ⋃ j : Fin m, {p | ∑ i, (score p j i) ^ 2 ≤ t ^ 2}
  let c : ℝ≥0∞ :=
    (ENNReal.ofReal ((√(2 * Real.pi) * Real.sqrt (d / (3 * T ^ 4)))⁻¹) *
      ENNReal.ofReal (2 * (Real.sqrt 5 * t + remainderRadius))) ^ 5 +
      5 * ENNReal.ofReal
        (2 * Real.exp (-(tau * (remainderRadius / Real.sqrt 5) / 2) +
          (tau ^ 2 / 9) * (2 * W) ^ 2))
  have hμ : IsProbabilityMeasure μ := by
    dsimp only [μ]
    infer_instance
  let _ : IsProbabilityMeasure μ := hμ
  have hA : Measurable A := by
    have hphysical : Measurable (initializationOutputAmplitudeVector n r) := by
      change Measurable (fun z : InitializationCoordinate n r → ℝ ↦
        fun k ↦ z (.outputAmplitude k))
      exact measurable_pi_lambda _ fun k ↦ measurable_pi_apply _
    exact (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.continuous.measurable.comp
      ((initialAmplitudeStandardizationContinuousLinearMap n).continuous.measurable.comp hphysical)
  have hν : IsProbabilityMeasure ν := by
    dsimp only [ν]
    exact Measure.isProbabilityMeasure_map hA.aemeasurable
  have hcond : HasCondDistrib A X κ μ := by
    simpa only [μ, X, A, ν, κ] using
      initialization_standardizedOutputAmplitudeEuclideanVector_hasCondDistrib n r
  have hscoremeas (j : Fin m) (i : Fin r) :
      Measurable (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
        score ex j i) := by
    simpa only [score] using
      measurable_uncurry_initialHiddenKickScore_environmentPointKernel target (grid j) i htarget
  have hB : MeasurableSet B := by
    apply MeasurableSet.iUnion
    intro j
    apply measurableSet_le
    · apply Finset.measurable_sum
      intro i _
      exact (hscoremeas j i).pow_const 2
    · exact measurable_const
  let badAt : NonAmplitudeEnvironment n r → Fin m →
      Set (InitialAmplitudeEuclideanSpace n) := fun e j ↦
    {ξ | ∑ i, (score (e, ξ) j i) ^ 2 ≤ t ^ 2}
  have hpoint (e : NonAmplitudeEnvironment n r) (he : e ∈ E) (j : Fin m) :
    ν (badAt e j) ≤ c := by
    have hsection : MeasurableSet (badAt e j) := by
      apply measurableSet_le
      · apply Finset.measurable_sum
        intro i _
        exact ((hscoremeas j i).comp (measurable_const.prodMk measurable_id)).pow_const 2
      · exact measurable_const
    have hmap : ν (badAt e j) = μ (A ⁻¹' badAt e j) := by
      rw [Measure.map_apply hA hsection]
    have hset : A ⁻¹' badAt e j =
        {z | ∑ i, (initialHiddenKickScore e target
          (initializationOutputAmplitudeVector n r z)
          (innerKernel (nonAmplitudeEnvironmentZeroAmplitudeFixed e) (grid j)) i) ^ 2 ≤ t ^ 2} := by
      ext z
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, badAt, score, A]
      rw [← initializationOutputAmplitudeVector_eq_physical_standardized_forFrozenAtlas hn z]
    have htail := measure_initialHiddenKickScore_energy_le_sq_of_selectedRowGram_det_trace_outerWeightCap
      hn e target (nonAmplitudeEnvironmentZeroAmplitudeFixed e) (grid j) a htarget hd
      (hdet e he j) (htrace e he j) hT ht hremainder htau hW hhalf (hweight e he)
    change ν (badAt e j) ≤ c
    rw [hmap, hset]
    exact htail
  have hsectionEq (e : NonAmplitudeEnvironment n r) :
      Prod.mk e ⁻¹' B = ⋃ j : Fin m, badAt e j := by
    ext ξ
    simp [B, badAt, score]
  have hfiber (e : NonAmplitudeEnvironment n r) (he : e ∈ E) :
      κ e (Prod.mk e ⁻¹' B) ≤ ∑ _j : Fin m, c := by
    change ν (Prod.mk e ⁻¹' B) ≤ ∑ _j : Fin m, c
    rw [hsectionEq e]
    calc
      ν (⋃ j : Fin m, badAt e j) ≤ ∑ j : Fin m, ν (badAt e j) :=
        measure_iUnion_fintype_le ν _
      _ ≤ ∑ _j : Fin m, c := Finset.sum_le_sum fun j _ ↦ hpoint e he j
  have hfiberAE : ∀ᵐ e ∂μ.map X, e ∈ E → κ e (Prod.mk e ⁻¹' B) ≤
      ∑ _j : Fin m, c :=
    Filter.Eventually.of_forall fun e he ↦ hfiber e he
  have hglobal := HasCondDistrib.measure_preimage_pair_le_measure_map_compl_add_of_ae_on
    hcond hE hB hfiberAE
  have hkernel (z : InitializationCoordinate n r → ℝ) (j : Fin m) :
      innerKernel (nonAmplitudeEnvironmentZeroAmplitudeFixed (X z)) (grid j) =
        innerKernel (decodeInitialization z).1 (grid j) := by
    funext y
    rw [← nonAmplitudeEnvironmentAmplitudeLift_reconstruct z]
    exact (innerKernel_nonAmplitudeEnvironmentAmplitudeLift_eq_zero (X z)
      (initializationOutputAmplitudeVector n r z) (grid j) y).symm
  have hscoreEq (z : InitializationCoordinate n r → ℝ) :
      (X z, A z) ∈ B ↔
        z ∈ (initializationActualPointScoreFiniteGridLowerEvent target grid (t ^ 2))ᶜ := by
    simp only [B, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_compl_iff,
      initializationActualPointScoreFiniteGridLowerEvent, not_forall, not_lt]
    simp [score, X, A,
      initializationOutputAmplitudeVector_eq_physical_standardized_forFrozenAtlas hn z,
      initialHiddenKickPointScore, hkernel]
  have hsetGlobal :
      {z | (X z, A z) ∈ B} =
        (initializationActualPointScoreFiniteGridLowerEvent target grid (t ^ 2))ᶜ := by
    ext z
    exact hscoreEq z
  have hglobal' :
      μ (initializationActualPointScoreFiniteGridLowerEvent target grid (t ^ 2))ᶜ ≤
        μ.map X Eᶜ + ∑ _j : Fin m, c := by
    rw [← hsetGlobal]
    exact hglobal
  simpa only [μ, X, c] using hglobal'

#print axioms
  measure_initialHiddenKickPointScore_energy_le_sq_of_environmentRowGramMargin
#print axioms
  measure_initializationActualPointScoreFiniteGridLowerEvent_compl_le_shared_of_environmentRowGramMargin

#print axioms measurable_uncurry_initialHiddenKickScore_physicalEuclidean
#print axioms measurable_uncurry_exactScoreFiveProjection_physicalEuclidean

end

end MMNNTrain
