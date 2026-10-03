import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickFrozenHighRenewalTransfer
import MMNNTrain.Initialization.Trajectory.InitializationActualRenewalCrossOperatorBound
import MMNNTrain.Initialization.Reference.InitializationActualStrictHighProjectedGaussianGlobalTail
import MMNNTrain.Initialization.Reference.InitializationActualStrictReferenceConditional
import MMNNTrain.Initialization.Reference.InitializationFrozenHighScalarContinuity
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickActualResidualStrictSourceSplit
import MMNNTrain.Initialization.EntryKick.Reference.InitializationPostKickStrictReferenceHighBlockErrorShellCharge
import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# A score-free tail for the frozen-high candidate field

This module converts a source-cross bound for the literal frozen-high
candidate into a field tail using the actual finite-rank strict-high Gaussian
tail. The renewal event and the source-cross estimate are explicit inputs.
There is no literal point-score premise. The source-cross premise can be
discharged by `norm_frozenHighCandidateSourceCross_le_of_uniformRenewal`; its
curve-envelope and schedule hypotheses remain the caller's responsibility.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

local instance {r M : ℕ} :
    FiniteDimensional ℝ (shiftedLegendreL2HilbertSubspace r M) :=
  finiteDimensional_shiftedLegendreL2HilbertSubspace r M

local instance {r M : ℕ} :
    CompleteSpace (shiftedLegendreL2HilbertSubspace r M) :=
  FiniteDimensional.complete ℝ (shiftedLegendreL2HilbertSubspace r M)

private instance : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
  rw [normalizedIntervalMeasure_univ]
  norm_num⟩

private instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

private instance : MeasurableSpace (Lp ℝ 2 normalizedIntervalMeasure) :=
  borel (Lp ℝ 2 normalizedIntervalMeasure)

private instance : BorelSpace (Lp ℝ 2 normalizedIntervalMeasure) := ⟨rfl⟩

private instance : SecondCountableTopology (Lp ℝ 2 normalizedIntervalMeasure) := by
  infer_instance

/-- The literal frozen-high candidate field evaluated on its own actual
strict-high amplitude. -/
noncomputable def initializationPostKickFrozenHighCandidateField
    (target : RealTrigPolynomial) {n r M : ℕ} (eta tau : ℝ)
    (z : InitializationCoordinate n r → ℝ) : Lp ℝ 2 normalizedIntervalMeasure :=
  let eh := initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z
  initializationPostFirstKickStrictReferenceCandidateFeatureMap
    target eta eh.1 eh.2 eh.2

private theorem measurable_uncurry_frozenHighCandidateField
    (target : RealTrigPolynomial) {n r : ℕ} (eta : ℝ) :
    Measurable (fun eh : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      initializationPostFirstKickStrictReferenceCandidateFeatureMap
        target eta eh.1 eh.2 eh.2) := by
  have hrepr :
      (fun eh : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
        initializationPostFirstKickStrictReferenceCandidateFeatureMap
          target eta eh.1 eh.2 eh.2) =
        fun eh ↦ ∑ k : Fin n, eh.2 k •
          initializationPostFirstKickStrictReferenceCandidateFeatureMap
            target eta eh.1 eh.2 (EuclideanSpace.basisFun (Fin n) ℝ k) := by
    funext eh
    let T := initializationPostFirstKickStrictReferenceCandidateFeatureMap
      target eta eh.1 eh.2
    change T eh.2 = ∑ k : Fin n, eh.2 k •
      T (EuclideanSpace.basisFun (Fin n) ℝ k)
    calc
      T eh.2 = T (∑ k : Fin n, eh.2 k • EuclideanSpace.basisFun (Fin n) ℝ k) := by
        simpa only [EuclideanSpace.basisFun_repr] using
          congrArg T ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr eh.2).symm
      _ = ∑ k : Fin n, eh.2 k • T (EuclideanSpace.basisFun (Fin n) ℝ k) := by
        simp only [map_sum, map_smul]
  rw [hrepr]
  apply Finset.measurable_sum
  intro k hk
  have hcoordinate : Measurable (fun eh :
      NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦ eh.2 k) := by
    exact (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.measurable.comp measurable_snd
  have hcolumn :=
    measurable_initializationPostFirstKickStrictReferenceCandidateFeatureMap_apply
      target (n := n) (r := r) eta (EuclideanSpace.basisFun (Fin n) ℝ k)
  exact continuous_smul.measurable.comp (hcoordinate.prodMk hcolumn)

/-- The literal frozen-high candidate field is measurable. -/
theorem measurable_initializationPostKickFrozenHighCandidateField
    (target : RealTrigPolynomial) {n r M : ℕ} (eta tau : ℝ) :
    Measurable (initializationPostKickFrozenHighCandidateField
      target (n := n) (r := r) (M := M) eta tau) := by
  change Measurable (fun z : InitializationCoordinate n r → ℝ ↦
    initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).1
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2)
  exact (measurable_uncurry_frozenHighCandidateField target eta).comp
    (measurable_initializationActualStrictEnvironmentHigh n r M tau)

/-- The strict upper-tail event of the literal candidate field is measurable. -/
theorem measurableSet_initializationPostKickFrozenHighCandidateField_badEvent
    (target : RealTrigPolynomial) {n r M : ℕ} (eta tau radius : ℝ) :
    MeasurableSet {z : InitializationCoordinate n r → ℝ |
      radius < ‖initializationPostKickFrozenHighCandidateField
        target (n := n) (r := r) (M := M) eta tau z‖} := by
  exact measurableSet_lt measurable_const
    ((measurable_initializationPostKickFrozenHighCandidateField target eta tau).norm)

/-- Pointwise, a source-cross bound for the frozen-high candidate controls
the field by the norm of the actual strict-high Gaussian amplitude. -/
theorem norm_initializationPostKickFrozenHighCandidateField_le_of_sourceCross
    (target : RealTrigPolynomial) {n r M : ℕ} (eta tau C : ℝ)
    (htau : 0 < tau) (hC : 0 ≤ C)
    (z : InitializationCoordinate n r → ℝ)
    (hcross :
      ‖(initializationPostFirstKickStrictReferenceCandidateFeatureMap
          target eta (nonAmplitudeEnvironmentTuple n r z)
          ((sourceActualCompressionStrictHighProjectionMatrix (M := M)
            (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z))).comp
        (sourceShiftedLegendreL2HilbertEuclideanCompression
          (nonAmplitudeEnvironmentTuple n r z) M).adjoint‖ ≤ C) :
    ‖initializationPostKickFrozenHighCandidateField
        target (n := n) (r := r) (M := M) eta tau z‖ ≤
      (tau⁻¹ * C) * ‖(sourceActualCompressionStrictHighProjectionMatrix
        (M := M) (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ := by
  let e : NonAmplitudeEnvironment n r := nonAmplitudeEnvironmentTuple n r z
  let xi : InitialAmplitudeEuclideanSpace n :=
    initializationStandardizedOutputAmplitudeEuclideanVector n r z
  let P : InitialAmplitudeEuclideanSpace n →L[ℝ] InitialAmplitudeEuclideanSpace n :=
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
      (sourceActualCompressionStrictHighProjectionMatrix (M := M) e tau)
  let high : InitialAmplitudeEuclideanSpace n :=
    (sourceActualCompressionStrictHighProjectionMatrix (M := M) e tau).toEuclideanLin xi
  let K : Submodule ℝ (InitialAmplitudeEuclideanSpace n) := LinearMap.range
    (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff
      (M := M) e (tau ^ 2)).toEuclideanLin
  let _ : CompleteSpace K := FiniteDimensional.complete ℝ K
  have hPlinear :
      (sourceActualCompressionStrictHighProjectionMatrix (M := M) e tau).toEuclideanLin =
        K.starProjection.toLinearMap := by
    simpa only [K] using
      (sourceActualCompressionStrictHighProjectionMatrix_toEuclideanLin_eq
        (M := M) e tau)
  have hP : P = K.starProjection := by
    apply ContinuousLinearMap.ext
    intro x
    exact congrArg (fun f : Module.End ℝ (InitialAmplitudeEuclideanSpace n) ↦ f x)
      hPlinear
  have hhigh_mem : high ∈ K := by
    dsimp only [high]
    rw [hPlinear]
    exact Submodule.starProjection_apply_mem K xi
  have hPfix : P high = high := by
    rw [hP]
    exact K.starProjection_eq_self_iff.mpr hhigh_mem
  let T : InitialAmplitudeEuclideanSpace n →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
    initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e high
  have hcross' : ‖T.comp
      (sourceShiftedLegendreL2HilbertEuclideanCompression e M).adjoint‖ ≤ C := by
    simpa only [T, e, high] using hcross
  have hoperator : ‖T.comp P‖ ≤ tau⁻¹ * C :=
    norm_comp_sourceActualStrictHighProjection_le_of_compressedSourceAdjoint
      e htau T hcross'
  have hfield : ‖T high‖ ≤ (tau⁻¹ * C) * ‖high‖ := by
    calc
      ‖T high‖ = ‖(T.comp P) high‖ := by
        rw [ContinuousLinearMap.comp_apply, hPfix]
      _ ≤ ‖T.comp P‖ * ‖high‖ := (T.comp P).le_opNorm high
      _ ≤ (tau⁻¹ * C) * ‖high‖ :=
        mul_le_mul_of_nonneg_right hoperator (norm_nonneg _)
  simpa only [initializationPostKickFrozenHighCandidateField,
    initializationActualStrictEnvironmentHigh,
    sourceActualCompressionStrictProjectedAmplitudePair_eq_toEuclideanLin,
    e, xi, high, T, P] using hfield

private theorem measurable_nonAmplitudeEnvironmentTuple_candidateFieldTail
    (n r : ℕ) : Measurable (nonAmplitudeEnvironmentTuple n r) := by
  unfold nonAmplitudeEnvironmentTuple
  exact measurable_pi_lambda _ fun j ↦
    measurable_pi_apply (j : InitializationCoordinate n r)

/-- The source-cross comparison is needed only below the already charged
finite-rank Gaussian amplitude radius. -/
theorem measure_initializationPostKickFrozenHighCandidateField_badEvent_le_on_environmentShell_and_amplitudeBound
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0)
    (eta tau radius C : ℝ) (htau : 0 < tau) (hC : 0 ≤ C)
    (shell : Set (NonAmplitudeEnvironment n r)) (hshell : MeasurableSet shell)
    (renewalGood : Set (InitializationCoordinate n r → ℝ))
    {renewalFailure delta : ℝ} (hrenewalFailure : 0 ≤ renewalFailure)
    (hdelta : 0 < delta) (hdeltaOne : delta ≤ 1)
    (hrenewalLedger :
      (initializationProbabilitySpace n r : Measure
        (InitializationCoordinate n r → ℝ)) renewalGoodᶜ ≤
          ENNReal.ofReal renewalFailure)
    (hcross : ∀ z : InitializationCoordinate n r → ℝ,
      nonAmplitudeEnvironmentTuple n r z ∈ shell → z ∈ renewalGood →
        ‖(sourceActualCompressionStrictHighProjectionMatrix (M := M)
            (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ≤
          Real.sqrt ((4 * (((r + 1) * (M + 1) : ℕ) : ℝ) / 3) *
            (Real.log delta⁻¹ + 1 / 2)) →
        ‖(initializationPostFirstKickStrictReferenceCandidateFeatureMap
            target eta (nonAmplitudeEnvironmentTuple n r z)
            ((sourceActualCompressionStrictHighProjectionMatrix (M := M)
              (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z))).comp
          (sourceShiftedLegendreL2HilbertEuclideanCompression
            (nonAmplitudeEnvironmentTuple n r z) M).adjoint‖ ≤ C)
    (hradius : (tau⁻¹ * C) * Real.sqrt
      ((4 * (((r + 1) * (M + 1) : ℕ) : ℝ) / 3) *
        (Real.log delta⁻¹ + 1 / 2)) < radius) :
    MeasurableSet {z | nonAmplitudeEnvironmentTuple n r z ∈ shell ∧
      radius < ‖initializationPostKickFrozenHighCandidateField
        target (n := n) (r := r) (M := M) eta tau z‖} ∧
    (initializationProbabilitySpace n r : Measure
      (InitializationCoordinate n r → ℝ))
      {z | nonAmplitudeEnvironmentTuple n r z ∈ shell ∧
        radius < ‖initializationPostKickFrozenHighCandidateField
          target (n := n) (r := r) (M := M) eta tau z‖} ≤
        ENNReal.ofReal renewalFailure + ENNReal.ofReal delta := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let q : ℝ := (4 * (((r + 1) * (M + 1) : ℕ) : ℝ) / 3) *
    (Real.log delta⁻¹ + 1 / 2)
  let ampHigh := fun z : InitializationCoordinate n r → ℝ ↦
    (sourceActualCompressionStrictHighProjectionMatrix
      (M := M) (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z)
  have hbadMeasurable : MeasurableSet {z | nonAmplitudeEnvironmentTuple n r z ∈ shell ∧
      radius < ‖initializationPostKickFrozenHighCandidateField
        target (n := n) (r := r) (M := M) eta tau z‖} := by
    exact (hshell.preimage
        (measurable_nonAmplitudeEnvironmentTuple_candidateFieldTail n r)).inter
      (measurableSet_initializationPostKickFrozenHighCandidateField_badEvent
        target eta tau radius)
  have hinv : (1 : ℝ) ≤ delta⁻¹ := (one_le_inv₀ hdelta).2 hdeltaOne
  have hlog : 0 ≤ Real.log delta⁻¹ := Real.log_nonneg hinv
  have hq : 0 < q := by
    dsimp only [q]
    positivity
  have hroot : (Real.sqrt q) ^ 2 = q := Real.sq_sqrt hq.le
  have htail : μ {z | q ≤ ‖ampHigh z‖ ^ 2} ≤ ENNReal.ofReal delta := by
    simpa only [μ, q, ampHigh] using
      (measure_initializationActualStrictHighAmplitude_norm_sq_ge_of_failureBudget
        (r := r) (M := M) hn tau hdelta)
  have hsubset :
      {z | nonAmplitudeEnvironmentTuple n r z ∈ shell ∧
        radius < ‖initializationPostKickFrozenHighCandidateField
          target (n := n) (r := r) (M := M) eta tau z‖} ⊆
        renewalGoodᶜ ∪ {z | q ≤ ‖ampHigh z‖ ^ 2} := by
    intro z hz
    by_cases hgood : z ∈ renewalGood
    · by_cases hamp : q ≤ ‖ampHigh z‖ ^ 2
      · exact Or.inr hamp
      · right
        by_contra hnot
        have hampSq : ‖ampHigh z‖ ^ 2 < q := lt_of_not_ge hnot
        have hampNorm : ‖ampHigh z‖ < Real.sqrt q := by
          rw [← hroot] at hampSq
          exact (sq_lt_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp hampSq
        have hcrossz := hcross z hz.1 hgood hampNorm.le
        have hfield := norm_initializationPostKickFrozenHighCandidateField_le_of_sourceCross
          target eta tau C htau hC z hcrossz
        have hcoefficient : 0 ≤ tau⁻¹ * C :=
          mul_nonneg (inv_nonneg.mpr htau.le) hC
        have hfieldRadius :
            ‖initializationPostKickFrozenHighCandidateField
              target (n := n) (r := r) (M := M) eta tau z‖ ≤ radius := by
          have hstrict :
              ‖initializationPostKickFrozenHighCandidateField
                target (n := n) (r := r) (M := M) eta tau z‖ < radius := by
            calc
              _ ≤ (tau⁻¹ * C) * ‖ampHigh z‖ := by
                simpa only [ampHigh] using hfield
              _ ≤ (tau⁻¹ * C) * Real.sqrt q :=
                mul_le_mul_of_nonneg_left hampNorm.le hcoefficient
              _ < radius := hradius
          exact hstrict.le
        exact (not_lt_of_ge hfieldRadius) hz.2
    · exact Or.inl (by simpa only [Set.mem_compl_iff] using hgood)
  refine ⟨hbadMeasurable, ?_⟩
  calc
    μ {z | nonAmplitudeEnvironmentTuple n r z ∈ shell ∧
        radius < ‖initializationPostKickFrozenHighCandidateField
          target (n := n) (r := r) (M := M) eta tau z‖} ≤
        μ (renewalGoodᶜ ∪ {z | q ≤ ‖ampHigh z‖ ^ 2}) :=
      measure_mono hsubset
    _ ≤ μ renewalGoodᶜ + μ {z | q ≤ ‖ampHigh z‖ ^ 2} := measure_union_le _ _
    _ ≤ ENNReal.ofReal renewalFailure + ENNReal.ofReal delta :=
      add_le_add hrenewalLedger htail

/-- A measurable shell of non-amplitude environments and a renewal-good
sample event give a frozen-high candidate field tail. The renewal failure
charge and the finite-rank Gaussian tail charge are kept separate. The only
analytic hypothesis is the source-cross bound on shell points in the supplied
renewal event; in the intended application it is obtained from
`norm_frozenHighCandidateSourceCross_le_of_uniformRenewal`, with its curve and
schedule hypotheses still explicit at the call site. -/
theorem measure_initializationPostKickFrozenHighCandidateField_badEvent_le_on_environmentShell
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0)
    (eta tau radius C : ℝ) (htau : 0 < tau) (hC : 0 ≤ C)
    (shell : Set (NonAmplitudeEnvironment n r)) (hshell : MeasurableSet shell)
    (renewalGood : Set (InitializationCoordinate n r → ℝ))
    {renewalFailure delta : ℝ} (hrenewalFailure : 0 ≤ renewalFailure)
    (hdelta : 0 < delta) (hdeltaOne : delta ≤ 1)
    (hrenewalLedger :
      (initializationProbabilitySpace n r : Measure
        (InitializationCoordinate n r → ℝ)) renewalGoodᶜ ≤
          ENNReal.ofReal renewalFailure)
    (hcross : ∀ z : InitializationCoordinate n r → ℝ,
      nonAmplitudeEnvironmentTuple n r z ∈ shell → z ∈ renewalGood →
        ‖(initializationPostFirstKickStrictReferenceCandidateFeatureMap
            target eta (nonAmplitudeEnvironmentTuple n r z)
            ((sourceActualCompressionStrictHighProjectionMatrix (M := M)
              (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z))).comp
          (sourceShiftedLegendreL2HilbertEuclideanCompression
            (nonAmplitudeEnvironmentTuple n r z) M).adjoint‖ ≤ C)
    (hradius : (tau⁻¹ * C) * Real.sqrt
      ((4 * (((r + 1) * (M + 1) : ℕ) : ℝ) / 3) *
        (Real.log delta⁻¹ + 1 / 2)) < radius) :
    MeasurableSet {z | nonAmplitudeEnvironmentTuple n r z ∈ shell ∧
      radius < ‖initializationPostKickFrozenHighCandidateField
        target (n := n) (r := r) (M := M) eta tau z‖} ∧
    (initializationProbabilitySpace n r : Measure
      (InitializationCoordinate n r → ℝ))
      {z | nonAmplitudeEnvironmentTuple n r z ∈ shell ∧
        radius < ‖initializationPostKickFrozenHighCandidateField
          target (n := n) (r := r) (M := M) eta tau z‖} ≤
        ENNReal.ofReal renewalFailure + ENNReal.ofReal delta := by
  exact measure_initializationPostKickFrozenHighCandidateField_badEvent_le_on_environmentShell_and_amplitudeBound
    target hn eta tau radius C htau hC shell hshell renewalGood hrenewalFailure
    hdelta hdeltaOne hrenewalLedger
    (fun z hzShell hzGood _ ↦ hcross z hzShell hzGood) hradius

/-- Transfer a candidate-field tail to the literal actual strict-high output
field, charging the actual/reference feature-map discrepancy separately. -/
theorem measure_initializationPostKickActualStrictHighField_badEvent_le_of_candidate_and_mapError
    (target : RealTrigPolynomial) {n r M : ℕ} (expansion tau candidateRadius errorCap : ℝ)
    (environmentShell : Set (NonAmplitudeEnvironment n r))
    (sampleShell : Set (InitializationCoordinate n r → ℝ))
    {candidateFailure mapFailure : ℝ≥0∞}
    (hCandidate : (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))
      {z | nonAmplitudeEnvironmentTuple n r z ∈ environmentShell ∧
        candidateRadius < ‖initializationPostKickFrozenHighCandidateField
          target (n := n) (r := r) (M := M) (etaKick n r expansion) tau z‖} ≤
      candidateFailure)
    (hMapError : (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))
      ({z | errorCap < ‖initializationPostFirstKickStrictHighBlockMapError
          (n := n) (r := r) (M := M) target expansion
          tau z‖} ∩ sampleShell) ≤ mapFailure) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      ({z | nonAmplitudeEnvironmentTuple n r z ∈ environmentShell ∧
        candidateRadius + errorCap <
          ‖initializationPostFirstKickOutputStrictHighField target (M := M)
            (etaKick n r expansion) tau z‖} ∩ sampleShell) ≤
      candidateFailure + mapFailure := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let eta := etaKick n r expansion
  let candidateBad := {z | nonAmplitudeEnvironmentTuple n r z ∈ environmentShell ∧
    candidateRadius < ‖initializationPostKickFrozenHighCandidateField
      target (n := n) (r := r) (M := M) eta tau z‖}
  let mapBad := {z | errorCap < ‖initializationPostFirstKickStrictHighBlockMapError
    (n := n) (r := r) (M := M) target expansion tau z‖}
  have hdecomp : ∀ z, initializationPostFirstKickOutputStrictHighField target
      (M := M) eta tau z =
      initializationPostKickFrozenHighCandidateField target
        (n := n) (r := r) (M := M) eta tau z +
      initializationPostFirstKickStrictHighBlockMapError
        (n := n) (r := r) (M := M) target expansion tau z := by
    intro z
    simp only [initializationPostFirstKickOutputStrictHighField,
      initializationPostKickFrozenHighCandidateField,
      initializationPostFirstKickStrictHighBlockMapError,
      initializationActualStrictEnvironmentHigh,
      sourceActualCompressionStrictProjectedAmplitudePair_eq_toEuclideanLin,
      sub_apply, eta]
    abel_nf
  have hsubset :
      ({z | nonAmplitudeEnvironmentTuple n r z ∈ environmentShell ∧
        candidateRadius + errorCap <
          ‖initializationPostFirstKickOutputStrictHighField target (M := M) eta tau z‖} ∩
        sampleShell) ⊆ candidateBad ∪ (mapBad ∩ sampleShell) := by
    intro z hz
    rcases hz with ⟨⟨henvironment, hlarge⟩, hsample⟩
    by_cases hcandidate : candidateRadius <
        ‖initializationPostKickFrozenHighCandidateField
          target (n := n) (r := r) (M := M) eta tau z‖
    · exact Or.inl ⟨henvironment, by simpa only [candidateBad] using hcandidate⟩
    · by_cases herror : errorCap <
          ‖initializationPostFirstKickStrictHighBlockMapError
            (n := n) (r := r) (M := M) target expansion tau z‖
      · exact Or.inr ⟨by simpa only [mapBad, Set.mem_setOf_eq] using herror, hsample⟩
      · have hcandidateBound :
            ‖initializationPostKickFrozenHighCandidateField
              target (n := n) (r := r) (M := M) eta tau z‖ ≤ candidateRadius :=
          le_of_not_gt hcandidate
        have herrorBound :
            ‖initializationPostFirstKickStrictHighBlockMapError
              (n := n) (r := r) (M := M) target expansion tau z‖ ≤ errorCap :=
          le_of_not_gt herror
        have hnorm :
            ‖initializationPostFirstKickOutputStrictHighField target (M := M) eta tau z‖ ≤
              candidateRadius + errorCap := by
          calc
            _ ≤ ‖initializationPostKickFrozenHighCandidateField
                  target (n := n) (r := r) (M := M) eta tau z‖ +
                ‖initializationPostFirstKickStrictHighBlockMapError
                  (n := n) (r := r) (M := M) target expansion tau z‖ := by
              rw [hdecomp z]
              exact norm_add_le _ _
            _ ≤ candidateRadius + errorCap := add_le_add hcandidateBound herrorBound
        exact False.elim ((not_lt_of_ge hnorm) hlarge)
  calc
    μ ({z | nonAmplitudeEnvironmentTuple n r z ∈ environmentShell ∧
        candidateRadius + errorCap <
          ‖initializationPostFirstKickOutputStrictHighField target (M := M) eta tau z‖} ∩
        sampleShell) ≤ μ (candidateBad ∪ (mapBad ∩ sampleShell)) := measure_mono hsubset
    _ ≤ μ candidateBad + μ (mapBad ∩ sampleShell) := measure_union_le _ _
    _ ≤ candidateFailure + mapFailure := add_le_add
      (by simpa only [μ, candidateBad, eta] using hCandidate)
      (by simpa only [μ, mapBad, eta] using hMapError)

/-- Scheduled strict-high field tail assembled from the reusable renewal
candidate tail and the shell-local actual/reference map-error charge. -/
theorem measure_initializationPostKickActualStrictHighField_badEvent_inter_shell_le
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0)
    (expansion mu delta candidateRadius errorCap B A W H : ℝ) (hmu : 0 < mu)
    (hdelta : 0 < delta) (hdeltaOne : delta ≤ 1)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    {shell : Set (InitializationCoordinate n r → ℝ)}
    {dimensionBound covarianceError : ℝ}
    (environmentShell : Set (NonAmplitudeEnvironment n r))
    (henvironmentShell : MeasurableSet environmentShell)
    (hsampleEnvironment : ∀ z, z ∈ shell →
      nonAmplitudeEnvironmentTuple n r z ∈ environmentShell)
    (renewalGood : Set (InitializationCoordinate n r → ℝ))
    (renewalFailure : ℝ) (hrenewalFailure : 0 ≤ renewalFailure)
    (hrenewalLedger :
      (initializationProbabilitySpace n r : Measure
        (InitializationCoordinate n r → ℝ)) renewalGoodᶜ ≤
          ENNReal.ofReal renewalFailure)
    (C : ℝ) (hC : 0 ≤ C)
    (htau : 0 < positiveStrictTailCutoff n r delta 1 (1 / (n : ℝ) ^ 20))
    (hcross : ∀ z : InitializationCoordinate n r → ℝ,
      nonAmplitudeEnvironmentTuple n r z ∈ environmentShell → z ∈ renewalGood →
        ‖(initializationPostFirstKickStrictReferenceCandidateFeatureMap
            target (etaKick n r expansion) (nonAmplitudeEnvironmentTuple n r z)
            ((sourceActualCompressionStrictHighProjectionMatrix
              (M := generalDeltaStrictTailDegree n r delta 1 (1 / (n : ℝ) ^ 20))
              (nonAmplitudeEnvironmentTuple n r z)
              (positiveStrictTailCutoff n r delta 1 (1 / (n : ℝ) ^ 20))).toEuclideanLin
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z))).comp
          (sourceShiftedLegendreL2HilbertEuclideanCompression
            (nonAmplitudeEnvironmentTuple n r z)
            (generalDeltaStrictTailDegree n r delta 1 (1 / (n : ℝ) ^ 20))).adjoint‖ ≤ C)
    (hCandidateRadius : ((positiveStrictTailCutoff n r delta 1
      (1 / (n : ℝ) ^ 20))⁻¹ * C) *
      Real.sqrt ((4 * (((r + 1) *
        (generalDeltaStrictTailDegree n r delta 1 (1 / (n : ℝ) ^ 20) + 1) : ℕ) : ℝ) / 3) *
        (Real.log delta⁻¹ + 1 / 2)) < candidateRadius)
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target (etaKick n r expansion)
      (generalDeltaStrictTailDegree n r delta 1 (1 / (n : ℝ) ^ 20))
      (positiveStrictTailCutoff n r delta 1 (1 / (n : ℝ) ^ 20))
      mu hmu shell dimensionBound covarianceError)
    (hreference : condition.referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target
        (etaKick n r expansion))
    (hscalar : initializationPostFirstKickStrictReferenceMapErrorScale
      (n := n) (r := r) target expansion B A W
      (initializationStrictHighFiniteRankGaussianSourceRadius r
        (generalDeltaStrictTailDegree n r delta 1 (1 / (n : ℝ) ^ 20)) W delta)
      (1 / (n : ℝ) ^ 10) ≤ errorCap) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      ({z | candidateRadius + errorCap <
        ‖initializationPostFirstKickOutputStrictHighField target
          (M := generalDeltaStrictTailDegree n r delta 1 (1 / (n : ℝ) ^ 20))
          (etaKick n r expansion)
          (positiveStrictTailCutoff n r delta 1 (1 / (n : ℝ) ^ 20)) z‖} ∩ shell) ≤
      ENNReal.ofReal renewalFailure + ENNReal.ofReal delta +
        ((ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H) +
          (ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H) +
            ENNReal.ofReal delta)) +
          (ENNReal.ofReal (2 * delta) +
            ENNReal.ofReal ((4 / 3 : ℝ) / (n : ℝ) ^ 20))) := by
  let M := generalDeltaStrictTailDegree n r delta 1 (1 / (n : ℝ) ^ 20)
  let tau := positiveStrictTailCutoff n r delta 1 (1 / (n : ℝ) ^ 20)
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let mapBudget :=
    (ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H) +
      (ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H) +
        ENNReal.ofReal delta)) +
      (ENNReal.ofReal (2 * delta) + ENNReal.ofReal ((4 / 3 : ℝ) / (n : ℝ) ^ 20))
  have hCandidate := measure_initializationPostKickFrozenHighCandidateField_badEvent_le_on_environmentShell
    target (n := n) (r := r) (M := M) hn (etaKick n r expansion) tau candidateRadius C
    htau hC environmentShell henvironmentShell renewalGood hrenewalFailure hdelta hdeltaOne
    hrenewalLedger hcross (by simpa only [M, tau] using hCandidateRadius)
  have hCandidateTail : μ
      {z | nonAmplitudeEnvironmentTuple n r z ∈ environmentShell ∧
        candidateRadius < ‖initializationPostKickFrozenHighCandidateField
          target (n := n) (r := r) (M := M) (etaKick n r expansion) tau z‖} ≤
      ENNReal.ofReal renewalFailure + ENNReal.ofReal delta := by
    simpa only [μ, M, tau] using hCandidate.2
  have hMapUnion := measure_initializationPostFirstKickStrictReferenceBlockMapError_badEvent_inter_shell_le
    (n := n) (r := r) target hn hr expansion mu hmu (shell := shell)
    (dimensionBound := dimensionBound) (covarianceError := covarianceError)
    delta errorCap B A W H hdelta hdeltaOne hB hA hW hH condition hreference hscalar
  let highMapBad := {z | errorCap <
    ‖initializationPostFirstKickStrictHighBlockMapError
      (n := n) (r := r) (M := M) target expansion tau z‖}
  have hMapError : μ (highMapBad ∩ shell) ≤ mapBudget := by
    have hsubset : highMapBad ∩ shell ⊆
        ({z | errorCap < ‖initializationPostFirstKickStrictHighBlockMapError
            (n := n) (r := r) (M := M) target expansion tau z‖} ∪
          {z | errorCap < ‖initializationPostFirstKickStrictComplementFieldError
            condition z‖}) ∩ shell := by
      intro z hz
      exact ⟨Or.inl hz.1, hz.2⟩
    calc
      μ (highMapBad ∩ shell) ≤
          μ (({z | errorCap < ‖initializationPostFirstKickStrictHighBlockMapError
              (n := n) (r := r) (M := M) target expansion tau z‖} ∪
            {z | errorCap < ‖initializationPostFirstKickStrictComplementFieldError
              condition z‖}) ∩ shell) := measure_mono hsubset
      _ ≤ mapBudget := by simpa only [μ, M, tau, mapBudget] using hMapUnion
  have hactual :=
    measure_initializationPostKickActualStrictHighField_badEvent_le_of_candidate_and_mapError
      target (n := n) (r := r) (M := M) expansion tau candidateRadius errorCap
      environmentShell shell hCandidateTail hMapError
  have hsubset :
      {z | candidateRadius + errorCap <
        ‖initializationPostFirstKickOutputStrictHighField target (M := M)
          (etaKick n r expansion) tau z‖} ∩ shell ⊆
        ({z | nonAmplitudeEnvironmentTuple n r z ∈ environmentShell ∧
          candidateRadius + errorCap <
            ‖initializationPostFirstKickOutputStrictHighField target (M := M)
              (etaKick n r expansion) tau z‖} ∩ shell) := by
    intro z hz
    exact ⟨⟨hsampleEnvironment z hz.2, hz.1⟩, hz.2⟩
  calc
    μ ({z | candidateRadius + errorCap <
        ‖initializationPostFirstKickOutputStrictHighField target (M := M)
          (etaKick n r expansion) tau z‖} ∩ shell) ≤
        μ ({z | nonAmplitudeEnvironmentTuple n r z ∈ environmentShell ∧
          candidateRadius + errorCap <
            ‖initializationPostFirstKickOutputStrictHighField target (M := M)
              (etaKick n r expansion) tau z‖} ∩ shell) := measure_mono hsubset
    _ ≤ ENNReal.ofReal renewalFailure + ENNReal.ofReal delta + mapBudget := by
      simpa only [μ, M, tau, mapBudget] using hactual

/-- Arbitrary-cutoff transfer of a frozen-candidate tail to the literal
strict-high field.  The map-error charge is supplied from one finite-rank
amplitude event, one full-entry event, and the strict-complement source tail;
this avoids the duplicate full-entry term in the older fixed-cutoff wrapper. -/
theorem measure_initializationPostKickActualStrictHighField_badEvent_inter_shell_le_of_candidate_and_finiteRankMapError
    (target : RealTrigPolynomial) {n r M : ℕ} {mu tau : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)}
    {dimensionBound covarianceError : ℝ}
    (expansion candidateRadius errorCap delta B A W H complementRadius : ℝ)
    (environmentShell : Set (NonAmplitudeEnvironment n r))
    (hsampleEnvironment : ∀ z, z ∈ shell →
      nonAmplitudeEnvironmentTuple n r z ∈ environmentShell)
    {candidateFailure : ℝ≥0∞}
    (hCandidate : (initializationProbabilitySpace n r : Measure
        (InitializationCoordinate n r → ℝ))
      {z | nonAmplitudeEnvironmentTuple n r z ∈ environmentShell ∧
        candidateRadius < ‖initializationPostKickFrozenHighCandidateField
          target (n := n) (r := r) (M := M) (etaKick n r expansion) tau z‖} ≤
      candidateFailure)
    (condition : InitializationPostFirstKickStrictReferenceCondition target
      (etaKick n r expansion) M tau mu hmu shell dimensionBound covarianceError)
    (hreference : condition.referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target
        (etaKick n r expansion))
    (hn : n ≠ 0) (hdelta : 0 < delta) (hdeltaOne : delta ≤ 1)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hscalar : initializationPostFirstKickStrictReferenceMapErrorScale (n := n) (r := r)
      target expansion B A W
      (initializationStrictHighFiniteRankGaussianSourceRadius r M W delta)
      complementRadius ≤ errorCap)
    {complementFailure : ℝ≥0∞}
    (hcomplementTail :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationActualStrictComplementSourceTailEvent n r M tau complementRadius) ≤
          complementFailure) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      ({z | candidateRadius + errorCap <
        ‖initializationPostFirstKickOutputStrictHighField target (M := M)
          (etaKick n r expansion) tau z‖} ∩ shell) ≤
      candidateFailure +
        ((ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H) +
          ENNReal.ofReal delta) + complementFailure) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let highMapBad := {z | errorCap <
    ‖initializationPostFirstKickStrictHighBlockMapError (n := n) (r := r) (M := M)
      target expansion tau z‖}
  have hMapUnion :=
    measure_initializationPostFirstKickStrictReferenceBlockMapError_badEvent_inter_shell_le_of_finiteRankAmplitude_and_complementTail
      (n := n) (r := r) (M := M) (tau := tau) (mu := mu) (hmu := hmu)
      (shell := shell) (dimensionBound := dimensionBound)
      (covarianceError := covarianceError) expansion condition hreference hn delta errorCap B A W H
      complementRadius hdelta hdeltaOne hB hA hW hH hscalar hcomplementTail
  have hMapError : μ (highMapBad ∩ shell) ≤
      (ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H) +
        ENNReal.ofReal delta) + complementFailure := by
    have hsubset : highMapBad ∩ shell ⊆
        ({z | errorCap < ‖initializationPostFirstKickStrictHighBlockMapError
          (n := n) (r := r) (M := M) target expansion tau z‖} ∪
          {z | errorCap < ‖initializationPostFirstKickStrictComplementFieldError
            condition z‖}) ∩ shell := by
      intro z hz
      exact ⟨Or.inl hz.1, hz.2⟩
    calc
      μ (highMapBad ∩ shell) ≤
          μ (({z | errorCap < ‖initializationPostFirstKickStrictHighBlockMapError
              (n := n) (r := r) (M := M) target expansion tau z‖} ∪
            {z | errorCap < ‖initializationPostFirstKickStrictComplementFieldError
              condition z‖}) ∩ shell) := measure_mono hsubset
      _ ≤ (ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H) +
            ENNReal.ofReal delta) + complementFailure := by
        simpa only [μ] using hMapUnion
  have hactual :=
    measure_initializationPostKickActualStrictHighField_badEvent_le_of_candidate_and_mapError
      target (n := n) (r := r) (M := M) expansion tau candidateRadius errorCap
      environmentShell shell hCandidate hMapError
  have hsubset :
      {z | candidateRadius + errorCap <
        ‖initializationPostFirstKickOutputStrictHighField target (M := M)
          (etaKick n r expansion) tau z‖} ∩ shell ⊆
      ({z | nonAmplitudeEnvironmentTuple n r z ∈ environmentShell ∧
        candidateRadius + errorCap <
          ‖initializationPostFirstKickOutputStrictHighField target (M := M)
            (etaKick n r expansion) tau z‖} ∩ shell) := by
    intro z hz
    exact ⟨⟨hsampleEnvironment z hz.2, hz.1⟩, hz.2⟩
  calc
    μ ({z | candidateRadius + errorCap <
        ‖initializationPostFirstKickOutputStrictHighField target (M := M)
          (etaKick n r expansion) tau z‖} ∩ shell) ≤
        μ ({z | nonAmplitudeEnvironmentTuple n r z ∈ environmentShell ∧
          candidateRadius + errorCap <
            ‖initializationPostFirstKickOutputStrictHighField target (M := M)
              (etaKick n r expansion) tau z‖} ∩ shell) := measure_mono hsubset
    _ ≤ candidateFailure +
        ((ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H) +
          ENNReal.ofReal delta) + complementFailure) := by
      simpa only [μ] using hactual

/-- The sample-good and renewal ledgers retain their original charges when
the cross bound is supplied only on the Gaussian amplitude-good part. -/
theorem measure_initializationPostKickFrozenHighCandidateField_badEvent_le_of_sampleGood_and_amplitudeBound
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0)
    (eta tau radius C : ℝ) (htau : 0 < tau) (hC : 0 ≤ C)
    (shell : Set (NonAmplitudeEnvironment n r)) (hshell : MeasurableSet shell)
    (sampleGood renewalGood : Set (InitializationCoordinate n r → ℝ))
    (sourceFailure renewalFailure delta : ℝ)
    (hsourceFailureNonneg : 0 ≤ sourceFailure)
    (hrenewalFailureNonneg : 0 ≤ renewalFailure)
    (hsourceFailure :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        sampleGoodᶜ ≤ ENNReal.ofReal sourceFailure)
    (hrenewalLedger :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        renewalGoodᶜ ≤ ENNReal.ofReal renewalFailure)
    (hdelta : 0 < delta) (hdeltaOne : delta ≤ 1)
    (hcross : ∀ z : InitializationCoordinate n r → ℝ,
      nonAmplitudeEnvironmentTuple n r z ∈ shell → z ∈ sampleGood →
        z ∈ renewalGood →
        ‖(sourceActualCompressionStrictHighProjectionMatrix (M := M)
            (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ≤
          Real.sqrt ((4 * (((r + 1) * (M + 1) : ℕ) : ℝ) / 3) *
            (Real.log delta⁻¹ + 1 / 2)) →
          ‖(initializationPostFirstKickStrictReferenceCandidateFeatureMap
              target eta (nonAmplitudeEnvironmentTuple n r z)
              ((sourceActualCompressionStrictHighProjectionMatrix (M := M)
                (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
                (initializationStandardizedOutputAmplitudeEuclideanVector n r z))).comp
            (sourceShiftedLegendreL2HilbertEuclideanCompression
              (nonAmplitudeEnvironmentTuple n r z) M).adjoint‖ ≤ C)
    (hradius : (tau⁻¹ * C) * Real.sqrt
      ((4 * (((r + 1) * (M + 1) : ℕ) : ℝ) / 3) *
        (Real.log delta⁻¹ + 1 / 2)) < radius) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | nonAmplitudeEnvironmentTuple n r z ∈ shell ∧
        radius < ‖initializationPostKickFrozenHighCandidateField
          target (n := n) (r := r) (M := M) eta tau z‖} ≤
      ENNReal.ofReal (sourceFailure + renewalFailure) + ENNReal.ofReal delta := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let combinedGood := sampleGood ∩ renewalGood
  have hcombinedLedger : μ combinedGoodᶜ ≤
      ENNReal.ofReal (sourceFailure + renewalFailure) := by
    have hsubset : combinedGoodᶜ ⊆ sampleGoodᶜ ∪ renewalGoodᶜ := by
      intro z hz
      by_cases hsource : z ∈ sampleGood
      · right
        change z ∉ renewalGood
        intro hrenewal
        exact hz ⟨hsource, hrenewal⟩
      · exact Or.inl hsource
    calc
      μ combinedGoodᶜ ≤ μ (sampleGoodᶜ ∪ renewalGoodᶜ) :=
        measure_mono hsubset
      _ ≤ μ sampleGoodᶜ + μ renewalGoodᶜ := measure_union_le _ _
      _ ≤ ENNReal.ofReal sourceFailure + ENNReal.ofReal renewalFailure :=
        add_le_add hsourceFailure hrenewalLedger
      _ = ENNReal.ofReal (sourceFailure + renewalFailure) :=
        (ENNReal.ofReal_add hsourceFailureNonneg hrenewalFailureNonneg).symm
  have hcrossCombined : ∀ z : InitializationCoordinate n r → ℝ,
      nonAmplitudeEnvironmentTuple n r z ∈ shell → z ∈ combinedGood →
        ‖(sourceActualCompressionStrictHighProjectionMatrix (M := M)
            (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ≤
          Real.sqrt ((4 * (((r + 1) * (M + 1) : ℕ) : ℝ) / 3) *
            (Real.log delta⁻¹ + 1 / 2)) →
        ‖(initializationPostFirstKickStrictReferenceCandidateFeatureMap
            target eta (nonAmplitudeEnvironmentTuple n r z)
            ((sourceActualCompressionStrictHighProjectionMatrix (M := M)
              (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z))).comp
          (sourceShiftedLegendreL2HilbertEuclideanCompression
            (nonAmplitudeEnvironmentTuple n r z) M).adjoint‖ ≤ C := by
    intro z hzShell hzGood hamp
    exact hcross z hzShell hzGood.1 hzGood.2 hamp
  exact (measure_initializationPostKickFrozenHighCandidateField_badEvent_le_on_environmentShell_and_amplitudeBound
    target hn eta tau radius C htau hC shell hshell combinedGood
    (add_nonneg hsourceFailureNonneg hrenewalFailureNonneg)
    hdelta hdeltaOne hcombinedLedger hcrossCombined hradius).2

/-- Restrict the candidate cross estimate to a declared sample event and
charge that event's failure separately from the renewal ledger. This lets the
candidate tail use the same pointwise good event as the paper argument rather
than requiring a cross estimate for every amplitude over the environment shell. -/
theorem measure_initializationPostKickFrozenHighCandidateField_badEvent_le_of_sampleGood
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0)
    (eta tau radius C : ℝ) (htau : 0 < tau) (hC : 0 ≤ C)
    (shell : Set (NonAmplitudeEnvironment n r)) (hshell : MeasurableSet shell)
    (sampleGood renewalGood : Set (InitializationCoordinate n r → ℝ))
    (sourceFailure renewalFailure delta : ℝ)
    (hsourceFailureNonneg : 0 ≤ sourceFailure)
    (hrenewalFailureNonneg : 0 ≤ renewalFailure)
    (hsourceFailure :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        sampleGoodᶜ ≤ ENNReal.ofReal sourceFailure)
    (hrenewalLedger :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        renewalGoodᶜ ≤ ENNReal.ofReal renewalFailure)
    (hdelta : 0 < delta) (hdeltaOne : delta ≤ 1)
    (hcross : ∀ z : InitializationCoordinate n r → ℝ,
      nonAmplitudeEnvironmentTuple n r z ∈ shell → z ∈ sampleGood →
        z ∈ renewalGood →
          ‖(initializationPostFirstKickStrictReferenceCandidateFeatureMap
              target eta (nonAmplitudeEnvironmentTuple n r z)
              ((sourceActualCompressionStrictHighProjectionMatrix (M := M)
                (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
                (initializationStandardizedOutputAmplitudeEuclideanVector n r z))).comp
            (sourceShiftedLegendreL2HilbertEuclideanCompression
              (nonAmplitudeEnvironmentTuple n r z) M).adjoint‖ ≤ C)
    (hradius : (tau⁻¹ * C) * Real.sqrt
      ((4 * (((r + 1) * (M + 1) : ℕ) : ℝ) / 3) *
        (Real.log delta⁻¹ + 1 / 2)) < radius) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | nonAmplitudeEnvironmentTuple n r z ∈ shell ∧
        radius < ‖initializationPostKickFrozenHighCandidateField
          target (n := n) (r := r) (M := M) eta tau z‖} ≤
      ENNReal.ofReal (sourceFailure + renewalFailure) + ENNReal.ofReal delta := by
  exact measure_initializationPostKickFrozenHighCandidateField_badEvent_le_of_sampleGood_and_amplitudeBound
    target hn eta tau radius C htau hC shell hshell sampleGood renewalGood
    sourceFailure renewalFailure delta hsourceFailureNonneg hrenewalFailureNonneg
    hsourceFailure hrenewalLedger hdelta hdeltaOne
    (fun z hzShell hzGood hzRenewal _ ↦ hcross z hzShell hzGood hzRenewal) hradius

#print axioms measure_initializationPostKickFrozenHighCandidateField_badEvent_le_on_environmentShell_and_amplitudeBound
#print axioms measure_initializationPostKickFrozenHighCandidateField_badEvent_le_of_sampleGood_and_amplitudeBound

end

end MMNNTrain
