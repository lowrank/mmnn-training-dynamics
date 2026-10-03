import MMNNTrain.Initialization.EntryKick.Reference.InitializationPostKickStrictReferenceAnalyticKernelEnvironmentShell
import MMNNTrain.Initialization.Compression.Spectral.InitializationAdaptiveFeatureMapThreeWaySplit
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationStandardizedAmplitudeNormBound
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickStrictFrozenHighFixed
import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedExactScoreUniformPostKickLower
import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedQuadraticRemainderL2Bound
import MMNNTrain.Initialization.EntryKick.Fields.InitializationFirstKickScoreComplementDifference
import MMNNTrain.Initialization.Compression.Taylor.InitializationDirectTaylorH10SourceL2ScoreTail

/-!
# Projection-robust analytic-kernel event

The finite analytic-net row event depends only on the outer feature rows, so
it is unchanged when the output-amplitude block is replaced by its adaptive
strict-high orthogonal projection.  The only entry bound which changes is the
physical amplitude bound.  We control it by Euclidean norm contraction and
allow a slightly enlarged deterministic amplitude radius.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

private theorem initializationOutputAmplitudeVector_eq_physical_standardized_forChord
    {n r : ℕ} (hn : n ≠ 0) (z : InitializationCoordinate n r → ℝ) :
    initializationOutputAmplitudeVector n r z = physicalInitialAmplitudeOfEuclidean
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z) := by
  have hpos : (0 : ℝ) < n := by
    exact_mod_cast Nat.pos_of_ne_zero hn
  have hsqrt : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hpos)
  rw [initializationStandardizedOutputAmplitudeEuclideanVector_eq_sqrt_smul]
  change initializationOutputAmplitudeVector n r z =
    (Real.sqrt (n : ℝ))⁻¹ • (EuclideanSpace.equiv (Fin n) ℝ)
      ((EuclideanSpace.equiv (Fin n) ℝ).symm
        (Real.sqrt (n : ℝ) • initializationOutputAmplitudeVector n r z))
  rw [(EuclideanSpace.equiv (Fin n) ℝ).apply_symm_apply, smul_smul,
    inv_mul_cancel₀ hsqrt, one_smul]

/-- The adaptive strict-high orthogonal projection is norm-contracting. -/
theorem norm_sourceActualCompressionStrictHighProjection_apply_le
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (tau : ℝ)
    (x : InitialAmplitudeEuclideanSpace n) :
    ‖(sourceActualCompressionStrictHighProjectionMatrix
      (M := M) e tau).toEuclideanLin x‖ ≤ ‖x‖ := by
  let K : Submodule ℝ (InitialAmplitudeEuclideanSpace n) := LinearMap.range
    (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff
      (M := M) e (tau ^ 2)).toEuclideanLin
  let _ : CompleteSpace K := FiniteDimensional.complete ℝ K
  rw [sourceActualCompressionStrictHighProjectionMatrix_toEuclideanLin_eq]
  exact K.norm_starProjection_apply_le x

/-- The outer feature rows are literally unchanged by frozen-high amplitude
replacement. -/
theorem initializationOuterFeatureMatrix_postFirstKickStrictFrozenHighSample
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ)
    (high : InitialAmplitudeEuclideanSpace n) :
    initializationOuterFeatureMatrix n r
        (initializationPostFirstKickStrictFrozenHighSample
          (nonAmplitudeEnvironmentTuple n r z) high) =
      initializationOuterFeatureMatrix n r z := by
  have hagree :=
    initializationAgreesOnNonAmplitudeCoordinates_postFirstKickStrictFrozenHighSample z high
  funext k
  apply Prod.ext
  · exact (hagree (.outerBias k) (by simp)).symm
  · funext i
    exact (hagree (.outerWeight k i) (by simp)).symm

/-- Consequently every finite analytic row-net event is invariant under the
adaptive amplitude replacement. -/
theorem mem_initializationPostKickFiniteCurveNetEndpointGridBadEvent_frozenHigh_iff
    {n r N : ℕ} {I : Type*} [Fintype I]
    (ThetaNet : I → ℝ → Fin r → ℝ) (epsilon : ℝ)
    (z : InitializationCoordinate n r → ℝ)
    (high : InitialAmplitudeEuclideanSpace n) :
    initializationPostFirstKickStrictFrozenHighSample
        (nonAmplitudeEnvironmentTuple n r z) high ∈
        initializationPostKickFiniteCurveNetEndpointGridBadEvent
          (n := n) (N := N) ThetaNet epsilon ↔
      z ∈ initializationPostKickFiniteCurveNetEndpointGridBadEvent
        (n := n) (N := N) ThetaNet epsilon := by
  unfold initializationPostKickFiniteCurveNetEndpointGridBadEvent
  change postKickFiniteCurveNetEndpointGridBadEvent ThetaNet epsilon
      (initializationOuterFeatureMatrix n r
        (initializationPostFirstKickStrictFrozenHighSample
          (nonAmplitudeEnvironmentTuple n r z) high)) ↔
    postKickFiniteCurveNetEndpointGridBadEvent ThetaNet epsilon
      (initializationOuterFeatureMatrix n r z)
  rw [initializationOuterFeatureMatrix_postFirstKickStrictFrozenHighSample]

/-- A full-entry sample remains full-entry after strict-high projection once
the physical amplitude radius is enlarged past `sqrt n * A`.  All other
coordinates are inherited exactly. -/
theorem fullEntryEvent_postFirstKickStrictProjectedHigh_of_fullEntry
    {n r M : ℕ} (hn : n ≠ 0) {B A Aproj W H tau : ℝ}
    (hA : 0 ≤ A) (hAproj : Real.sqrt (n : ℝ) * A < Aproj)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ fullEntryEvent n r B A W H) :
    initializationPostFirstKickStrictFrozenHighSample
      (nonAmplitudeEnvironmentTuple n r z)
      ((sourceActualCompressionStrictHighProjectionMatrix
        (M := M) (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)) ∈
      fullEntryEvent n r B Aproj W H := by
  let xi := initializationStandardizedOutputAmplitudeEuclideanVector n r z
  let high := (sourceActualCompressionStrictHighProjectionMatrix
    (M := M) (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin xi
  let frozen := initializationPostFirstKickStrictFrozenHighSample
    (nonAmplitudeEnvironmentTuple n r z) high
  have hagree : initializationAgreesOnNonAmplitudeCoordinates z frozen := by
    exact initializationAgreesOnNonAmplitudeCoordinates_postFirstKickStrictFrozenHighSample z high
  have ha : ∀ k, |z (.outputAmplitude k)| ≤ A :=
    (outputBlockGoodEvent_decoded_bounds n r B A z hz.1.1.1).2
  have hxi : ‖xi‖ ≤ (n : ℝ) * A := by
    exact norm_initializationStandardizedOutputAmplitudeEuclideanVector_le z hA ha
  have hhigh : ‖high‖ ≤ (n : ℝ) * A :=
    (norm_sourceActualCompressionStrictHighProjection_apply_le
      (M := M) (nonAmplitudeEnvironmentTuple n r z) tau xi).trans hxi
  have hsqrt : 0 < Real.sqrt (n : ℝ) :=
    Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn))
  have hamp : ∀ k, |frozen (.outputAmplitude k)| < Aproj := by
    intro k
    have hk : |high k| ≤ ‖high‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le high k
    calc
      |frozen (.outputAmplitude k)| = (Real.sqrt (n : ℝ))⁻¹ * |high k| := by
        change |(Real.sqrt (n : ℝ))⁻¹ * high k| = _
        rw [abs_mul, abs_of_nonneg (inv_nonneg.2 hsqrt.le)]
      _ ≤ (Real.sqrt (n : ℝ))⁻¹ * ‖high‖ := by gcongr
      _ ≤ (Real.sqrt (n : ℝ))⁻¹ * ((n : ℝ) * A) := by gcongr
      _ = Real.sqrt (n : ℝ) * A := by
        have hsquare : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
          Real.mul_self_sqrt (Nat.cast_nonneg n)
        have hnfactor : (n : ℝ) * A =
            (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * A :=
          congrArg (fun q : ℝ ↦ q * A) hsquare.symm
        rw [hnfactor]
        field_simp
      _ < Aproj := hAproj
  change frozen ∈ fullEntryEvent n r B Aproj W H
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro hbad
    apply hz.1.1.1
    rcases hbad with hb | haBad
    · left
      change B ≤ |frozen .outputBias| at hb
      change B ≤ |z .outputBias|
      rw [hagree .outputBias (by simp)]
      exact hb
    · right
      rcases (mem_allOutputAmplitudeAbsTailEvent_iff n r Aproj frozen).1 haBad with
        ⟨k, hk⟩
      exact False.elim ((not_le_of_gt (hamp k)) hk)
  · intro houter
    apply hz.1.1.2
    rcases (mem_outerWeightMatrixAbsTailEvent_iff n r W frozen).1 houter with
      ⟨k, i, hki⟩
    refine (mem_outerWeightMatrixAbsTailEvent_iff n r W z).2 ⟨k, i, ?_⟩
    simpa only [(hagree (.outerWeight k i) (by simp)).symm] using hki
  · rcases hz.1.2 with ⟨hfreq, hphase, hbias⟩
    exact ⟨
      fun j ↦ by simpa only [(hagree (.innerFrequency j) (by simp)).symm] using hfreq j,
      fun j ↦ by simpa only [(hagree (.innerPhase j) (by simp)).symm] using hphase j,
      fun k ↦ by simpa only [(hagree (.outerBias k) (by simp)).symm] using hbias k⟩
  · intro hremaining
    apply hz.2
    rcases (mem_remainingTrainableAbsTailEvent_iff n r H frozen).1 hremaining with
      hb | hb | hw
    · exact (mem_remainingTrainableAbsTailEvent_iff n r H z).2 <| Or.inl <| by
        simpa only [(hagree .outputBias (by simp)).symm] using hb
    · rcases hb with ⟨i, hi⟩
      exact (mem_remainingTrainableAbsTailEvent_iff n r H z).2 <| Or.inr <| Or.inl
        ⟨i, by simpa only [(hagree (.hiddenBias i) (by simp)).symm] using hi⟩
    · rcases hw with ⟨i, j, hij⟩
      exact (mem_remainingTrainableAbsTailEvent_iff n r H z).2 <| Or.inr <| Or.inr
        ⟨i, j, by simpa only [(hagree (.hiddenWeight i j) (by simp)).symm] using hij⟩

/-- The projection-robust event charges the original full-entry event but
tests the finite row net at the enlarged projected-amplitude radius. -/
def initializationPostKickStrictProjectionAnalyticKernelGoodEvent
    (n r d L N M : ℕ) (target : RealTrigPolynomial)
    (B A Aproj W H step epsilon expansion tau : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  initializationPostKickAnalyticCurveNetGoodEvent n r d L N B A W H
    (initializationPostFirstKickAnalyticTaylorCoefficientRadius
      n r B Aproj W H target expansion) step epsilon

theorem measurableSet_initializationPostKickStrictProjectionAnalyticKernelGoodEvent
    (n r d L N M : ℕ) (target : RealTrigPolynomial)
    (B A Aproj W H step epsilon expansion tau : ℝ) :
    MeasurableSet (initializationPostKickStrictProjectionAnalyticKernelGoodEvent
      n r d L N M target B A Aproj W H step epsilon expansion tau) := by
  exact (measurableSet_fullEntryEvent n r B A W H).inter
    (measurableSet_initializationPostKickFiniteCurveNetEndpointGridBadEvent
      (postKickAnalyticTaylorCoefficientGrid r d L
        (initializationPostFirstKickAnalyticTaylorCoefficientRadius
          n r B Aproj W H target expansion) step) epsilon).compl

/-- The robust event has the same finite-net charge as the ordinary event;
the enlarged projected radius affects entropy locations, not their count. -/
theorem measureReal_initializationPostKickStrictProjectionAnalyticKernelGoodEvent_lower
    {n r d L N M : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N)
    (target : RealTrigPolynomial) {B A Aproj W H step epsilon expansion tau : ℝ}
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hepsilon : 0 ≤ epsilon) :
    1 - (fullEntryGaussianFailureBudget n r B A W H +
      postKickAnalyticCurveNetFailureBudget n r d L N epsilon) ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostKickStrictProjectionAnalyticKernelGoodEvent
          n r d L N M target B A Aproj W H step epsilon expansion tau) := by
  exact measureReal_initializationPostKickAnalyticCurveNetGoodEvent_lower
    hn hr hN hB hA hW hH hepsilon

/-- Membership in the robust raw event covers the adaptively projected and
reconstructed strict-high curve by the ordinary deterministic analytic net. -/
theorem strictProjectedFrozenSample_mem_analyticCurveNetGoodEvent
    {n r d L N M : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial)
    {B A Aproj W H step epsilon expansion tau : ℝ}
    (hA : 0 ≤ A) (hAproj : Real.sqrt (n : ℝ) * A < Aproj)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostKickStrictProjectionAnalyticKernelGoodEvent
      n r d L N M target B A Aproj W H step epsilon expansion tau) :
    initializationPostFirstKickStrictFrozenHighSample
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).1
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2 ∈
      initializationPostKickAnalyticCurveNetGoodEvent n r d L N B Aproj W H
        (initializationPostFirstKickAnalyticTaylorCoefficientRadius
          n r B Aproj W H target expansion) step epsilon := by
  let high := (sourceActualCompressionStrictHighProjectionMatrix
    (M := M) (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z)
  have hfull : initializationPostFirstKickStrictFrozenHighSample
      (nonAmplitudeEnvironmentTuple n r z) high ∈ fullEntryEvent n r B Aproj W H :=
    fullEntryEvent_postFirstKickStrictProjectedHigh_of_fullEntry
      (M := M) hn hA hAproj hz.1
  refine ⟨hfull, ?_⟩
  show initializationPostFirstKickStrictFrozenHighSample
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).1
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2 ∉
    initializationPostKickFiniteCurveNetEndpointGridBadEvent
      (postKickAnalyticTaylorCoefficientGrid r d L
        (initializationPostFirstKickAnalyticTaylorCoefficientRadius
          n r B Aproj W H target expansion) step) epsilon
  have hnot := hz.2
  simpa only [initializationActualStrictEnvironmentHigh,
    sourceActualCompressionStrictProjectedAmplitudePair_eq_toEuclideanLin, high] using
    ((mem_initializationPostKickFiniteCurveNetEndpointGridBadEvent_frozenHigh_iff
      (postKickAnalyticTaylorCoefficientGrid r d L
        (initializationPostFirstKickAnalyticTaylorCoefficientRadius
          n r B Aproj W H target expansion) step) epsilon z high).not.mpr hnot)

/-- Direct empirical/population comparison for the actual strict-high
reference, with no fixed-test concentration applied after adaptive selection. -/
theorem norm_finiteSourceFeatureCovariance_actualStrictReference_sub_population_le_of_projectionRobustEvent
    {n r d L N M : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N)
    (target : RealTrigPolynomial) (expansion : ℝ)
    {B A Aproj W H step epsilon tau : ℝ}
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hAproj0 : 0 ≤ Aproj)
    (hW : 0 ≤ W) (hH : 0 ≤ H) (hstep : 0 < step)
    (hepsilon : 0 ≤ epsilon)
    (hAproj : Real.sqrt (n : ℝ) * A < Aproj)
    (hreach : 2 * initializationPostFirstKickAnalyticTaylorCoefficientRadius
      n r B Aproj W H target expansion ≤ step * L)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostKickStrictProjectionAnalyticKernelGoodEvent
      n r d L N M target B A Aproj W H step epsilon expansion tau) :
    let eh := initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z
    ‖finiteSourceFeatureCovariance
        (initializationPostFirstKickStrictReferenceCandidateFeatureMap target
          (etaKick n r expansion) eh.1 eh.2) -
      postKickPopulationGaussianCovarianceOperator hr
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion
          (initializationPostFirstKickStrictFrozenHighSample eh.1 eh.2))‖ ≤
      initializationPostKickAnalyticCurveNetOperatorError
        n r d L N B Aproj W H step epsilon target expansion := by
  let eh := initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z
  apply norm_finiteSourceFeatureCovariance_strictReferenceCandidate_sub_population_le_of_mem_analyticKernelEnvironmentShell
    hn hr hN target expansion hB hAproj0 hW hH hstep hepsilon hreach
  exact strictProjectedFrozenSample_mem_analyticCurveNetGoodEvent
    (M := M) hn target hA hAproj hz

/-- Exact deterministic lower-chord transport needed for the strict-high
projection.  It deliberately asks for a *compactified chord-vector* error,
including the diagonal derivative branch; a pointwise `C⁰` curve error is not
enough. -/
theorem strictProjectedFrozenSample_mem_compactifiedChordLower_of_original_of_chordDistance
    {n r M : ℕ} (target : RealTrigPolynomial) (expansion tau : ℝ)
    {lower projectedLower error : ℝ}
    (hlower : 0 ≤ lower) (hprojectedLower : 0 ≤ projectedLower)
    (hmargin : Real.sqrt projectedLower + error ≤ Real.sqrt lower)
    {z : InitializationCoordinate n r → ℝ}
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hdistance : ∀ k : CompactifiedChordEndpoint,
      ‖hiddenCurveCompactifiedDividedDifferenceEuclideanVector
          (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1
              (decodeInitialization z).2 target.eval)
            (etaKick n r expansion)) k.1.1 k.1.2 -
        hiddenCurveCompactifiedDividedDifferenceEuclideanVector
          (decodeInitialization
            (initializationPostFirstKickStrictFrozenHighSample
              (initializationActualStrictEnvironmentHigh
                (n := n) (r := r) M tau z).1
              (initializationActualStrictEnvironmentHigh
                (n := n) (r := r) M tau z).2)).1
          (simultaneousStep
            (decodeInitialization
              (initializationPostFirstKickStrictFrozenHighSample
                (initializationActualStrictEnvironmentHigh
                  (n := n) (r := r) M tau z).1
                (initializationActualStrictEnvironmentHigh
                  (n := n) (r := r) M tau z).2)).2
            (populationGradient
              (decodeInitialization
                (initializationPostFirstKickStrictFrozenHighSample
                  (initializationActualStrictEnvironmentHigh
                    (n := n) (r := r) M tau z).1
                  (initializationActualStrictEnvironmentHigh
                    (n := n) (r := r) M tau z).2)).1
              (decodeInitialization
                (initializationPostFirstKickStrictFrozenHighSample
                  (initializationActualStrictEnvironmentHigh
                    (n := n) (r := r) M tau z).1
                  (initializationActualStrictEnvironmentHigh
                    (n := n) (r := r) M tau z).2)).2 target.eval)
            (etaKick n r expansion)) k.1.1 k.1.2‖ ≤ error) :
    initializationPostFirstKickStrictFrozenHighSample
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).1
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2 ∈
      initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
        n r target expansion projectedLower := by
  intro k
  let frozen := initializationPostFirstKickStrictFrozenHighSample
    (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).1
    (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2
  let u := hiddenCurveCompactifiedDividedDifferenceEuclideanVector
    (decodeInitialization z).1
    (simultaneousStep (decodeInitialization z).2
      (populationGradient (decodeInitialization z).1
        (decodeInitialization z).2 target.eval)
      (etaKick n r expansion)) k.1.1 k.1.2
  let v := hiddenCurveCompactifiedDividedDifferenceEuclideanVector
    (decodeInitialization frozen).1
    (simultaneousStep (decodeInitialization frozen).2
      (populationGradient (decodeInitialization frozen).1
        (decodeInitialization frozen).2 target.eval)
      (etaKick n r expansion)) k.1.1 k.1.2
  have hu : Real.sqrt lower ≤ ‖u‖ :=
    norm_hiddenCurveCompactifiedDividedDifference_ge_of_mem_postKickUniform
      hlower hzLower k
  have huv : ‖u - v‖ ≤ error := by simpa only [u, v, frozen] using hdistance k
  have htriangle : ‖u‖ ≤ ‖u - v‖ + ‖v‖ := by
    simpa only [sub_add_cancel] using norm_add_le (u - v) v
  have hv : Real.sqrt projectedLower ≤ ‖v‖ := by linarith
  change projectedLower ≤ ∑ i, (v i) ^ 2
  rw [← EuclideanSpace.real_norm_sq_eq]
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg projectedLower) hv 2
  rw [Real.sq_sqrt hprojectedLower] at hsq
  exact hsq

/-- Uniform compactified chord-vector stability for an arbitrary standardized
amplitude split.  Unlike the `C⁰` comparison, this uses the exact
compactified-score identity and therefore controls the diagonal derivative
branch as well. -/
theorem norm_postFirstKickCompactifiedChord_sub_frozenHigh_le_of_split_sourceL2_bounds
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0) (expansion : ℝ)
    (z : InitializationCoordinate n r → ℝ)
    (high complement : InitialAmplitudeEuclideanSpace n)
    (hsplit : high + complement =
      initializationStandardizedOutputAmplitudeEuclideanVector n r z)
    (hfrequency : ∀ j, |(decodeInitialization z).1.innerFrequency j| ≤ 1)
    (D H E : ℝ) (hD0 : 0 ≤ D) (hH0 : 0 ≤ H) (hE0 : 0 ≤ E)
    (hD : ‖initialResidualOffsetL2 (nonAmplitudeEnvironmentTuple n r z) target.eval
      target.continuous_eval‖ ≤ D)
    (hH : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z) high‖ ≤ H)
    (hE : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z) complement‖ ≤ E)
    (x y : ℝ) :
    ‖hiddenCurveCompactifiedDividedDifferenceEuclideanVector
        (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1
            (decodeInitialization z).2 target.eval)
          (etaKick n r expansion)) x y -
      hiddenCurveCompactifiedDividedDifferenceEuclideanVector
        (decodeInitialization
          (initializationPostFirstKickStrictFrozenHighSample
            (nonAmplitudeEnvironmentTuple n r z) high)).1
        (simultaneousStep
          (decodeInitialization
            (initializationPostFirstKickStrictFrozenHighSample
              (nonAmplitudeEnvironmentTuple n r z) high)).2
          (populationGradient
            (decodeInitialization
              (initializationPostFirstKickStrictFrozenHighSample
                (nonAmplitudeEnvironmentTuple n r z) high)).1
            (decodeInitialization
              (initializationPostFirstKickStrictFrozenHighSample
                (nonAmplitudeEnvironmentTuple n r z) high)).2 target.eval)
          (etaKick n r expansion)) x y‖ ≤
      (r : ℝ) * |expansion| * (E * (D + 2 * H + E)) := by
  let e := nonAmplitudeEnvironmentTuple n r z
  let frozen := initializationPostFirstKickStrictFrozenHighSample e high
  let q := E * (D + 2 * H + E)
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hphysical : initializationOutputAmplitudeVector n r z =
      physicalInitialAmplitudeOfEuclidean high +
        physicalInitialAmplitudeOfEuclidean complement := by
    calc
      initializationOutputAmplitudeVector n r z = physicalInitialAmplitudeOfEuclidean
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z) :=
      initializationOutputAmplitudeVector_eq_physical_standardized_forChord hn z
      _ = physicalInitialAmplitudeOfEuclidean (high + complement) := by rw [hsplit]
      _ = _ := by
        unfold physicalInitialAmplitudeOfEuclidean
        rw [map_add, smul_add]
  have hfrozenAmplitude : initializationOutputAmplitudeVector n r frozen =
      physicalInitialAmplitudeOfEuclidean high := by
    dsimp only [frozen]
    rw [initializationPostFirstKickStrictFrozenHighSample,
      initializationOutputAmplitudeVector_nonAmplitudeEnvironmentAmplitudeLift]
    rfl
  have hfrozenEnvironment : nonAmplitudeEnvironmentTuple n r frozen = e := by
    exact nonAmplitudeEnvironmentTuple_postFirstKickStrictFrozenHighSample e high
  have hfixed : (decodeInitialization z).1 = (decodeInitialization frozen).1 := by
    dsimp only [frozen, e]
    exact decodeInitialization_fixed_eq_postFirstKickStrictFrozenHighSample z high
  have hsourceHigh :
      ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
        ((EuclideanSpace.equiv (Fin n) ℝ).symm
          (Real.sqrt (n : ℝ) • physicalInitialAmplitudeOfEuclidean high))‖ ≤ H := by
    rw [standardized_physicalInitialAmplitudeOfEuclidean_eq hn high]
    simpa only [e] using hH
  have hsourceComplement :
      ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
        ((EuclideanSpace.equiv (Fin n) ℝ).symm
          (Real.sqrt (n : ℝ) • physicalInitialAmplitudeOfEuclidean complement))‖ ≤ E := by
    rw [standardized_physicalInitialAmplitudeOfEuclidean_eq hn complement]
    simpa only [e] using hE
  have hscore (i : Fin r) :
      |initialHiddenKickCompactifiedChordScore e target.eval
          (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y i -
        initialHiddenKickCompactifiedChordScore e target.eval
          (physicalInitialAmplitudeOfEuclidean high) (decodeInitialization z).1 x y i| ≤ q := by
    rw [hphysical]
    exact abs_initialHiddenKickCompactifiedChordScore_add_sub_le_of_sourceL2_bounds
      (Nat.pos_of_ne_zero hn) e target.eval (decodeInitialization z).1 x y hfrequency i
      (physicalInitialAmplitudeOfEuclidean high)
      (physicalInitialAmplitudeOfEuclidean complement) D H E target.continuous_eval
      (by simpa only [e] using hD) hsourceHigh hsourceComplement
  have hfrequencyFrozen : ∀ j,
      |(decodeInitialization frozen).1.innerFrequency j| ≤ 1 := by
    rw [← hfixed]
    exact hfrequency
  have hzIdentity :=
    initializationPostFirstKickHiddenCurveCompactifiedDividedDifferenceEuclideanVector_eq
      z target.continuous_eval hn expansion x y hfrequency
  have hfIdentity :=
    initializationPostFirstKickHiddenCurveCompactifiedDividedDifferenceEuclideanVector_eq
      frozen target.continuous_eval hn expansion x y hfrequencyFrozen
  have hinitial :
      hiddenCurveCompactifiedDividedDifferenceEuclideanVector (decodeInitialization z).1
          (decodeInitialization z).2 x y =
        hiddenCurveCompactifiedDividedDifferenceEuclideanVector (decodeInitialization frozen).1
          (decodeInitialization frozen).2 x y := by
    ext i
    unfold hiddenCurveCompactifiedDividedDifferenceEuclideanVector
      hiddenCurveCompactifiedDividedDifference hiddenCoordinateCompactifiedDividedDifference
    by_cases hxy : x = y
    · simp only [hxy, ↓reduceIte]
      congr 1
    · simp only [hxy, ↓reduceIte]
      rw [hiddenCoordinate_decoded_eq_postFirstKickStrictFrozenHighSample z high i x,
        hiddenCoordinate_decoded_eq_postFirstKickStrictFrozenHighSample z high i y]
  have hcoordinate (i : Fin r) :
      |(hiddenCurveCompactifiedDividedDifferenceEuclideanVector
          (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1
              (decodeInitialization z).2 target.eval)
            (etaKick n r expansion)) x y -
        hiddenCurveCompactifiedDividedDifferenceEuclideanVector
          (decodeInitialization frozen).1
          (simultaneousStep (decodeInitialization frozen).2
            (populationGradient (decodeInitialization frozen).1
              (decodeInitialization frozen).2 target.eval)
            (etaKick n r expansion)) x y) i| ≤
        Real.sqrt (r : ℝ) * |expansion| * q := by
    rw [hzIdentity, hfIdentity, hinitial, hfrozenEnvironment, hfrozenAmplitude, ← hfixed]
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_mul, abs_neg,
      abs_of_nonneg (Real.sqrt_nonneg (r : ℝ))]
    exact mul_le_mul_of_nonneg_left (hscore i)
      (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
  let C := Real.sqrt (r : ℝ) * |expansion| * q
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  rw [EuclideanSpace.norm_eq]
  calc
    Real.sqrt (∑ i, ‖(hiddenCurveCompactifiedDividedDifferenceEuclideanVector
        (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1
            (decodeInitialization z).2 target.eval)
          (etaKick n r expansion)) x y -
      hiddenCurveCompactifiedDividedDifferenceEuclideanVector
        (decodeInitialization frozen).1
        (simultaneousStep (decodeInitialization frozen).2
          (populationGradient (decodeInitialization frozen).1
            (decodeInitialization frozen).2 target.eval)
          (etaKick n r expansion)) x y) i‖ ^ 2) ≤
        Real.sqrt ((r : ℝ) * C ^ 2) := by
      apply Real.sqrt_le_sqrt
      calc
        _ ≤ ∑ _i : Fin r, C ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (by simpa only [C] using hcoordinate i) 2
        _ = (r : ℝ) * C ^ 2 := by simp
    _ = (r : ℝ) * |expansion| * q := by
      rw [Real.sqrt_mul (Nat.cast_nonneg r), Real.sqrt_sq_eq_abs, abs_of_nonneg hC]
      dsimp only [C]
      calc
        Real.sqrt (r : ℝ) * (Real.sqrt (r : ℝ) * |expansion| * q) =
            (Real.sqrt (r : ℝ) * Real.sqrt (r : ℝ)) * |expansion| * q := by ring
        _ = (r : ℝ) * |expansion| * q := by
          rw [Real.mul_self_sqrt (Nat.cast_nonneg r)]

/-- Strict-projection specialization of the uniform compactified chord-vector
estimate. -/
theorem norm_postFirstKickCompactifiedChord_sub_actualStrictFrozenHigh_le_of_sourceL2_bounds
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0)
    (tau expansion : ℝ) (z : InitializationCoordinate n r → ℝ)
    (hfrequency : ∀ j, |(decodeInitialization z).1.innerFrequency j| ≤ 1)
    (D H E : ℝ) (hD0 : 0 ≤ D) (hH0 : 0 ≤ H) (hE0 : 0 ≤ E)
    (hD : ‖initialResidualOffsetL2 (nonAmplitudeEnvironmentTuple n r z) target.eval
      target.continuous_eval‖ ≤ D)
    (hH : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2‖ ≤ H)
    (hE : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationActualStrictComplement (n := n) (r := r) M tau z)‖ ≤ E)
    (x y : ℝ) :
    ‖hiddenCurveCompactifiedDividedDifferenceEuclideanVector
        (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1
            (decodeInitialization z).2 target.eval)
          (etaKick n r expansion)) x y -
      hiddenCurveCompactifiedDividedDifferenceEuclideanVector
        (decodeInitialization
          (initializationPostFirstKickStrictFrozenHighSample
            (initializationActualStrictEnvironmentHigh
              (n := n) (r := r) M tau z).1
            (initializationActualStrictEnvironmentHigh
              (n := n) (r := r) M tau z).2)).1
        (simultaneousStep
          (decodeInitialization
            (initializationPostFirstKickStrictFrozenHighSample
              (initializationActualStrictEnvironmentHigh
                (n := n) (r := r) M tau z).1
              (initializationActualStrictEnvironmentHigh
                (n := n) (r := r) M tau z).2)).2
          (populationGradient
            (decodeInitialization
              (initializationPostFirstKickStrictFrozenHighSample
                (initializationActualStrictEnvironmentHigh
                  (n := n) (r := r) M tau z).1
                (initializationActualStrictEnvironmentHigh
                  (n := n) (r := r) M tau z).2)).1
            (decodeInitialization
              (initializationPostFirstKickStrictFrozenHighSample
                (initializationActualStrictEnvironmentHigh
                  (n := n) (r := r) M tau z).1
                (initializationActualStrictEnvironmentHigh
                  (n := n) (r := r) M tau z).2)).2 target.eval)
          (etaKick n r expansion)) x y‖ ≤
      (r : ℝ) * |expansion| * (E * (D + 2 * H + E)) := by
  apply norm_postFirstKickCompactifiedChord_sub_frozenHigh_le_of_split_sourceL2_bounds
    target hn expansion z
    (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2
    (initializationActualStrictComplement (n := n) (r := r) M tau z)
    _ hfrequency D H E hD0 hH0 hE0 hD hH hE x y
  change
    (sourceActualCompressionStrictHighProjectionMatrix (M := M)
      (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) +
      (sourceActualCompressionStrictHighComplementMatrix (M := M)
        (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) =
      initializationStandardizedOutputAmplitudeEuclideanVector n r z
  exact sourceActualCompressionStrictHighProjection_add_complement_apply
    (nonAmplitudeEnvironmentTuple n r z) tau
    (initializationStandardizedOutputAmplitudeEuclideanVector n r z)

end

end MMNNTrain
