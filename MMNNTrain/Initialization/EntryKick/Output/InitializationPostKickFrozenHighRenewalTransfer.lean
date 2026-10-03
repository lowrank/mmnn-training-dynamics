import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickStrictFrozenHighFixed
import MMNNTrain.Initialization.EntryKick.Fields.InitializationPostKickPointScoreSeparation
import MMNNTrain.Initialization.EntryKick.Fields.InitializationFirstKickScoreComplementDifference
import MMNNTrain.Initialization.EntryKick.Reference.InitializationPostKickStrictReferenceMapErrorSchedule
import MMNNTrain.Initialization.Trajectory.InitializationActualRenewalCrossOperatorBound
import MMNNTrain.Initialization.Reference.InitializationActualStrictHighMixedOperatorBridge
import MMNNTrain.Paper.DeterministicTubeRenewalHilbertGrid
import MMNNTrain.Paper.DeterministicTubeRenewalHilbertAnalyticClass
import MMNNTrain.Paper.ExactKickPointScoreH10GridPromotion

set_option maxHeartbeats 2000000

/-!
# Reuse of the uniform renewal event for the frozen-high reference

The row-moment and finite-grid parts of the renewal event depend only on the
non-amplitude environment.  They therefore transfer from the sampled point to
the sample with its amplitude block replaced by the exposed strict-high
component.  The replacement need not itself satisfy full entry: the analytic
class renewal theorem consumes these two environment events separately.
-/

namespace MMNNTrain

noncomputable section

local instance {r M : ℕ} :
    FiniteDimensional ℝ (shiftedLegendreL2HilbertSubspace r M) :=
  finiteDimensional_shiftedLegendreL2HilbertSubspace r M

local instance {r M : ℕ} :
    CompleteSpace (shiftedLegendreL2HilbertSubspace r M) :=
  FiniteDimensional.complete ℝ (shiftedLegendreL2HilbertSubspace r M)

/-- The actual strict-high spectral contraction converts any source
cross-operator estimate into a bound on the operator restricted to the
strict-high amplitude subspace. -/
theorem norm_comp_sourceActualStrictHighProjection_le_of_compressedSourceAdjoint
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) {tau : ℝ} (htau : 0 < tau)
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (T : InitialAmplitudeEuclideanSpace n →L[ℝ] F) {C : ℝ}
    (hcross : ‖T.comp
      (sourceShiftedLegendreL2HilbertEuclideanCompression e M).adjoint‖ ≤ C) :
    ‖T.comp (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
      (sourceActualCompressionStrictHighProjectionMatrix (M := M) e tau))‖ ≤ tau⁻¹ * C := by
  calc
    _ ≤ tau⁻¹ * ‖T.comp
        (sourceShiftedLegendreL2HilbertEuclideanCompression e M).adjoint‖ :=
      opNorm_comp_sourceActualCompressionStrictHighProjection_le e htau T
    _ ≤ tau⁻¹ * C :=
      mul_le_mul_of_nonneg_left hcross (inv_nonneg.mpr htau.le)

/-- The row-moment and uniform analytic-grid components of a renewal-good
sample are unchanged when its output-amplitude block is replaced by any
exposed high vector.  In particular this transfer does not require the
replacement sample to satisfy full entry or a literal point-score event. -/
theorem initializationPostKickHilbertRenewalEnvironmentParts_postFirstKickStrictFrozenHighSample
    {n r d L : ℕ} (B A W H Rnew Rold step x : ℝ)
    (z : InitializationCoordinate n r → ℝ) (high : InitialAmplitudeEuclideanSpace n)
    (hgood : z ∈ initializationPostKickHilbertRenewalGoodEvent
      n r d L B A W H Rnew Rold step x) :
    initializationPostFirstKickStrictFrozenHighSample
        (nonAmplitudeEnvironmentTuple n r z) high ∈
        initializationOuterRowFourthConcreteGoodEvent n r ∧
      initializationPostFirstKickStrictFrozenHighSample
        (nonAmplitudeEnvironmentTuple n r z) high ∉
        initializationPostKickAnalyticTaylorGridHilbertBadEvent
          n r d L Rnew Rold step x := by
  let frozen := initializationPostFirstKickStrictFrozenHighSample
    (nonAmplitudeEnvironmentTuple n r z) high
  have hagree := initializationAgreesOnNonAmplitudeCoordinates_postFirstKickStrictFrozenHighSample
    z high
  have hbias (k : Fin n) : z (.outerBias k) = frozen (.outerBias k) :=
    hagree (.outerBias k) (by intro j h; cases h)
  have hweight (k : Fin n) (i : Fin r) :
      z (.outerWeight k i) = frozen (.outerWeight k i) :=
    hagree (.outerWeight k i) (by intro j h; cases h)
  have hrows : frozen ∈ initializationOuterRowFourthConcreteGoodEvent n r := by
    have hrowparts : z ∈ initializationOuterRowFourthConcreteGoodEvent n r := hgood.2.1
    change (∀ k : Fin n,
        (∑ i : Fin r, frozen (.outerWeight k i) ^ 2) ≤ 1) ∧
      (∀ u : EuclideanSpace ℝ (Fin r), ‖u‖ = 1 →
        (∑ k : Fin n,
          (∑ i : Fin r, u i * frozen (.outerWeight k i)) ^ 4) ≤
          2 * (n : ℝ) / (r : ℝ) ^ 2)
    change (∀ k : Fin n,
        (∑ i : Fin r, z (.outerWeight k i) ^ 2) ≤ 1) ∧
        (∀ u : EuclideanSpace ℝ (Fin r), ‖u‖ = 1 →
        (∑ k : Fin n,
          (∑ i : Fin r, u i * z (.outerWeight k i)) ^ 4) ≤
          2 * (n : ℝ) / (r : ℝ) ^ 2) at hrowparts
    rcases hrowparts with ⟨henergy, hfourth⟩
    refine ⟨?_, ?_⟩
    · intro k
      have hsum : (∑ i : Fin r, frozen (.outerWeight k i) ^ 2) =
          ∑ i : Fin r, z (.outerWeight k i) ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hweight]
      rw [hsum]
      exact henergy k
    · intro u hu
      have hsum :
          (∑ k : Fin n,
            (∑ i : Fin r, u i * frozen (.outerWeight k i)) ^ 4) =
          ∑ k : Fin n,
            (∑ i : Fin r, u i * z (.outerWeight k i)) ^ 4 := by
        apply Finset.sum_congr rfl
        intro k _
        congr 1
      rw [hsum]
      exact hfourth u hu
  have hmatrix : initializationOuterFeatureMatrix n r frozen =
      initializationOuterFeatureMatrix n r z := by
    funext k
    change initializationOuterFeatureRowPair n r k frozen =
      initializationOuterFeatureRowPair n r k z
    simp only [initializationOuterFeatureRowPair]
    exact Prod.ext (hbias k).symm (funext fun i ↦ (hweight k i).symm)
  have hgrid : frozen ∉
      initializationPostKickAnalyticTaylorGridHilbertBadEvent
        n r d L Rnew Rold step x := by
    change initializationOuterFeatureMatrix n r frozen ∉
      postKickAnalyticTaylorGridHilbertBadEvent n r d L Rnew Rold step x
    rw [hmatrix]
    change z ∉ initializationPostKickAnalyticTaylorGridHilbertBadEvent
      n r d L Rnew Rold step x
    exact hgood.2.2
  exact ⟨hrows, hgrid⟩

/-- Analytic-class renewal bound for a fixed pair of sine curves and a sample
whose environment has already been certified. -/
private theorem deterministicTubeRenewalThreeBlockRowL2_congr
    {r : ℕ} {Theta Theta' Psi Psi' : ℝ → Fin r → ℝ}
    {p p' : ℝ × (Fin r → ℝ)}
    (hTheta : Theta = Theta') (hPsi : Psi = Psi') (hp : p = p')
    (hThetaContinuous : Continuous Theta) (hPsiContinuous : Continuous Psi)
    (hTheta'Continuous : Continuous Theta') (hPsi'Continuous : Continuous Psi') :
    deterministicTubeRenewalThreeBlockRowL2 Theta Psi p
      hThetaContinuous hPsiContinuous =
    deterministicTubeRenewalThreeBlockRowL2 Theta' Psi' p'
      hTheta'Continuous hPsi'Continuous := by
  subst Theta'
  subst Psi'
  subst p'
  rfl

private theorem norm_frozenAnalyticRenewalRow_le
    {n r d L : ℕ} (hn : 1 ≤ n) (hr : r ≠ 0)
    (step x : ℝ) (hstep : 0 < step) (hreach : 2 * (n : ℝ) ^ 5 ≤ step * L)
    (frozen : InitializationCoordinate n r → ℝ)
    (hrowGood : frozen ∈ initializationOuterRowFourthConcreteGoodEvent n r)
    (hgridGood : frozen ∉ initializationPostKickAnalyticTaylorGridHilbertBadEvent
      n r d L ((n : ℝ) ^ 5) ((n : ℝ) ^ 5) step x)
    (cNew cOld : EuclideanSpace ℝ (Fin r))
    (aNew aOld : Fin n → EuclideanSpace ℝ (Fin r))
    (omegaNew omegaOld betaNew betaOld : Fin n → ℝ)
    (hfreqNew : ∀ j, |omegaNew j| ≤ 1) (hfreqOld : ∀ j, |omegaOld j| ≤ 1)
    (hbudgetNew : ‖cNew‖ + analyticSineColumnFrobeniusNorm aNew ≤ (n : ℝ) ^ 4)
    (hbudgetOld : ‖cOld‖ + analyticSineColumnFrobeniusNorm aOld ≤ (n : ℝ) ^ 4)
    {c U : ℝ} (hc : 0 < c)
    (hprefactor : U / (6 * Real.sqrt (r : ℝ)) ≤ (n : ℝ) ^ 2)
    (hmargin : 5000 * Real.log n ≤ 36 * c ^ 2)
    (hlower : ∀ xy : deterministicTubeRenewalSourceSquare,
      c ≤ Real.sqrt (∑ i,
        (analyticSineCurve cNew aNew omegaNew betaNew xy.1.1 i -
          analyticSineCurve cOld aOld omegaOld betaOld xy.2.1 i) ^ 2) /
        Real.sqrt (r : ℝ))
    (hupper : ∀ xy : deterministicTubeRenewalSourceSquare,
      Real.sqrt (∑ i,
        (analyticSineCurve cNew aNew omegaNew betaNew xy.1.1 i -
          analyticSineCurve cOld aOld omegaOld betaOld xy.2.1 i) ^ 2) /
        Real.sqrt (r : ℝ) ≤ U) :
    ‖∑ k, deterministicTubeRenewalThreeBlockRowL2
        (fun t i ↦ analyticSineCurve cNew aNew omegaNew betaNew t i)
        (fun t i ↦ analyticSineCurve cOld aOld omegaOld betaOld t i)
        (initializationOuterFeatureMatrix n r frozen k)
        (continuous_analyticSineCurveCoordinateFunction cNew aNew omegaNew betaNew)
        (continuous_analyticSineCurveCoordinateFunction cOld aOld omegaOld betaOld)‖ ≤
      hilbertBernsteinRadius
          ((n : ℝ) * (128 * (2 * Real.exp (7 / 4)))) 8 x +
        16 * (n : ℝ) * (r : ℝ) *
          (analyticSineAmbientGridApproximationError n r d aNew step +
            analyticSineAmbientGridApproximationError n r d aOld step) +
        3 * (n : ℝ) * Real.exp (-21 * Real.log n) := by
  exact norm_sum_hilbertRenewal_le_of_analyticClass_and_chordBounds
    (n := n) (r := r) (d := d) (L := L) (z := frozen) hn hr step x hstep hreach
    hrowGood hgridGood cNew cOld aNew aOld omegaNew omegaOld betaNew betaOld
    hfreqNew hfreqOld hbudgetNew hbudgetOld hc hprefactor hmargin hlower hupper

/-- The frozen-high candidate's compressed source cross-operator obeys the
uniform renewal estimate without the literal point-score premise.  The only
curve-specific inputs are the explicit analytic-class budgets and old--new
chord bounds; the row/grid event is transferred from the original sample. -/
private theorem norm_frozenHighCandidateRenewalRowSum_le
    (target : RealTrigPolynomial) {n r d L : ℕ} (hn : n ≠ 0)
    (hr : r ≠ 0) (expansion : ℝ)
    (B A W H step x : ℝ)
    (hstep : 0 < step) (hreach : 2 * (n : ℝ) ^ 5 ≤ step * L)
    (z : InitializationCoordinate n r → ℝ) (high : InitialAmplitudeEuclideanSpace n)
    (hgood : z ∈ initializationPostKickHilbertRenewalGoodEvent
      n r d L B A W H ((n : ℝ) ^ 5) ((n : ℝ) ^ 5) step x)
    (cNew cOld : EuclideanSpace ℝ (Fin r))
    (aNew aOld : Fin n → EuclideanSpace ℝ (Fin r))
    (omegaNew omegaOld betaNew betaOld : Fin n → ℝ)
    (hfreqNew : ∀ j, |omegaNew j| ≤ 1)
    (hfreqOld : ∀ j, |omegaOld j| ≤ 1)
    (hbudgetNew : ‖cNew‖ + analyticSineColumnFrobeniusNorm aNew ≤ (n : ℝ) ^ 4)
    (hbudgetOld : ‖cOld‖ + analyticSineColumnFrobeniusNorm aOld ≤ (n : ℝ) ^ 4)
    {c U : ℝ} (hc : 0 < c)
    (hprefactor : U / (6 * Real.sqrt (r : ℝ)) ≤ (n : ℝ) ^ 2)
    (hmargin : 5000 * Real.log n ≤ 36 * c ^ 2)
    (hlower : ∀ xy : deterministicTubeRenewalSourceSquare,
      c ≤ Real.sqrt (∑ i,
        (analyticSineCurve cNew aNew omegaNew betaNew xy.1.1 i -
          analyticSineCurve cOld aOld omegaOld betaOld xy.2.1 i) ^ 2) /
        Real.sqrt (r : ℝ))
    (hupper : ∀ xy : deterministicTubeRenewalSourceSquare,
      Real.sqrt (∑ i,
        (analyticSineCurve cNew aNew omegaNew betaNew xy.1.1 i -
          analyticSineCurve cOld aOld omegaOld betaOld xy.2.1 i) ^ 2) /
        Real.sqrt (r : ℝ) ≤ U)
    (hnewCurve : (fun t i ↦ analyticSineCurve cNew aNew omegaNew betaNew t i) =
      initializationPostFirstKickHiddenCurveContinuousMap target expansion
        (initializationPostFirstKickStrictFrozenHighSample
          (nonAmplitudeEnvironmentTuple n r z) high))
    (holdCurve : (fun t i ↦ analyticSineCurve cOld aOld omegaOld betaOld t i) =
      initializationInitialHiddenCurveContinuousMap
        (initializationPostFirstKickStrictFrozenHighSample
          (nonAmplitudeEnvironmentTuple n r z) high)) :
    ‖∑ k, deterministicTubeRenewalThreeBlockRowL2
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion
          (initializationPostFirstKickStrictFrozenHighSample
            (nonAmplitudeEnvironmentTuple n r z) high))
        (initializationInitialHiddenCurveContinuousMap
          (initializationPostFirstKickStrictFrozenHighSample
            (nonAmplitudeEnvironmentTuple n r z) high))
        (initializationOuterFeatureMatrix n r
          (initializationPostFirstKickStrictFrozenHighSample
            (nonAmplitudeEnvironmentTuple n r z) high) k)
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion
          (initializationPostFirstKickStrictFrozenHighSample
            (nonAmplitudeEnvironmentTuple n r z) high)).continuous_toFun
        (initializationInitialHiddenCurveContinuousMap
          (initializationPostFirstKickStrictFrozenHighSample
            (nonAmplitudeEnvironmentTuple n r z) high)).continuous_toFun‖ ≤
      hilbertBernsteinRadius
          ((n : ℝ) * (128 * (2 * Real.exp (7 / 4)))) 8 x +
        16 * (n : ℝ) * (r : ℝ) *
          (analyticSineAmbientGridApproximationError n r d aNew step +
            analyticSineAmbientGridApproximationError n r d aOld step) +
        3 * (n : ℝ) * Real.exp (-21 * Real.log n) := by
  let frozen := initializationPostFirstKickStrictFrozenHighSample
    (nonAmplitudeEnvironmentTuple n r z) high
  have hagree := initializationAgreesOnNonAmplitudeCoordinates_postFirstKickStrictFrozenHighSample
    z high
  have hbias (k : Fin n) : z (.outerBias k) = frozen (.outerBias k) :=
    hagree (.outerBias k) (by intro j h; cases h)
  have hweight (k : Fin n) (i : Fin r) :
      z (.outerWeight k i) = frozen (.outerWeight k i) :=
    hagree (.outerWeight k i) (by intro j h; cases h)
  have hmatrix : initializationOuterFeatureMatrix n r frozen =
      initializationOuterFeatureMatrix n r z := by
    funext k
    change initializationOuterFeatureRowPair n r k frozen =
      initializationOuterFeatureRowPair n r k z
    simp only [initializationOuterFeatureRowPair]
    exact Prod.ext (hbias k).symm (funext fun i ↦ (hweight k i).symm)
  have hrowBound := norm_frozenAnalyticRenewalRow_le
    (Nat.one_le_iff_ne_zero.mpr hn) hr step x hstep hreach z hgood.2.1 hgood.2.2
    cNew cOld aNew aOld omegaNew omegaOld betaNew betaOld hfreqNew hfreqOld
    hbudgetNew hbudgetOld hc hprefactor hmargin hlower hupper
  have hrowEq (k : Fin n) :
      deterministicTubeRenewalThreeBlockRowL2
          (initializationPostFirstKickHiddenCurveContinuousMap target expansion frozen)
          (initializationInitialHiddenCurveContinuousMap frozen)
          (initializationOuterFeatureMatrix n r frozen k)
          (initializationPostFirstKickHiddenCurveContinuousMap target expansion
            frozen).continuous_toFun
          (initializationInitialHiddenCurveContinuousMap frozen).continuous_toFun =
        deterministicTubeRenewalThreeBlockRowL2
          (fun t i ↦ analyticSineCurve cNew aNew omegaNew betaNew t i)
          (fun t i ↦ analyticSineCurve cOld aOld omegaOld betaOld t i)
          (initializationOuterFeatureMatrix n r z k)
          (continuous_analyticSineCurveCoordinateFunction cNew aNew omegaNew betaNew)
          (continuous_analyticSineCurveCoordinateFunction cOld aOld omegaOld betaOld) := by
    exact deterministicTubeRenewalThreeBlockRowL2_congr hnewCurve.symm holdCurve.symm
      (congrFun hmatrix k)
      (initializationPostFirstKickHiddenCurveContinuousMap target expansion
        frozen).continuous_toFun
      (initializationInitialHiddenCurveContinuousMap frozen).continuous_toFun
      (continuous_analyticSineCurveCoordinateFunction cNew aNew omegaNew betaNew)
      (continuous_analyticSineCurveCoordinateFunction cOld aOld omegaOld betaOld)
  have hsum :
      (∑ k, deterministicTubeRenewalThreeBlockRowL2
          (initializationPostFirstKickHiddenCurveContinuousMap target expansion frozen)
          (initializationInitialHiddenCurveContinuousMap frozen)
          (initializationOuterFeatureMatrix n r frozen k)
          (initializationPostFirstKickHiddenCurveContinuousMap target expansion
            frozen).continuous_toFun
          (initializationInitialHiddenCurveContinuousMap frozen).continuous_toFun) =
        ∑ k, deterministicTubeRenewalThreeBlockRowL2
          (fun t i ↦ analyticSineCurve cNew aNew omegaNew betaNew t i)
          (fun t i ↦ analyticSineCurve cOld aOld omegaOld betaOld t i)
          (initializationOuterFeatureMatrix n r z k)
          (continuous_analyticSineCurveCoordinateFunction cNew aNew omegaNew betaNew)
          (continuous_analyticSineCurveCoordinateFunction cOld aOld omegaOld betaOld) := by
    apply Finset.sum_congr rfl
    intro k _
    exact hrowEq k
  calc
    _ = ‖∑ k, deterministicTubeRenewalThreeBlockRowL2
          (fun t i ↦ analyticSineCurve cNew aNew omegaNew betaNew t i)
          (fun t i ↦ analyticSineCurve cOld aOld omegaOld betaOld t i)
          (initializationOuterFeatureMatrix n r z k)
          (continuous_analyticSineCurveCoordinateFunction cNew aNew omegaNew betaNew)
          (continuous_analyticSineCurveCoordinateFunction cOld aOld omegaOld betaOld)‖ := by
      rw [hsum]
    _ ≤ _ := hrowBound

theorem
    norm_frozenHighCandidateSourceCross_le_of_uniformRenewal
    (target : RealTrigPolynomial) {n r d L M : ℕ} (hn : n ≠ 0)
    (hr : r ≠ 0) (expansion : ℝ)
    (B A W H step x : ℝ)
    (hstep : 0 < step) (hreach : 2 * (n : ℝ) ^ 5 ≤ step * L)
    (z : InitializationCoordinate n r → ℝ) (high : InitialAmplitudeEuclideanSpace n)
    (hgood : z ∈ initializationPostKickHilbertRenewalGoodEvent
      n r d L B A W H ((n : ℝ) ^ 5) ((n : ℝ) ^ 5) step x)
    (cNew cOld : EuclideanSpace ℝ (Fin r))
    (aNew aOld : Fin n → EuclideanSpace ℝ (Fin r))
    (omegaNew omegaOld betaNew betaOld : Fin n → ℝ)
    (hfreqNew : ∀ j, |omegaNew j| ≤ 1)
    (hfreqOld : ∀ j, |omegaOld j| ≤ 1)
    (hbudgetNew : ‖cNew‖ + analyticSineColumnFrobeniusNorm aNew ≤ (n : ℝ) ^ 4)
    (hbudgetOld : ‖cOld‖ + analyticSineColumnFrobeniusNorm aOld ≤ (n : ℝ) ^ 4)
    {c U : ℝ} (hc : 0 < c)
    (hprefactor : U / (6 * Real.sqrt (r : ℝ)) ≤ (n : ℝ) ^ 2)
    (hmargin : 5000 * Real.log n ≤ 36 * c ^ 2)
    (hlower : ∀ xy : deterministicTubeRenewalSourceSquare,
      c ≤ Real.sqrt (∑ i,
        (analyticSineCurve cNew aNew omegaNew betaNew xy.1.1 i -
          analyticSineCurve cOld aOld omegaOld betaOld xy.2.1 i) ^ 2) /
        Real.sqrt (r : ℝ))
    (hupper : ∀ xy : deterministicTubeRenewalSourceSquare,
      Real.sqrt (∑ i,
        (analyticSineCurve cNew aNew omegaNew betaNew xy.1.1 i -
          analyticSineCurve cOld aOld omegaOld betaOld xy.2.1 i) ^ 2) /
        Real.sqrt (r : ℝ) ≤ U)
    (hnewCurve : (fun t i ↦ analyticSineCurve cNew aNew omegaNew betaNew t i) =
      initializationPostFirstKickHiddenCurveContinuousMap target expansion
        (initializationPostFirstKickStrictFrozenHighSample
          (nonAmplitudeEnvironmentTuple n r z) high))
    (holdCurve : (fun t i ↦ analyticSineCurve cOld aOld omegaOld betaOld t i) =
      initializationInitialHiddenCurveContinuousMap
        (initializationPostFirstKickStrictFrozenHighSample
          (nonAmplitudeEnvironmentTuple n r z) high)) :
    ‖(initializationPostFirstKickStrictReferenceCandidateFeatureMap target
        (etaKick n r expansion) (nonAmplitudeEnvironmentTuple n r z) high).comp
      (sourceShiftedLegendreL2HilbertEuclideanCompression
        (nonAmplitudeEnvironmentTuple n r z) M).adjoint‖ ≤
      (hilbertBernsteinRadius
          ((n : ℝ) * (128 * (2 * Real.exp (7 / 4)))) 8 x +
        16 * (n : ℝ) * (r : ℝ) *
          (analyticSineAmbientGridApproximationError n r d aNew step +
            analyticSineAmbientGridApproximationError n r d aOld step) +
        3 * (n : ℝ) * Real.exp (-21 * Real.log n)) / (n : ℝ) := by
  let frozen := initializationPostFirstKickStrictFrozenHighSample
    (nonAmplitudeEnvironmentTuple n r z) high
  have hrowActual := norm_frozenHighCandidateRenewalRowSum_le target hn hr expansion
    B A W H step x hstep hreach z high hgood cNew cOld aNew aOld omegaNew omegaOld
    betaNew betaOld hfreqNew hfreqOld hbudgetNew hbudgetOld hc hprefactor hmargin
    hlower hupper hnewCurve holdCurve
  have hmap : initializationPostFirstKickStrictReferenceCandidateFeatureMap target
      (etaKick n r expansion) (nonAmplitudeEnvironmentTuple n r z) high =
      initializationPostFirstKickOutputFeatureEuclideanSynthesis target
        (etaKick n r expansion) frozen := by
    apply ContinuousLinearMap.ext
    intro xi
    rw [initializationPostFirstKickStrictReferenceCandidateFeatureMap_apply,
      initializationPostFirstKickOutputFeatureEuclideanSynthesis_apply]
    rfl
  have henv : nonAmplitudeEnvironmentTuple n r frozen =
      nonAmplitudeEnvironmentTuple n r z := by
    dsimp [frozen]
    exact nonAmplitudeEnvironmentTuple_postFirstKickStrictFrozenHighSample
      (nonAmplitudeEnvironmentTuple n r z) high
  have hcross := norm_initializationActualRenewalCrossOperator_compressed_le
    (M := M) target hn expansion frozen
  have hnR : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  calc
    ‖(initializationPostFirstKickStrictReferenceCandidateFeatureMap target
        (etaKick n r expansion) (nonAmplitudeEnvironmentTuple n r z) high).comp
      (sourceShiftedLegendreL2HilbertEuclideanCompression
        (nonAmplitudeEnvironmentTuple n r z) M).adjoint‖ ≤
        ‖∑ k, deterministicTubeRenewalThreeBlockRowL2
          (initializationPostFirstKickHiddenCurveContinuousMap target expansion frozen)
          (initializationInitialHiddenCurveContinuousMap frozen)
          (initializationOuterFeatureMatrix n r frozen k)
          (initializationPostFirstKickHiddenCurveContinuousMap target expansion
            frozen).continuous_toFun
          (initializationInitialHiddenCurveContinuousMap frozen).continuous_toFun‖ / (n : ℝ) := by
      simpa only [hmap, henv] using hcross
    _ ≤ _ := div_le_div_of_nonneg_right hrowActual hnR.le

/-- The literal frozen-high curves supply their own analytic representation,
unit frequencies, coefficient budgets and approximation bounds. Only the
old/new geometric separation remains an analytic hypothesis. -/
theorem eventually_norm_frozenHighCandidateSourceCross_le_fixedAmbientBudget
    (target : RealTrigPolynomial) (Dnet : ℕ) {R D lambda : ℝ}
    (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in Filter.atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let B := fullEntryGaussianTrainableThreshold n r q
      let W := fullEntryGaussianOuterThreshold n r q
      let expansion := (Real.log (n : ℝ)) ^ lambda
      ∀ (M : ℕ) (z : InitializationCoordinate n r → ℝ)
        (high : InitialAmplitudeEuclideanSpace n),
      ‖high‖ ≤ Real.sqrt (n : ℝ) →
      z ∈ initializationPostKickHilbertRenewalGoodEvent n r
        (deterministicTubeRenewalTaylorDegree Dnet n) (deterministicTubeRenewalGridParameter n)
        B B W B ((n : ℝ) ^ 5) ((n : ℝ) ^ 5) (deterministicTubeRenewalGridStep n)
        ((n : ℝ) ^ ((1 : ℝ) / 5) / 2) →
      let frozen := initializationPostFirstKickStrictFrozenHighSample
        (nonAmplitudeEnvironmentTuple n r z) high
      ∀ c U : ℝ, 0 < c → U / (6 * Real.sqrt (r : ℝ)) ≤ (n : ℝ) ^ 2 →
      5000 * Real.log n ≤ 36 * c ^ 2 →
      (∀ xy : deterministicTubeRenewalSourceSquare,
        c ≤ Real.sqrt (∑ i,
          (initializationPostFirstKickHiddenCurveContinuousMap target expansion frozen xy.1.1 i -
            initializationInitialHiddenCurveContinuousMap frozen xy.2.1 i) ^ 2) /
          Real.sqrt (r : ℝ)) →
      (∀ xy : deterministicTubeRenewalSourceSquare,
        Real.sqrt (∑ i,
          (initializationPostFirstKickHiddenCurveContinuousMap target expansion frozen xy.1.1 i -
            initializationInitialHiddenCurveContinuousMap frozen xy.2.1 i) ^ 2) /
          Real.sqrt (r : ℝ) ≤ U) →
      ‖(initializationPostFirstKickStrictReferenceCandidateFeatureMap target
          (etaKick n r expansion) (nonAmplitudeEnvironmentTuple n r z) high).comp
        (sourceShiftedLegendreL2HilbertEuclideanCompression
          (nonAmplitudeEnvironmentTuple n r z) M).adjoint‖ ≤
        (hilbertBernsteinRadius ((n : ℝ) * (128 * (2 * Real.exp (7 / 4)))) 8
            ((n : ℝ) ^ ((1 : ℝ) / 5) / 2) +
          32 * (n : ℝ) * (r : ℝ) * (1 / (n : ℝ) ^ 25) +
          3 * (n : ℝ) * Real.exp (-21 * Real.log n)) / (n : ℝ) := by
  have hnew := eventually_frozenHighPostKick_analyticSineCoefficientBudget
    target (lambda := lambda) hR hD
  have hold := eventually_frozenHighInitial_analyticSineCoefficientBudget target (R := R) hD
  have herror := eventually_analyticSineAmbientGridApproximationError_le_n25 Dnet R
  have hrank : ∀ᶠ n : ℕ in Filter.atTop, 0 < logarithmicHiddenRank R n :=
    (tendsto_logarithmicHiddenRank_atTop (by linarith : 0 < R)).eventually
      (Filter.eventually_gt_atTop 0)
  filter_upwards [hnew, hold, herror, hrank, Filter.eventually_ge_atTop (2 : ℕ)] with
    n hnew hold herror hrank hn
  dsimp only at hnew hold herror ⊢
  intro M z high hhigh hgood c U hc hprefactor hmargin hlower hupper
  let r := logarithmicHiddenRank R n
  let expansion := (Real.log (n : ℝ)) ^ lambda
  let frozen := initializationPostFirstKickStrictFrozenHighSample
    (nonAmplitudeEnvironmentTuple n r z) high
  let cNew := initializationPostFirstKickAnalyticCenter target expansion frozen
  let cOld := initializationInitialAnalyticCenter frozen
  let aNew := initializationPostFirstKickAnalyticColumn target expansion frozen
  let aOld := initializationInitialAnalyticColumn frozen
  let omega := initializationInitialAnalyticFrequency frozen
  let beta := initializationInitialAnalyticPhase frozen
  have hfreq : ∀ j, |omega j| ≤ 1 :=
    fullEntryEvent_initializationInitialAnalyticFrequency_abs_le_one _ _ _ _ z hgood.1
  have hnewCurve (t : ℝ) :
      (fun i ↦ analyticSineCurve cNew aNew omega beta t i) =
        initializationPostFirstKickHiddenCurveContinuousMap target expansion frozen t :=
    (initializationPostFirstKickHiddenCurveContinuousMap_eq_analyticSineCurve
      target expansion frozen t).symm
  have holdCurve (t : ℝ) :
      (fun i ↦ analyticSineCurve cOld aOld omega beta t i) =
        initializationInitialHiddenCurveContinuousMap frozen t :=
    (initializationInitialHiddenCurveContinuousMap_eq_analyticSineCurve frozen t).symm
  have hnewCoordinate (t : ℝ) (i : Fin r) :
      analyticSineCurve cNew aNew omega beta t i =
        initializationPostFirstKickHiddenCurveContinuousMap target expansion frozen t i :=
    congrFun (hnewCurve t) i
  have holdCoordinate (t : ℝ) (i : Fin r) :
      analyticSineCurve cOld aOld omega beta t i =
        initializationInitialHiddenCurveContinuousMap frozen t i :=
    congrFun (holdCurve t) i
  have hnewBudget := hnew z hgood.1 high hhigh
  have holdBudget := hold z hgood.1 high
  have hcross := norm_frozenHighCandidateSourceCross_le_of_uniformRenewal
    (M := M) target (by omega : n ≠ 0) (by omega : r ≠ 0) expansion _ _ _ _
    (deterministicTubeRenewalGridStep n) ((n : ℝ) ^ ((1 : ℝ) / 5) / 2)
    (deterministicTubeRenewalGridStep_schedule_bounds hn).1
    (deterministicTubeRenewalGridStep_schedule_bounds hn).2.1 z high hgood
    cNew cOld aNew aOld omega omega beta beta hfreq hfreq hnewBudget holdBudget
    hc hprefactor hmargin
    (by simpa only [hnewCoordinate, holdCoordinate] using hlower)
    (by simpa only [hnewCoordinate, holdCoordinate] using hupper)
    (by funext t; exact hnewCurve t) (by funext t; exact holdCurve t)
  have hnewError := herror cNew aNew hnewBudget
  have holdError := herror cOld aOld holdBudget
  have herrorTerm :
      16 * (n : ℝ) * (r : ℝ) *
        (analyticSineAmbientGridApproximationError n r
            (deterministicTubeRenewalTaylorDegree Dnet n) aNew (deterministicTubeRenewalGridStep n) +
          analyticSineAmbientGridApproximationError n r
            (deterministicTubeRenewalTaylorDegree Dnet n) aOld (deterministicTubeRenewalGridStep n)) ≤
        32 * (n : ℝ) * (r : ℝ) * (1 / (n : ℝ) ^ 25) := by
    calc
      _ ≤ 16 * (n : ℝ) * (r : ℝ) * ((1 / (n : ℝ) ^ 25) + (1 / (n : ℝ) ^ 25)) :=
        mul_le_mul_of_nonneg_left (add_le_add hnewError holdError) (by positivity)
      _ = _ := by ring
  exact hcross.trans (div_le_div_of_nonneg_right
    (add_le_add (add_le_add le_rfl herrorTerm) le_rfl) (Nat.cast_nonneg n))

#print axioms eventually_norm_frozenHighCandidateSourceCross_le_fixedAmbientBudget

/-- The existing coordinate score transport controls the complete point vector.
This comparison is shared by the lower and upper old/new geometry estimates. -/
theorem norm_postKickPoint_sub_frozenHighPoint_le_sourceBounds
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0)
    (tau expansion : ℝ) (z : InitializationCoordinate n r → ℝ) (x : ℝ)
    (residualBound highSourceBound complementSourceBound : ℝ)
    (hresidual : ‖initialResidualOffsetL2 (nonAmplitudeEnvironmentTuple n r z)
      target.eval target.continuous_eval‖ ≤ residualBound)
    (hhigh : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2‖ ≤
        highSourceBound)
    (hcomplement : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationActualStrictComplement (n := n) (r := r) M tau z)‖ ≤
        complementSourceBound) :
    let high := (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2
    let frozen := initializationPostFirstKickStrictFrozenHighSample
      (nonAmplitudeEnvironmentTuple n r z) high
    ‖hiddenCurvePointEuclideanVector (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
          (etaKick n r expansion)) x -
      hiddenCurvePointEuclideanVector (decodeInitialization frozen).1
        (initializationPostFirstKickStrictFrozenHighParameters target (etaKick n r expansion)
          (nonAmplitudeEnvironmentTuple n r z) high) x‖ ≤
      Real.sqrt (r : ℝ) * (Real.sqrt (r : ℝ) * |expansion| *
        (2 * complementSourceBound *
          (residualBound + 2 * highSourceBound + complementSourceBound))) := by
  let env := nonAmplitudeEnvironmentTuple n r z
  let high := (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2
  let frozen := initializationPostFirstKickStrictFrozenHighSample env high
  let actualPost := simultaneousStep (decodeInitialization z).2
    (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
    (etaKick n r expansion)
  let frozenPost := initializationPostFirstKickStrictFrozenHighParameters target
    (etaKick n r expansion) env high
  let actualPoint := hiddenCurvePointEuclideanVector (decodeInitialization z).1 actualPost
  let frozenPoint := hiddenCurvePointEuclideanVector (decodeInitialization frozen).1 frozenPost
  let sourceError := Real.sqrt (r : ℝ) * |expansion| *
    (2 * complementSourceBound *
      (residualBound + 2 * highSourceBound + complementSourceBound))
  have hsourceErrorNonneg : 0 ≤ sourceError := by
    have hD : 0 ≤ residualBound := (norm_nonneg _).trans hresidual
    have hH : 0 ≤ highSourceBound := (norm_nonneg _).trans hhigh
    have hE : 0 ≤ complementSourceBound := (norm_nonneg _).trans hcomplement
    dsimp [sourceError]
    positivity
  have hcoordinate (x : ℝ) (i : Fin r) :
      |actualPoint x i - frozenPoint x i| ≤ sourceError := by
    have h := abs_hiddenCoordinate_etaKick_sub_postFirstKickStrictFrozenHigh_le_of_sourceL2_bounds
      target hn tau expansion z x i residualBound highSourceBound complementSourceBound
      hresidual (by simpa only [env, high] using hhigh)
      (by simpa only [env] using hcomplement)
    simpa only [actualPoint, frozenPoint, actualPost, frozenPost, frozen, env, high,
      hiddenCurvePointEuclideanVector,
      initializationPostFirstKickStrictFrozenHighParameters, sourceError] using h
  have hpointError (x : ℝ) :
      ‖actualPoint x - frozenPoint x‖ ≤ Real.sqrt (r : ℝ) * sourceError := by
    rw [EuclideanSpace.norm_eq]
    have henergy :
        (∑ i : Fin r, (actualPoint x i - frozenPoint x i) ^ 2) ≤
          (r : ℝ) * sourceError ^ 2 := by
      calc
        _ ≤ ∑ _i : Fin r, sourceError ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          simpa only [sq_abs] using
            (sq_le_sq₀ (abs_nonneg _) hsourceErrorNonneg).2 (hcoordinate x i)
        _ = (r : ℝ) * sourceError ^ 2 := by simp
    simp only [Real.norm_eq_abs]
    have hsqrt := Real.sqrt_le_sqrt henergy
    have hright : Real.sqrt ((r : ℝ) * sourceError ^ 2) =
        Real.sqrt (r : ℝ) * sourceError := by
      rw [Real.sqrt_mul (Nat.cast_nonneg r), Real.sqrt_sq_eq_abs,
        abs_of_nonneg hsourceErrorNonneg]
    calc
      Real.sqrt (∑ i : Fin r, |actualPoint x i - frozenPoint x i| ^ 2) ≤
          Real.sqrt ((r : ℝ) * sourceError ^ 2) := by
            simpa only [sq_abs] using hsqrt
      _ = Real.sqrt (r : ℝ) * sourceError := hright
  exact hpointError x

/-- The actual point-score margin survives strict-high freezing whenever the
discarded-source contribution is at most one quarter of the shell scale.

The conclusion is uniform in both source points, matching the cross-point
lower-separation hypothesis in `norm_frozenHighCandidateSourceCross_le_of_uniformRenewal`.
The high and complementary source radii, rather than coefficient-space
norms, are the quantities used by the exact score-transport estimate. -/
theorem initializationPostKickStrictFrozenHigh_oldNewSeparation_shellScale
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0) (hr : r ≠ 0)
    (z : InitializationCoordinate n r → ℝ)
    (tau expansion q Lambda s residualBound highSourceBound complementSourceBound : ℝ)
    (hq : 0 ≤ q)
    (hpointScore : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      initialHiddenKickPointScoreEnergyAtLeast
        (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x q)
    (hs : 2 ≤ s) (hLambda : 8 * s ^ 2 ≤ Lambda)
    (hkick : Lambda / s ≤
      Real.sqrt ((r : ℝ) * expansion ^ 2 * q) / Real.sqrt (r : ℝ))
    (hinitial : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      ‖hiddenCurvePointEuclideanVector (decodeInitialization z).1
        (decodeInitialization z).2 y‖ / Real.sqrt (r : ℝ) ≤ s)
    (hresidual : ‖initialResidualOffsetL2 (nonAmplitudeEnvironmentTuple n r z)
      target.eval target.continuous_eval‖ ≤ residualBound)
    (hhigh : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2‖ ≤
        highSourceBound)
    (hcomplement : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationActualStrictComplement (n := n) (r := r) M tau z)‖ ≤
        complementSourceBound)
    (hprojectionError : Real.sqrt (r : ℝ) * |expansion| *
      (2 * complementSourceBound *
        (residualBound + 2 * highSourceBound + complementSourceBound)) ≤
      Lambda / (4 * s ^ 2)) :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      Lambda / (4 * s ^ 2) ≤
        ‖hiddenCurvePointEuclideanVector
            (decodeInitialization
              (initializationPostFirstKickStrictFrozenHighSample
                (nonAmplitudeEnvironmentTuple n r z)
                (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2)).1
              (initializationPostFirstKickStrictFrozenHighParameters target
              (etaKick n r expansion) (nonAmplitudeEnvironmentTuple n r z)
              (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2) x -
          hiddenCurvePointEuclideanVector
            (decodeInitialization
              (initializationPostFirstKickStrictFrozenHighSample
                (nonAmplitudeEnvironmentTuple n r z)
                (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2)).1
            (decodeInitialization
              (initializationPostFirstKickStrictFrozenHighSample
                (nonAmplitudeEnvironmentTuple n r z)
                (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2)).2 y‖ /
          Real.sqrt (r : ℝ) := by
  let env := nonAmplitudeEnvironmentTuple n r z
  let high := (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2
  let frozen := initializationPostFirstKickStrictFrozenHighSample env high
  let actualPost := simultaneousStep (decodeInitialization z).2
    (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
    (etaKick n r expansion)
  let frozenPost := initializationPostFirstKickStrictFrozenHighParameters target
    (etaKick n r expansion) env high
  let actualPoint := hiddenCurvePointEuclideanVector (decodeInitialization z).1 actualPost
  let frozenPoint := hiddenCurvePointEuclideanVector (decodeInitialization frozen).1 frozenPost
  let actualOld := hiddenCurvePointEuclideanVector (decodeInitialization z).1
    (decodeInitialization z).2
  let frozenOld := hiddenCurvePointEuclideanVector (decodeInitialization frozen).1
    (decodeInitialization frozen).2
  let sourceError := Real.sqrt (r : ℝ) * |expansion| *
    (2 * complementSourceBound *
      (residualBound + 2 * highSourceBound + complementSourceBound))
  have holdEq (y : ℝ) : frozenOld y = actualOld y := by
    ext i
    exact hiddenCoordinate_decoded_eq_postFirstKickStrictFrozenHighSample z high i y
  have hpointError (x : ℝ) :
      ‖actualPoint x - frozenPoint x‖ ≤ Real.sqrt (r : ℝ) * sourceError :=
    norm_postKickPoint_sub_frozenHighPoint_le_sourceBounds target hn tau expansion z x
      residualBound highSourceBound complementSourceBound hresidual hhigh hcomplement
  have hseparation :=
    initializationPostKickPointScore_oldNewSeparation_shellScale_of_initialBound
      target z hn hr expansion q Lambda s hq hpointScore hs hLambda hkick hinitial
  have hrroot : 0 < Real.sqrt (r : ℝ) := by
    exact Real.sqrt_pos.2 (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr))
  intro x hx y hy
  have htriangle :
      ‖actualPoint x - actualOld y‖ ≤
        ‖actualPoint x - frozenPoint x‖ + ‖frozenPoint x - actualOld y‖ := by
    have hdecomp : actualPoint x - actualOld y =
        (actualPoint x - frozenPoint x) + (frozenPoint x - actualOld y) := by
      abel
    rw [hdecomp]
    exact norm_add_le _ _
  have htriangle' :
      ‖actualPoint x - actualOld y‖ / Real.sqrt (r : ℝ) ≤
        sourceError + ‖frozenPoint x - actualOld y‖ / Real.sqrt (r : ℝ) := by
    calc
      _ ≤ (‖actualPoint x - frozenPoint x‖ +
          ‖frozenPoint x - actualOld y‖) / Real.sqrt (r : ℝ) :=
        div_le_div_of_nonneg_right htriangle (le_of_lt hrroot)
      _ = ‖actualPoint x - frozenPoint x‖ / Real.sqrt (r : ℝ) +
          ‖frozenPoint x - actualOld y‖ / Real.sqrt (r : ℝ) := by ring
      _ ≤ sourceError + ‖frozenPoint x - actualOld y‖ / Real.sqrt (r : ℝ) := by
        gcongr
        exact (div_le_iff₀ hrroot).2 (by simpa only [mul_comm] using hpointError x)
  have hseparation' := hseparation x hx y hy
  change Lambda / (4 * s ^ 2) ≤
    ‖frozenPoint x - frozenOld y‖ / Real.sqrt (r : ℝ)
  rw [holdEq y]
  change Lambda / (2 * s ^ 2) ≤
    ‖actualPoint x - actualOld y‖ / Real.sqrt (r : ℝ) at hseparation'
  change sourceError ≤ Lambda / (4 * s ^ 2) at hprojectionError
  have hhalf : Lambda / (2 * s ^ 2) = 2 * (Lambda / (4 * s ^ 2)) := by ring
  linarith

#print axioms initializationPostKickStrictFrozenHigh_oldNewSeparation_shellScale

/-- On the canonical source schedule, freezing preserves the quarter-shell
lower separation without an additional projection-error hypothesis. -/
theorem eventually_frozenHigh_oldNewSeparation_of_pointScore_and_sourceBounds
    (target : RealTrigPolynomial) (lambda : ℝ) {R D : ℝ}
    (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in Filter.atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let B := fullEntryGaussianTrainableThreshold n r q
      let W := fullEntryGaussianOuterThreshold n r q
      let M := generalDeltaStrictTailDegree n r (q / 4) 1 (1 / (n : ℝ) ^ 20)
      let tau := renewalScalePositiveStrictCutoff n r M
      let H := initializationStrictHighFiniteRankGaussianSourceRadius r M W (q / 4)
      let C := (n : ℝ) ^ (-(1 : ℝ) / 10)
      let expansion := (Real.log (n : ℝ)) ^ lambda
      ∀ z ∈ fullEntryEvent n r B B W B, ∀ qScore Lambda s : ℝ,
        0 ≤ qScore →
        (∀ x ∈ Set.Icc (-1 : ℝ) 1,
          initialHiddenKickPointScoreEnergyAtLeast (nonAmplitudeEnvironmentTuple n r z)
            target.eval (initializationOutputAmplitudeVector n r z)
            (decodeInitialization z).1 x qScore) →
        2 ≤ s → 8 * s ^ 2 ≤ Lambda →
        Lambda / s ≤ Real.sqrt ((r : ℝ) * expansion ^ 2 * qScore) /
          Real.sqrt (r : ℝ) →
        (∀ y ∈ Set.Icc (-1 : ℝ) 1,
          ‖hiddenCurvePointEuclideanVector (decodeInitialization z).1
            (decodeInitialization z).2 y‖ / Real.sqrt (r : ℝ) ≤ s) →
        ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
          (nonAmplitudeEnvironmentTuple n r z)
          (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2‖ ≤ H →
        ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
          (nonAmplitudeEnvironmentTuple n r z)
          (initializationActualStrictComplement (n := n) (r := r) M tau z)‖ ≤ C →
        let high := (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2
        let frozen := initializationPostFirstKickStrictFrozenHighSample
          (nonAmplitudeEnvironmentTuple n r z) high
        ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
          Lambda / (4 * s ^ 2) ≤
            ‖hiddenCurvePointEuclideanVector (decodeInitialization frozen).1
                (initializationPostFirstKickStrictFrozenHighParameters target
                  (etaKick n r expansion) (nonAmplitudeEnvironmentTuple n r z) high) x -
              hiddenCurvePointEuclideanVector (decodeInitialization frozen).1
                (decodeInitialization frozen).2 y‖ / Real.sqrt (r : ℝ) := by
  have herror := eventually_strictReferenceNormalizedPointError_le_two target lambda hR hD
  have hrank := (tendsto_logarithmicHiddenRank_atTop
    (by linarith : 0 < R)).eventually (Filter.eventually_ge_atTop 1)
  filter_upwards [herror, hrank, Filter.eventually_ge_atTop 2] with n herror hrank hn
  dsimp only at herror ⊢
  intro z hentry qScore Lambda s hqScore hscore hs hLambda hkick hinitial hhigh hcomplement
  have hquarter : 2 ≤ Lambda / (4 * s ^ 2) := by
    apply (le_div_iff₀ (by positivity : 0 < 4 * s ^ 2)).2
    nlinarith
  exact initializationPostKickStrictFrozenHigh_oldNewSeparation_shellScale
    target (by omega) (by omega) z _ _ qScore Lambda s _ _ _
    hqScore hscore hs hLambda hkick hinitial
    (target.norm_initialResidualOffsetL2_le_fullEntry _ _ _ _ z hentry)
    hhigh hcomplement (herror.trans hquarter)

#print axioms eventually_frozenHigh_oldNewSeparation_of_pointScore_and_sourceBounds

/-- The same source error transports the exact point-score upper envelope
to every cross-point distance of the literal frozen-high curves. -/
theorem frozenHigh_oldNewDistance_upper_of_pointScore_and_sourceBounds
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0) (hr : r ≠ 0)
    (tau expansion : ℝ) (z : InitializationCoordinate n r → ℝ)
    (s scoreUpper residualBound highSourceBound complementSourceBound : ℝ)
    (hinitial : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      ‖hiddenCurvePointEuclideanVector (decodeInitialization z).1
        (decodeInitialization z).2 y‖ / Real.sqrt (r : ℝ) ≤ s)
    (hscore : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      ‖initialHiddenKickPointScoreEuclideanVector (nonAmplitudeEnvironmentTuple n r z)
        target.eval (initializationOutputAmplitudeVector n r z)
        (decodeInitialization z).1 x‖ ≤ scoreUpper)
    (hresidual : ‖initialResidualOffsetL2 (nonAmplitudeEnvironmentTuple n r z)
      target.eval target.continuous_eval‖ ≤ residualBound)
    (hhigh : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2‖ ≤
        highSourceBound)
    (hcomplement : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationActualStrictComplement (n := n) (r := r) M tau z)‖ ≤
        complementSourceBound) :
    let high := (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2
    let frozen := initializationPostFirstKickStrictFrozenHighSample
      (nonAmplitudeEnvironmentTuple n r z) high
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      ‖hiddenCurvePointEuclideanVector (decodeInitialization frozen).1
          (initializationPostFirstKickStrictFrozenHighParameters target (etaKick n r expansion)
            (nonAmplitudeEnvironmentTuple n r z) high) x -
        hiddenCurvePointEuclideanVector (decodeInitialization frozen).1
          (decodeInitialization frozen).2 y‖ / Real.sqrt (r : ℝ) ≤
      2 * s + |expansion| * scoreUpper +
        Real.sqrt (r : ℝ) * |expansion| *
          (2 * complementSourceBound *
            (residualBound + 2 * highSourceBound + complementSourceBound)) := by
  let high := (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2
  let frozen := initializationPostFirstKickStrictFrozenHighSample
    (nonAmplitudeEnvironmentTuple n r z) high
  let old := hiddenCurvePointEuclideanVector (decodeInitialization z).1
    (decodeInitialization z).2
  let actual := hiddenCurvePointEuclideanVector (decodeInitialization z).1
    (simultaneousStep (decodeInitialization z).2
      (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
      (etaKick n r expansion))
  let candidate := hiddenCurvePointEuclideanVector (decodeInitialization frozen).1
    (initializationPostFirstKickStrictFrozenHighParameters target (etaKick n r expansion)
      (nonAmplitudeEnvironmentTuple n r z) high)
  have hold (y : ℝ) : hiddenCurvePointEuclideanVector (decodeInitialization frozen).1
      (decodeInitialization frozen).2 y = old y := by
    ext i
    exact hiddenCoordinate_decoded_eq_postFirstKickStrictFrozenHighSample z high i y
  have hrroot : 0 < Real.sqrt (r : ℝ) :=
    Real.sqrt_pos.2 (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr))
  dsimp only
  intro x hx y hy
  have herror := norm_postKickPoint_sub_frozenHighPoint_le_sourceBounds
    target hn tau expansion z x residualBound highSourceBound complementSourceBound
    hresidual hhigh hcomplement
  have hactual := initializationPostKickPointScore_oldNewDistance_upper_of_initialBound
    target hn hr z expansion s scoreUpper hinitial hscore x hx y hy
  change ‖actual x - candidate x‖ ≤ _ at herror
  change ‖actual x - old y‖ / Real.sqrt (r : ℝ) ≤ _ at hactual
  change ‖candidate x - hiddenCurvePointEuclideanVector (decodeInitialization frozen).1
    (decodeInitialization frozen).2 y‖ / Real.sqrt (r : ℝ) ≤ _
  rw [hold y]
  have htriangle : ‖candidate x - old y‖ ≤
      ‖actual x - old y‖ + ‖actual x - candidate x‖ := by
    calc
      _ = ‖(actual x - old y) + (candidate x - actual x)‖ := by congr 1; abel
      _ ≤ ‖actual x - old y‖ + ‖candidate x - actual x‖ := norm_add_le _ _
      _ = _ := by rw [norm_sub_rev (candidate x) (actual x)]
  have hnormalized := div_le_div_of_nonneg_right htriangle hrroot.le
  rw [add_div] at hnormalized
  have herror' : ‖actual x - candidate x‖ / Real.sqrt (r : ℝ) ≤
      Real.sqrt (r : ℝ) * |expansion| *
        (2 * complementSourceBound *
          (residualBound + 2 * highSourceBound + complementSourceBound)) :=
    (div_le_iff₀ hrroot).2 (by simpa only [mul_comm] using herror)
  exact hnormalized.trans (add_le_add hactual herror')

#print axioms norm_postKickPoint_sub_frozenHighPoint_le_sourceBounds
#print axioms frozenHigh_oldNewDistance_upper_of_pointScore_and_sourceBounds

/-- The scheduled H10 event and canonical source radii give the literal
frozen-high upper geometry without an external point-score or error cap. -/
theorem eventually_frozenHigh_oldNewDistance_upper_of_H10_and_sourceBounds
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1)
    (lambda K : ℝ) {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in Filter.atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let B := fullEntryGaussianTrainableThreshold n r q
      let W := fullEntryGaussianOuterThreshold n r q
      let M := generalDeltaStrictTailDegree n r (q / 4) 1 (1 / (n : ℝ) ^ 20)
      let tau := renewalScalePositiveStrictCutoff n r M
      let H := initializationStrictHighFiniteRankGaussianSourceRadius r M W (q / 4)
      let C := (n : ℝ) ^ (-(1 : ℝ) / 10)
      let expansion := (Real.log (n : ℝ)) ^ lambda
      let threshold := initializationOuterWeightProjectedEnergyNetThreshold n r
        ((n : ℝ) ^ (-(D + 5)))
      ∀ z ∈ fullEntryEvent n r B B W B, ∀ s : ℝ,
        (∀ y ∈ Set.Icc (-1 : ℝ) 1,
          ‖hiddenCurvePointEuclideanVector (decodeInitialization z).1
            (decodeInitialization z).2 y‖ / Real.sqrt (r : ℝ) ≤ s) →
        ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
          (nonAmplitudeEnvironmentTuple n r z)
          (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2‖ ≤ H →
        ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
          (nonAmplitudeEnvironmentTuple n r z)
          (initializationActualStrictComplement (n := n) (r := r) M tau z)‖ ≤ C →
        z ∉ exactKickPointH10ScheduledChordFailureEvent n r threshold K target →
        let high := (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2
        let frozen := initializationPostFirstKickStrictFrozenHighSample
          (nonAmplitudeEnvironmentTuple n r z) high
        ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
          ‖hiddenCurvePointEuclideanVector (decodeInitialization frozen).1
              (initializationPostFirstKickStrictFrozenHighParameters target
                (etaKick n r expansion) (nonAmplitudeEnvironmentTuple n r z) high) x -
            hiddenCurvePointEuclideanVector (decodeInitialization frozen).1
              (decodeInitialization frozen).2 y‖ / Real.sqrt (r : ℝ) ≤
          2 * s + |expansion| * (3 * (Real.log (n : ℝ)) ^ K) + 2 := by
  have herror := eventually_strictReferenceNormalizedPointError_le_two target lambda hR hD
  have hthreshold := eventually_projectedRowNet_threshold_le_half_div_power_failure
    R (D + 5) (by linarith) (by linarith)
  have hrank := (tendsto_logarithmicHiddenRank_atTop
    (by linarith : 0 < R)).eventually (Filter.eventually_ge_atTop 25)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (Filter.eventually_gt_atTop 1)
  filter_upwards [herror, hthreshold, hrank, hlog, Filter.eventually_ge_atTop 2] with
    n herror hthreshold hrank hlog hn
  dsimp only at herror hthreshold ⊢
  intro z hentry s hinitial hhigh hcomplement hH10
  have hscore := exactKickPointH10Scheduled_pointScore_norm_le_of_not_mem_failureEvent
    (by omega : 0 < n) hrank _ K hthreshold hlog target htarget z hH10
  have hupper := frozenHigh_oldNewDistance_upper_of_pointScore_and_sourceBounds
    target (by omega) (by omega) _ ((Real.log (n : ℝ)) ^ lambda)
    z s (3 * (Real.log (n : ℝ)) ^ K) _ _ _
    hinitial hscore (target.norm_initialResidualOffsetL2_le_fullEntry _ _ _ _ z hentry)
    hhigh hcomplement
  intro x hx y hy
  exact (hupper x hx y hy).trans (add_le_add le_rfl herror)

#print axioms eventually_frozenHigh_oldNewDistance_upper_of_H10_and_sourceBounds

end

end MMNNTrain
