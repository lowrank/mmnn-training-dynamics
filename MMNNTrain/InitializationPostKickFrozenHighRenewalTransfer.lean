import MMNNTrain.InitializationPostKickStrictFrozenHighFixed
import MMNNTrain.InitializationActualRenewalCrossOperatorBound
import MMNNTrain.InitializationActualStrictHighMixedOperatorBridge
import MMNNTrain.Paper.DeterministicTubeRenewalHilbertGrid
import MMNNTrain.Paper.DeterministicTubeRenewalHilbertAnalyticClass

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

end

end MMNNTrain
