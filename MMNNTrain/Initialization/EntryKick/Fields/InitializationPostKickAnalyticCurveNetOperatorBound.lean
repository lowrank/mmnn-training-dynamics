import MMNNTrain.Initialization.EntryKick.Fields.InitializationPostKickAnalyticCurveNetGoodEvent
import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianFixedCurveKernelLocalizedInterpolation
import MMNNTrain.Initialization.EntryKick.Fields.InitializationPostKickDeterministicAnalyticCurveGridCover
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickEmpiricalPopulationKernelOperatorBound
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickOuterRowL1Bound

/-!
# Adaptive post-kick covariance from the analytic curve net

The deterministic Taylor grid is fixed before initialization.  On the
measurable analytic-net good event, full entry puts the sample-adaptive hidden
curve inside that grid cover, and finite-grid Hoeffding control therefore
upgrades to a literal empirical/population covariance operator bound.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- Uniform coordinate envelope for every Taylor-grid centre. -/
def postKickAnalyticCurveGridEnvelope
    (_r d L : ℕ) (R step : ℝ) : ℝ :=
  (∑ k ∈ Finset.range (d + 1), (2 : ℝ) ^ k / k.factorial) *
    (R + step * L)

/-- Uniform source Lipschitz constant for every Taylor-grid centre. -/
def postKickAnalyticCurveGridLipschitz
    (_r d L : ℕ) (R step : ℝ) : ℝ :=
  (∑ k ∈ Finset.range (d + 1),
    (k : ℝ) * (2 : ℝ) ^ (k - 1) / k.factorial) *
      (R + step * L)

/-- Deterministic full-entry approximation radius for the literal post-kick
curve.  The Frobenius norm has already been replaced by its entry bound. -/
def postKickAnalyticCurveGridApproximationError
    (n r d : ℕ) (P step : ℝ) : ℝ :=
  (Real.sqrt (n : ℝ) *
      Real.sqrt ((n : ℝ) * (r : ℝ) * P ^ 2)) *
        2 ^ (d + 1) / d.factorial +
    (∑ k ∈ Finset.range (d + 1), (2 : ℝ) ^ k / k.factorial) *
      (Real.sqrt r * (Real.sqrt (r * (d + 1) : ℕ) * step))

/-- A common coordinate envelope for the literal curve and every grid
centre. -/
def postKickAnalyticCurveCommonEnvelope
    (n r d L : ℕ) (P R step : ℝ) : ℝ :=
  max (((n : ℝ) + 1) * P)
    (postKickAnalyticCurveGridEnvelope r d L R step)

/-- The measurable analytic-net good event gives the empirical/population
operator comparison at the sample-adaptive post-kick curve. -/
theorem norm_initializationPostFirstKickOutputFeatureCovariance_sub_population_le_of_analyticCurveNet
    {n r d L N : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N)
    {B A W H step epsilon : ℝ}
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hstep : 0 < step) (hepsilon : 0 ≤ epsilon)
    (target : RealTrigPolynomial) (expansion : ℝ)
    (hreach :
      2 * initializationPostFirstKickAnalyticTaylorCoefficientRadius
        n r B A W H target expansion ≤ step * L)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostKickAnalyticCurveNetGoodEvent
      n r d L N B A W H
        (initializationPostFirstKickAnalyticTaylorCoefficientRadius
          n r B A W H target expansion) step epsilon) :
    ‖initializationPostFirstKickOutputFeatureCovariance target
        (etaKick n r expansion) z -
      postKickPopulationGaussianCovarianceOperator hr
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)‖ ≤
      epsilon +
        ((r : ℝ) * W +
          postKickAnalyticCurveCommonEnvelope n r d L
            (postFirstKickHiddenWeightCoordinateUpper
              n r B A W H target expansion)
            (initializationPostFirstKickAnalyticTaylorCoefficientRadius
              n r B A W H target expansion) step / 3) *
        (2 * postKickAnalyticCurveGridApproximationError n r d
            (postFirstKickHiddenWeightCoordinateUpper
              n r B A W H target expansion) step +
          postKickAnalyticCurveGridLipschitz r d L
            (initializationPostFirstKickAnalyticTaylorCoefficientRadius
              n r B A W H target expansion) step * (4 / N)) := by
  let P := postFirstKickHiddenWeightCoordinateUpper
    n r B A W H target expansion
  let R := initializationPostFirstKickAnalyticTaylorCoefficientRadius
    n r B A W H target expansion
  let net := postKickAnalyticTaylorCoefficientGrid r d L R step
  let delta := postKickAnalyticCurveGridApproximationError n r d P step
  let E := postKickAnalyticCurveGridEnvelope r d L R step
  let K := postKickAnalyticCurveGridLipschitz r d L R step
  let C := postKickAnalyticCurveCommonEnvelope n r d L P R step
  let Theta : ℝ → Fin r → ℝ := fun x i ↦
    initializationPostFirstKickHiddenCurveContinuousMap target expansion z x i
  let admissible : Set (ℝ → Fin r → ℝ) := {Theta}
  have hz' := mem_initializationPostKickAnalyticCurveNetGoodEvent hz
  have hP : 0 ≤ P := by
    exact postFirstKickHiddenWeightCoordinateUpper_nonneg
      n r B A W H target expansion hB hA hW hH
  have hR : 0 ≤ R := by
    dsimp only [R, initializationPostFirstKickAnalyticTaylorCoefficientRadius]
    exact (show 0 ≤ ((n : ℝ) + 1) * P by positivity).trans
      (le_max_left _ _)
  have hE : 0 ≤ E := by
    dsimp only [E, postKickAnalyticCurveGridEnvelope]
    positivity
  have hK : 0 ≤ K := by
    dsimp only [K, postKickAnalyticCurveGridLipschitz]
    positivity
  have hdelta : 0 ≤ delta := by
    dsimp only [delta, postKickAnalyticCurveGridApproximationError]
    positivity
  have hC : 0 ≤ C := by
    dsimp only [C, postKickAnalyticCurveCommonEnvelope]
    exact (show 0 ≤ ((n : ℝ) + 1) * P by positivity).trans
      (le_max_left _ _)
  have hrow : postKickFixedCurveRowL1Bound
      (initializationOuterFeatureMatrix n r z) ((r : ℝ) * W) := by
    apply basicEntryEvent_initializationOuterFeatureMatrix_rowL1Bound
    exact (fullEntryEvent_mem_basicEntryUniformSupportEvent B A W H z hz'.1).1
  have hbound : ∀ Psi ∈ admissible, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ j,
      |Psi t j| ≤ C := by
    intro Psi hPsi t ht j
    have hPsiEq : Psi = Theta := Set.mem_singleton_iff.mp hPsi
    subst Psi
    exact (fullEntryEvent_initializationPostFirstKickHiddenCurve_apply_abs_le
      B A W H hB hA hW hH z hz'.1 target expansion t j).trans
        (le_max_left _ _)
  have hnetBound : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ j,
      |net i t j| ≤ C := by
    intro i t ht j
    exact (abs_analyticTaylorCoefficientGridCurve_apply_le
      r d L hR hstep.le i ht j).trans (le_max_right _ _)
  have hnetLip : ∀ i, ∀ s ∈ Icc (-1 : ℝ) 1,
      ∀ t ∈ Icc (-1 : ℝ) 1, ∀ j,
      |net i s j - net i t j| ≤ K * |s - t| := by
    intro i s hs t ht j
    exact abs_analyticTaylorCoefficientGridCurve_sub_le
      r d L hR hstep.le i hs ht j
  have hcover : ∀ Psi ∈ admissible, ∃ i,
      ∀ t ∈ Icc (-1 : ℝ) 1, ∀ j, |Psi t j - net i t j| ≤ delta := by
    intro Psi hPsi
    have hPsiEq : Psi = Theta := Set.mem_singleton_iff.mp hPsi
    subst Psi
    obtain ⟨i, hi⟩ :=
      fullEntryEvent_exists_analyticTaylorCoefficientGridCurve_close
        d L B A W H hB hA hW hH z hz'.1 target expansion hstep hreach
    refine ⟨i, ?_⟩
    intro t ht j
    refine (hi t ht j).trans ?_
    dsimp only [delta, postKickAnalyticCurveGridApproximationError]
    gcongr
    exact fullEntryEvent_initializationPostFirstKickAnalyticColumn_frobenius_le
      B A W H hB hA hW hH z hz'.1 target expansion
  have hgrid : ∀ i, ∀ q ∈ compactifiedChordEndpointGrid N,
      |postKickFixedCurveCovarianceKernelDeviation (net i)
          (initializationOuterFeatureMatrix n r z) q.1 q.2| ≤ epsilon := by
    intro i q hq
    apply le_of_not_gt
    intro hbad
    apply hz'.2
    exact Set.mem_iUnion.2 ⟨(i, ⟨q, hq⟩), hbad⟩
  have hkernel : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
      |postKickFixedCurveCovarianceKernelDeviation Theta
          (initializationOuterFeatureMatrix n r z) x y| ≤
        epsilon + ((r : ℝ) * W + C / 3) *
          (2 * delta + K * (4 / N)) := by
    intro x hx y hy
    exact abs_postKickFixedCurveCovarianceKernelDeviation_le_of_curveNet_grid_localized
      hn hr hN net admissible (initializationOuterFeatureMatrix n r z)
        hrow hC hK hdelta hbound hnetBound hnetLip hcover hgrid
        (Set.mem_singleton Theta) hx hy
  apply norm_initializationPostFirstKickOutputFeatureCovariance_sub_population_le_on_sourceIcc
    hn hr target expansion z
  · positivity
  · intro x hx y hy
    exact hkernel x hx y hy

end

end MMNNTrain
