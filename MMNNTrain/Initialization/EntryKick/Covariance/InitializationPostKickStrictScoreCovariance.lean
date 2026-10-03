import MMNNTrain.Initialization.EntryKick.Fields.InitializationFirstKickScoreComplementDifference
import MMNNTrain.Initialization.EntryKick.Covariance.InitializationPostKickStrictCovarianceReduction

/-!
The literal strict-high covariance comparison at the first-kick rate.

The point-score complement estimate and the deterministic covariance
perturbation estimate are composed here.  Consequently a shellwise bound on
the source high/complement fields, the residual offset, and outer row norms
directly gives the required actual-versus-frozen-high operator comparison.
-/

namespace MMNNTrain

noncomputable section

/-- At `etaKick`, source-field high/complement bounds and an outer-row
`ell¹` bound give an explicit comparison between the actual post-kick output
covariance and the literal strict-high frozen covariance. -/
theorem initializationPostKickCovariance_etaKick_sub_frozenHigh_le_of_sourceL2_bounds
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0)
    (tau expansion : ℝ) (z : InitializationCoordinate n r → ℝ)
    (D H E L : ℝ)
    (hD : ‖initialResidualOffsetL2 (nonAmplitudeEnvironmentTuple n r z) target.eval
      target.continuous_eval‖ ≤ D)
    (hH : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2‖ ≤ H)
    (hE : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationActualStrictComplement (n := n) (r := r) M tau z)‖ ≤ E)
    (hL : 0 ≤ L)
    (hrow : ∀ k : Fin n, ∑ i, |(decodeInitialization z).1.outerWeight k i| ≤ L) :
    ‖initializationPostFirstKickOutputFeatureCovariance target (etaKick n r expansion) z -
        initializationPostFirstKickStrictFrozenHighOutputFeatureCovariance target
          (etaKick n r expansion) (nonAmplitudeEnvironmentTuple n r z)
          (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2‖ ≤
      2 * (L *
        (Real.sqrt (r : ℝ) * |expansion| * (2 * E * (D + 2 * H + E)))) := by
  let high := (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2
  let hiddenError : ℝ :=
    Real.sqrt (r : ℝ) * |expansion| * (2 * E * (D + 2 * H + E))
  have hD0 : 0 ≤ D := (norm_nonneg _).trans hD
  have hH0 : 0 ≤ H := (norm_nonneg _).trans hH
  have hE0 : 0 ≤ E := (norm_nonneg _).trans hE
  have hsum0 : 0 ≤ D + 2 * H + E := by positivity
  have hhiddenError : 0 ≤ hiddenError := by
    dsimp only [hiddenError]
    positivity
  apply initializationPostKickCovariance_sub_frozenHigh_le_of_uniform_hiddenDifference
    target hn (etaKick n r expansion) z high L hiddenError hhiddenError hrow
  intro i x
  dsimp only [high, hiddenError]
  simpa only [initializationPostFirstKickStrictFrozenHighParameters] using
    (abs_hiddenCoordinate_etaKick_sub_postFirstKickStrictFrozenHigh_le_of_sourceL2_bounds
      target hn tau expansion z x i D H E hD hH hE)

end

end MMNNTrain
