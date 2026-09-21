import MMNNTrain.InitializationDirectTaylorH10StrictComplementFiberMarkovTail
import MMNNTrain.InitializationFirstKickScoreComplementDifference
import MMNNTrain.InitializationPostKickStrictCovarianceReduction

/-!
The actual-versus-frozen covariance comparison for the native direct-Taylor
strict split.  It reuses the generic nonlinear four-term score bridge, so the
direct-Taylor complement tail can feed the literal first-kick covariance.
-/

namespace MMNNTrain

noncomputable section

/-- At `etaKick`, source radii for the direct-Taylor strict high/complement
split and an outer-row `ell¹` envelope control the actual frozen-high
covariance difference. -/
theorem initializationPostKickCovariance_etaKick_sub_directTaylorH10FrozenHigh_le_of_sourceL2
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0)
    (tau expansion : ℝ) (z : InitializationCoordinate n r → ℝ)
    (D H E L : ℝ)
    (hD : ‖initialResidualOffsetL2 (nonAmplitudeEnvironmentTuple n r z) target.eval
      target.continuous_eval‖ ≤ D)
    (hH : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationDirectTaylorH10StrictEnvironmentHigh n r M tau z).2‖ ≤ H)
    (hE : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationDirectTaylorH10StrictComplement n r M tau z)‖ ≤ E)
    (hL : 0 ≤ L)
    (hrow : ∀ k : Fin n, ∑ i, |(decodeInitialization z).1.outerWeight k i| ≤ L) :
    ‖initializationPostFirstKickOutputFeatureCovariance target (etaKick n r expansion) z -
        initializationPostFirstKickStrictFrozenHighOutputFeatureCovariance target
          (etaKick n r expansion) (nonAmplitudeEnvironmentTuple n r z)
          (initializationDirectTaylorH10StrictEnvironmentHigh n r M tau z).2‖ ≤
      2 * (L *
        (Real.sqrt (r : ℝ) * |expansion| * (2 * E * (D + 2 * H + E)))) := by
  let high := (initializationDirectTaylorH10StrictEnvironmentHigh n r M tau z).2
  let complement := initializationDirectTaylorH10StrictComplement n r M tau z
  let hiddenError : ℝ :=
    Real.sqrt (r : ℝ) * |expansion| * (2 * E * (D + 2 * H + E))
  have hD0 : 0 ≤ D := (norm_nonneg _).trans hD
  have hH0 : 0 ≤ H := (norm_nonneg _).trans hH
  have hE0 : 0 ≤ E := (norm_nonneg _).trans hE
  have hsum0 : 0 ≤ D + 2 * H + E := by positivity
  have hhiddenError : 0 ≤ hiddenError := by
    dsimp only [hiddenError]
    positivity
  have hsplit : high + complement =
      initializationStandardizedOutputAmplitudeEuclideanVector n r z := by
    dsimp only [high, complement, initializationDirectTaylorH10StrictEnvironmentHigh,
      initializationDirectTaylorH10StrictComplement,
      sourceDirectTaylorH10StrictProjectedAmplitudePair]
    change
      (sourceDirectTaylorH10StrictHighProjectionMatrix
          (nonAmplitudeEnvironmentTuple n r z) M tau).toEuclideanLin
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z) +
        (sourceDirectTaylorH10StrictHighComplementMatrix
          (nonAmplitudeEnvironmentTuple n r z) M tau).toEuclideanLin
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z) =
        initializationStandardizedOutputAmplitudeEuclideanVector n r z
    exact sourceDirectTaylorH10StrictHighProjection_add_complement_apply
      (nonAmplitudeEnvironmentTuple n r z) M tau
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z)
  apply initializationPostKickCovariance_sub_frozenHigh_le_of_uniform_hiddenDifference
    target hn (etaKick n r expansion) z high L hiddenError hhiddenError hrow
  intro i x
  dsimp only [high, hiddenError]
  simpa only [initializationPostFirstKickStrictFrozenHighParameters] using
    (abs_hiddenCoordinate_etaKick_sub_frozenHigh_le_of_split_sourceL2_bounds
      target hn expansion z high complement hsplit x i D H E hD hH hE)

end

end MMNNTrain
