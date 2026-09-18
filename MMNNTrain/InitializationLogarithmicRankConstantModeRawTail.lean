import MMNNTrain.InitializationConstantModeRawResidualEvents
import MMNNTrain.InitializationLogarithmicRankConstantModeCovarianceTail

/-!
The constant-mode raw covariance tail reduced to its sole non-covariance
initialization interface at logarithmic hidden rank.
-/

namespace MMNNTrain

open Filter MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- The quantitative constant covariance result leaves exactly the standardized
source-output projection tail.  If that explicit interface has an
inverse-logarithmic bound, the literal raw covariance bad event has one too.
No independence or stopped-trajectory assertion is used here. -/
theorem exists_pos_eventually_constantModeRawCovarianceBadEvent_lt_logarithmicTail_of_sourceOutput
    (target : RealTrigPolynomial) {R D a : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∃ lambda : ℝ, 0 < lambda ∧
      (∀ᶠ n : ℕ in atTop,
        (initializationProbabilitySpace n (logarithmicHiddenRank R n) :
          Measure (InitializationCoordinate n (logarithmicHiddenRank R n) → ℝ)).real
          (initialSourceOutputTargetProjectionRelativeEvent target (n := n)
            (r := logarithmicHiddenRank R n)
            (constantModeTargetProjectionError lambda))ᶜ <
            logarithmicTailTolerance n (D + 1)) →
        ∀ᶠ n : ℕ in atTop,
          (initializationProbabilitySpace n (logarithmicHiddenRank R n) :
            Measure (InitializationCoordinate n (logarithmicHiddenRank R n) → ℝ)).real
            (initializationConstantModeRawCovarianceBadEvent target n
              (logarithmicHiddenRank R n) a lambda) < logarithmicTailTolerance n D := by
  obtain ⟨lambda, hlambda, hscalar⟩ :=
    exists_pos_eventually_constantCovarianceLowerTail_logarithmicRank hR (by linarith)
  refine ⟨lambda, hlambda, ?_⟩
  intro hsource
  have hscale := eventually_const_mul_logarithmicTailTolerance_succ_lt 2 D (by norm_num)
  filter_upwards [eventually_gt_atTop 0, hscalar, hsource, hscale]
    with n hn hscalar hsource hscale
  let r := logarithmicHiddenRank R n
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let scalarEvent : Set (InitializationCoordinate n r → ℝ) :=
    {z | (n : ℝ) *
        inner ℝ (normalizedOutputFeatureCovariance (decodeInitialization z).1
          (decodeInitialization z).2 RealTrigPolynomial.oneL2)
          RealTrigPolynomial.oneL2 < (n : ℝ) * lambda}
  let sourceEvent : Set (InitializationCoordinate n r → ℝ) :=
    (initialSourceOutputTargetProjectionRelativeEvent target (n := n) (r := r)
      (constantModeTargetProjectionError lambda))ᶜ
  have hsubset : initializationConstantModeRawCovarianceBadEvent target n r a lambda ⊆
      scalarEvent ∪ initializationConstantModeRelativeResidualBadEvent target n r a lambda := by
    simpa only [scalarEvent] using
      initializationConstantModeRawCovarianceBadEvent_subset_scalar_union_relative
        target (Nat.ne_of_gt hn) a lambda hlambda
  have hsourceEvent : initializationConstantModeRelativeResidualBadEvent target n r a lambda =
      sourceEvent := by
    dsimp only [sourceEvent]
    exact initialTargetProjectionRelativeResidualEvent_eq_sourceOutputTargetProjectionRelativeEvent
      target (r := r) (Nat.ne_of_gt hn) (constantModeTargetProjectionError lambda)
  have hraw : μ.real (initializationConstantModeRawCovarianceBadEvent target n r a lambda) ≤
      μ.real scalarEvent + μ.real sourceEvent := by
    calc
      μ.real (initializationConstantModeRawCovarianceBadEvent target n r a lambda) ≤
          μ.real
            (scalarEvent ∪
              initializationConstantModeRelativeResidualBadEvent target n r a lambda) :=
        measureReal_mono hsubset (measure_ne_top _ _)
      _ = μ.real (scalarEvent ∪ sourceEvent) := by rw [hsourceEvent]
      _ ≤ μ.real scalarEvent + μ.real sourceEvent := measureReal_union_le _ _
  have hscalar' : μ.real scalarEvent < logarithmicTailTolerance n (D + 1) := by
    simpa only [μ, scalarEvent, r] using hscalar
  have hsource' : μ.real sourceEvent < logarithmicTailTolerance n (D + 1) := by
    simpa only [μ, sourceEvent, r] using hsource
  calc
    μ.real (initializationConstantModeRawCovarianceBadEvent target n r a lambda) ≤
        μ.real scalarEvent + μ.real sourceEvent := hraw
    _ < 2 * logarithmicTailTolerance n (D + 1) := by nlinarith
    _ < logarithmicTailTolerance n D := hscale

end RealTrigPolynomial

end

end MMNNTrain
