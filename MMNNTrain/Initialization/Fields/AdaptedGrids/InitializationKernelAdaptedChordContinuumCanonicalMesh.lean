import MMNNTrain.Initialization.Fields.AdaptedGrids.InitializationKernelAdaptedChordContinuumFiniteNetCover

/-!
# Canonical chart mesh for the global weighted small ball

The continuum probability theorem requires a chart-net resolution. The
standard `ceil (8R/u)` mesh supplies it whenever the node threshold `3u/2`
fits inside the residual radius `R`.
-/

namespace MMNNTrain

open Filter MeasureTheory
open scoped ENNReal NNReal Real

noncomputable section

/-- The manuscript-scale chart mesh removes the auxiliary grid resolution
from the global continuum weighted-field small-ball estimate. -/
theorem measure_frozenReferenceCosineCompactifiedField_continuumSmallBall_le_canonical
    {n r M N : ℕ} (hn : n ≠ 0) (hN : 0 < N)
    (target : RealTrigPolynomial) {delta sigma B D u : ℝ}
    (hdelta : 0 < delta) (hdetmesh : 1600 / (N : ℝ) ≤ delta / 2)
    (hsigma : 0 < sigma) (hsigmaSq : sigma ^ 2 ≤ (delta / 2) / 5 ^ 4)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hlog : 1 < Real.log (n : ℝ))
    (hu : 0 < u)
    (huR : 3 * u / 2 ≤ B + target.coefficientSum + frozenResidualNormLogarithmicRadius n D) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∃ p : CompactifiedChordEndpoint,
        ‖frozenReferenceCosineCompactifiedField n r M
          (nonAmplitudeEnvironmentTuple n r z) target
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z) p‖ ≤ u} ≤
      scheduledAdaptedChordGoodEnvironmentFailure n r M N delta B +
        (scheduledAdaptedChordGoodEnvironmentFailure n r M N delta B +
          ENNReal.ofReal (logarithmicTailTolerance n D)) +
        (scheduledAdaptedChordGoodEnvironmentFailure n r M N delta B +
          (ENNReal.ofReal (logarithmicTailTolerance n D) +
            ENNReal.ofReal
              (256 * (3 * (√(2 * Real.pi) * sigma)⁻¹) ^ 5 *
                (B + target.coefficientSum + frozenResidualNormLogarithmicRadius n D) ^ 2 *
                  (3 * u / 2) ^ 3))) := by
  let R := B + target.coefficientSum + frozenResidualNormLogarithmicRadius n D
  have huR' : u ≤ R := by dsimp only [R]; linarith
  obtain ⟨hQ, hmesh, _⟩ := compactifiedFiveSmallBallCanonicalNet_calibration hu huR'
  exact measure_frozenReferenceCosineCompactifiedField_continuumSmallBall_le
    (Q := Nat.ceil (8 * R / u)) hn hN hQ target hdelta hdetmesh hsigma hsigmaSq
      hB hD hlog hu huR hmesh

/-- At logarithmic hidden rank, the scheduled adapted determinant event and
canonical chart mesh give an unconditional continuum small-ball bound with
one requested inverse-log failure charge and an explicit cubic term. -/
theorem exists_eventually_frozenReferenceCosineCompactifiedField_continuumSmallBall_tail
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) (target : RealTrigPolynomial) :
    ∃ sigma : ℝ, 0 < sigma ∧
      ∀ᶠ n : ℕ in atTop,
        ∃ M : ℕ,
          let r := logarithmicHiddenRank R n
          let B := fullEntryGaussianTrainableThreshold n r
            (logarithmicTailTolerance n (D + 3))
          ∀ u : ℝ, 0 < u →
            3 * u / 2 ≤ B + target.coefficientSum +
              frozenResidualNormLogarithmicRadius n (D + 1) →
            (initializationProbabilitySpace n r :
                Measure (InitializationCoordinate n r → ℝ))
              {z | ∃ p : CompactifiedChordEndpoint,
                ‖frozenReferenceCosineCompactifiedField n r M
                  (nonAmplitudeEnvironmentTuple n r z) target
                  (initializationStandardizedOutputAmplitudeEuclideanVector n r z) p‖ ≤ u} ≤
              ENNReal.ofReal (logarithmicTailTolerance n D) +
                ENNReal.ofReal
                  (256 * (3 * (√(2 * Real.pi) * sigma)⁻¹) ^ 5 *
                    (B + target.coefficientSum +
                      frozenResidualNormLogarithmicRadius n (D + 1)) ^ 2 *
                        (3 * u / 2) ^ 3) := by
  obtain ⟨d, N, _delta, _rho, hd, hN, hdetmesh, _hdelta, _hdeltaOne, _hrho,
      hgood⟩ := exists_eventually_scheduledAdaptedChordGoodEnvironment_tail_logarithmicRank
        hR (show 0 ≤ D + 1 by linarith)
  let floor : ℝ := d / (2 * 3 ^ 5)
  let sigma : ℝ := Real.sqrt ((floor / 2) / 5 ^ 4)
  have hfloor : 0 < floor := by dsimp only [floor]; positivity
  have hsigma : 0 < sigma := Real.sqrt_pos.2 (by positivity)
  have hsigmaSq : sigma ^ 2 ≤ (floor / 2) / 5 ^ 4 := by
    dsimp only [sigma]
    rw [Real.sq_sqrt (by positivity)]
  have hscale := eventually_const_mul_logarithmicTailTolerance_succ_lt 5 D (by norm_num)
  have hlogAtTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog : ∀ᶠ n : ℕ in atTop, 1 < Real.log (n : ℝ) :=
    hlogAtTop.eventually (eventually_gt_atTop 1)
  refine ⟨sigma, hsigma, ?_⟩
  filter_upwards [hgood, hscale, hlog, eventually_gt_atTop (1 : ℕ)]
    with n hgood hscale hlog hn
  obtain ⟨M, hM⟩ := hgood
  let r := logarithmicHiddenRank R n
  let B := fullEntryGaussianTrainableThreshold n r
    (logarithmicTailTolerance n (D + 3))
  let q := ENNReal.ofReal (logarithmicTailTolerance n (D + 1))
  let g := scheduledAdaptedChordGoodEnvironmentFailure n r M N floor B
  have hn0 : n ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt hn)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hg : g ≤ q := by
    simpa only [g, q, floor, B, r, scheduledAdaptedChordGoodEnvironmentFailure,
      show D + 1 + 2 = D + 3 by ring] using hM.le
  have hq : 0 ≤ logarithmicTailTolerance n (D + 1) :=
    (logarithmicTailTolerance_pos hn (D + 1)).le
  have hfive : (5 : ENNReal) * q ≤
      ENNReal.ofReal (logarithmicTailTolerance n D) := by
    change (5 : ENNReal) * ENNReal.ofReal (logarithmicTailTolerance n (D + 1)) ≤ _
    rw [show (5 : ENNReal) = ENNReal.ofReal 5 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 5)]
    exact ENNReal.ofReal_le_ofReal hscale.le
  refine ⟨M, ?_⟩
  dsimp only
  intro u hu huR
  let c := ENNReal.ofReal
    (256 * (3 * (√(2 * Real.pi) * sigma)⁻¹) ^ 5 *
      (B + target.coefficientSum + frozenResidualNormLogarithmicRadius n (D + 1)) ^ 2 *
        (3 * u / 2) ^ 3)
  have hraw := measure_frozenReferenceCosineCompactifiedField_continuumSmallBall_le_canonical
    (n := n) (r := r) (M := M) (N := N) hn0 hN target hfloor hdetmesh
      hsigma hsigmaSq hB (show 0 ≤ D + 1 by linarith) hlog hu huR
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | ∃ p : CompactifiedChordEndpoint,
          ‖frozenReferenceCosineCompactifiedField n r M
            (nonAmplitudeEnvironmentTuple n r z) target
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z) p‖ ≤ u} ≤
        g + (g + q) + (g + (q + c)) := by simpa only [g, q, c, floor, B, r] using hraw
    _ ≤ (5 : ENNReal) * q + c := by
      calc
        g + (g + q) + (g + (q + c)) ≤ q + (q + q) + (q + (q + c)) := by
          gcongr
        _ = (5 : ENNReal) * q + c := by ring
    _ ≤ ENNReal.ofReal (logarithmicTailTolerance n D) + c :=
      add_le_add hfive le_rfl

end

end MMNNTrain
