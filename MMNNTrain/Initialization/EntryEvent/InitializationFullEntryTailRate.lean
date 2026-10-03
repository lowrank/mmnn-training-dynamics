import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryExplicitTailLogDegree
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
The full-entry direct-Taylor tail at the manuscript's loss threshold.
This is only a threshold specialization of the explicit scalar certificate:
the coarse full-entry amplitude still gives no `O(log n)` degree-rate claim.
-/

namespace MMNNTrain

open Filter Topology
open MeasureTheory Set

noncomputable section

/-- The manuscript-scale loss tolerance used for the deterministic
full-entry direct-Taylor tail. -/
noncomputable def logarithmicTailTolerance (n : ℕ) (zeta : ℝ) : ℝ :=
  (Real.log (n : ℝ)) ^ (-zeta)

/-- The manuscript-scale tolerance is positive once the width exceeds one. -/
theorem logarithmicTailTolerance_pos {n : ℕ} (hn : 1 < n) (zeta : ℝ) :
    0 < logarithmicTailTolerance n zeta := by
  unfold logarithmicTailTolerance
  apply Real.rpow_pos_of_pos
  exact Real.log_pos (by exact_mod_cast hn)

/-- A positive inverse-logarithmic tolerance vanishes along the width
parameter.  This is the basic scalar fact used to turn the componentwise
charge interface into a fixed `q / 8` budget. -/
theorem tendsto_logarithmicTailTolerance_zero {zeta : ℝ} (hzeta : 0 < zeta) :
    Tendsto (fun n : ℕ ↦ logarithmicTailTolerance n zeta) atTop (𝓝 0) := by
  unfold logarithmicTailTolerance
  exact (tendsto_rpow_neg_atTop hzeta).comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- Every positive fixed budget eventually dominates the inverse-logarithmic
tolerance. -/
theorem eventually_logarithmicTailTolerance_lt {zeta q : ℝ}
    (hzeta : 0 < zeta) (hq : 0 < q) :
    ∀ᶠ n : ℕ in atTop, logarithmicTailTolerance n zeta < q := by
  exact (tendsto_logarithmicTailTolerance_zero hzeta).eventually
    (Iio_mem_nhds hq)

/-- A fixed polynomial times a positive exponential decay beats every inverse
logarithmic tolerance along the width parameter. -/
theorem eventually_natCast_pow_mul_exp_neg_mul_lt_logarithmicTailTolerance
    (K c D : ℝ) (k : ℕ) (hK : 0 ≤ K) (hc : 0 < c) (hD : 0 ≤ D) :
    ∀ᶠ t : ℕ in atTop,
      K * ((t : ℝ) ^ k * Real.exp (-c * (t : ℝ))) < logarithmicTailTolerance t D := by
  have hdecay : Tendsto (fun x : ℝ ↦
      K * (x ^ (D + (k : ℝ)) * Real.exp (-c * x))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds.mul
        (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (D + (k : ℝ)) c hc) :
        Tendsto (fun x : ℝ ↦
          K * (x ^ (D + (k : ℝ)) * Real.exp (-c * x))) atTop (𝓝 (K * 0)))
  have hdecayNat : Tendsto (fun t : ℕ ↦
      K * ((t : ℝ) ^ (D + (k : ℝ)) * Real.exp (-c * (t : ℝ)))) atTop (𝓝 0) :=
    hdecay.comp tendsto_natCast_atTop_atTop
  have hsmall : ∀ᶠ t : ℕ in atTop,
      K * ((t : ℝ) ^ (D + (k : ℝ)) * Real.exp (-c * (t : ℝ))) < 1 :=
    hdecayNat.eventually (Iio_mem_nhds zero_lt_one)
  filter_upwards [eventually_gt_atTop 1, hsmall] with t ht hsmall
  have htReal : 1 < (t : ℝ) := by exact_mod_cast ht
  have htPos : 0 < (t : ℝ) := lt_trans zero_lt_one htReal
  have htNonneg : 0 ≤ (t : ℝ) := le_of_lt (lt_trans zero_lt_one htReal)
  have hlogPos : 0 < Real.log (t : ℝ) := Real.log_pos htReal
  have hlogPow : (Real.log (t : ℝ)) ^ D ≤ (t : ℝ) ^ D :=
    Real.rpow_le_rpow hlogPos.le (Real.log_le_self htNonneg) hD
  have hproduct :
      (K * ((t : ℝ) ^ k * Real.exp (-c * (t : ℝ)))) * (Real.log (t : ℝ)) ^ D < 1 := by
    calc
      (K * ((t : ℝ) ^ k * Real.exp (-c * (t : ℝ)))) * (Real.log (t : ℝ)) ^ D =
          K * (((Real.log (t : ℝ)) ^ D * (t : ℝ) ^ k) * Real.exp (-c * (t : ℝ))) := by
            ring
      _ ≤ K * (((t : ℝ) ^ D * (t : ℝ) ^ k) * Real.exp (-c * (t : ℝ))) := by
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hlogPow (pow_nonneg htNonneg _))
                (Real.exp_pos _).le) hK
      _ = K * ((t : ℝ) ^ (D + (k : ℝ)) * Real.exp (-c * (t : ℝ))) := by
            rw [Real.rpow_add htPos, Real.rpow_natCast]
      _ < 1 := hsmall
  unfold logarithmicTailTolerance
  rw [Real.rpow_neg hlogPos.le, ← one_div]
  exact (lt_div_iff₀ (Real.rpow_pos_of_pos hlogPos D)).2 (by
    simpa only [mul_assoc] using hproduct)

/-- The explicit tail degree at the manuscript-scale loss tolerance. -/
noncomputable def fullEntryDirectTaylorExplicitTailMainThresholdDegree
    (n r : ℕ) (W H zeta : ℝ) : ℕ :=
  fullEntryDirectTaylorExplicitTailLogDegree n r W H (logarithmicTailTolerance n zeta)

/-- The named manuscript-scale degree satisfies the literal explicit
full-entry Cauchy tail certificate. -/
theorem fullEntryDirectTaylorExplicitTailMainThresholdDegree_certificate
    (n r : ℕ) (W H zeta : ℝ) (hn : 1 < n) :
    FullEntryDirectTaylorExplicitTailDegreeCertificate n r W H
      (fullEntryDirectTaylorExplicitTailMainThresholdDegree n r W H zeta)
      (logarithmicTailTolerance n zeta) := by
  simpa only [fullEntryDirectTaylorExplicitTailMainThresholdDegree] using
    fullEntryDirectTaylorExplicitTailLogDegree_certificate n r W H
      (logarithmicTailTolerance n zeta) (logarithmicTailTolerance_pos hn zeta)

/-- On full entry, the manuscript-scale degree bounds the Euclidean
direct-Taylor source error by the manuscript loss tolerance. -/
theorem fullEntryEvent_opNorm_sourceInitialAmplitudeDirectTaylorEuclideanError_le_mainThreshold
    {n r : ℕ} (B A W H zeta : ℝ) (hn : 1 < n) (hH : 0 ≤ H) (hW : 0 ≤ W)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H) :
    ‖sourceInitialAmplitudeDirectTaylorEuclideanError
        (nonAmplitudeEnvironmentTuple n r z)
        (fullEntryDirectTaylorExplicitTailMainThresholdDegree n r W H zeta)‖ ≤
      logarithmicTailTolerance n zeta := by
  apply fullEntryEvent_opNorm_sourceInitialAmplitudeDirectTaylorEuclideanError_le_of_logDegree
    B A W H (logarithmicTailTolerance n zeta) (Nat.ne_of_gt (Nat.zero_lt_of_lt hn)) hH hW z hz
  exact logarithmicTailTolerance_pos hn zeta

/-- The same manuscript-scale degree bounds the direct-Taylor null source
operator on full entry. -/
theorem fullEntryEvent_opNorm_sourceInitialAmplitudeDirectTaylorNull_le_mainThreshold
    {n r : ℕ} (B A W H zeta : ℝ) (hn : 1 < n) (hH : 0 ≤ H) (hW : 0 ≤ W)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H) :
    ‖(sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
        (nonAmplitudeEnvironmentTuple n r z)).comp
        (sourceDirectTaylorNullSingularProjection
          (nonAmplitudeEnvironmentTuple n r z)
          (fullEntryDirectTaylorExplicitTailMainThresholdDegree n r W H zeta))‖ ≤
      logarithmicTailTolerance n zeta := by
  apply fullEntryEvent_opNorm_sourceInitialAmplitudeDirectTaylorNull_le_of_logDegree
    B A W H (logarithmicTailTolerance n zeta) (Nat.ne_of_gt (Nat.zero_lt_of_lt hn)) hH hW z hz
  exact logarithmicTailTolerance_pos hn zeta

end

end MMNNTrain
