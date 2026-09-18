import MMNNTrain.InitializationFullEntryTailRate
import MMNNTrain.InitializationPostKickStrictReferenceCandidateProjectedEnergyGlobalTail

/-!
The inverse-logarithmic calibration of the literal frozen-high candidate's
global covariance-resolvent energy tail.

The threshold is chosen so that the exact finite-source Chernoff exponent is
precisely the desired `(log n)^(-D)` charge.  This calibrates only the already
proved candidate energy event; it does not reconstruct the literal first kick.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- The candidate-energy threshold that spends the exact Chernoff trace
charge `1 / 3` and leaves inverse-logarithmic failure exponent `D`. -/
noncomputable def initializationPostFirstKickStrictReferenceCandidateEnergyLogThreshold
    (n : ℕ) (mu D : ℝ) : ℝ :=
  (2 / mu) * (D * Real.log (Real.log (n : ℝ)) + 1 / 3)

/-- At a logarithmic base greater than one, the calibrated Chernoff exponent
is exactly the requested inverse-logarithmic tolerance. -/
theorem initializationPostFirstKickStrictReferenceCandidateEnergyLogThreshold_exp
    {n : ℕ} {mu D : ℝ} (hmu : 0 < mu) (hlog : 1 < Real.log (n : ℝ)) :
    Real.exp
        (-(mu * initializationPostFirstKickStrictReferenceCandidateEnergyLogThreshold n mu D /
            2) + mu * mu⁻¹ / 3) =
      logarithmicTailTolerance n D := by
  have hmu_ne : mu ≠ 0 := ne_of_gt hmu
  have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans hlog
  have hthreshold :
      mu * ((2 / mu) * (D * Real.log (Real.log (n : ℝ)) + 1 / 3)) / 2 =
        D * Real.log (Real.log (n : ℝ)) + 1 / 3 := by
    field_simp [hmu_ne]
    ring
  unfold initializationPostFirstKickStrictReferenceCandidateEnergyLogThreshold
  unfold logarithmicTailTolerance
  rw [Real.rpow_def_of_pos hlog_pos (-D), hthreshold, mul_inv_cancel₀ hmu_ne]
  congr 1
  ring

/-- The literal frozen-high candidate's global strict-complement energy event
has the prescribed inverse-logarithmic probability charge at the calibrated
threshold. -/
theorem
    measure_initializationPostFirstKickStrictReferenceCandidateEnergyEvent_le_logarithmic
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0) (eta tau : ℝ)
    {mu : ℝ} (hmu : 0 < mu) (D : ℝ) (hlog : 1 < Real.log (n : ℝ)) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationActualStrictComplementCovarianceResolventEnergyEvent
        (fun e high ↦
          initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e high)
        tau mu hmu
        (initializationPostFirstKickStrictReferenceCandidateEnergyLogThreshold n mu D)) ≤
      ENNReal.ofReal (logarithmicTailTolerance n D) := by
  rw [← initializationPostFirstKickStrictReferenceCandidateEnergyLogThreshold_exp hmu hlog]
  exact initializationPostFirstKickStrictReferenceCandidate_globalEnergyTail
    target hn eta tau hmu
    (initializationPostFirstKickStrictReferenceCandidateEnergyLogThreshold n mu D)

end

end MMNNTrain
