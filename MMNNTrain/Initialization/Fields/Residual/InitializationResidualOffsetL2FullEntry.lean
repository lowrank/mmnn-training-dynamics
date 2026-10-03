import MMNNTrain.Initialization.EntryKick.Fields.InitializationFirstKickScoreComplementDifference
import MMNNTrain.Initialization.Fields.Residual.InitializationResidualL2AmplitudeEnergyCeiling

/-!
The bridge between the score-side and residual-side `L²` offset
representations.  Both are the same amplitude-free initialized residual;
identifying them lets the existing full-entry bound feed the first-kick score
comparison without another analytic hypothesis.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- The `L²` offset used by the strict-score comparison is exactly the
affine residual offset used by the existing full-entry residual ledger. -/
theorem initialResidualOffsetL2_eq_initialResidualL2Offset
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (target : RealTrigPolynomial) :
    initialResidualOffsetL2 e target.eval target.continuous_eval =
      initialResidualL2Offset e target := by
  unfold initialResidualL2Offset
  apply Lp.ext
  have hone : (oneL2 : ℝ → ℝ) =ᵐ[normalizedIntervalMeasure] fun _ ↦ (1 : ℝ) :=
    one_memLpTwo.coeFn_toLp
  filter_upwards [initialResidualOffsetL2_coeFn_ae e target.eval target.continuous_eval,
    Lp.coeFn_sub (initialOutputBiasFromEnvironment e • oneL2) target.evalL2,
    Lp.coeFn_smul (initialOutputBiasFromEnvironment e) oneL2, hone,
    target.evalL2_coeFn_ae] with x hleft hsub hsmul hone htarget
  rw [hleft, hsub]
  change initialOutputBiasFromEnvironment e - target.eval x =
    (initialOutputBiasFromEnvironment e • oneL2 : Lp ℝ 2 normalizedIntervalMeasure) x -
      (target.evalL2 : Lp ℝ 2 normalizedIntervalMeasure) x
  rw [hsmul]
  simp only [Pi.smul_apply]
  rw [hone, htarget]
  simp [smul_eq_mul]

/-- Full entry controls the strict-score residual-offset factor by its
existing output-bias and target coefficient envelope. -/
theorem norm_initialResidualOffsetL2_le_fullEntry
    (target : RealTrigPolynomial) {n r : ℕ} (B A W H : ℝ)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H) :
    ‖initialResidualOffsetL2 (nonAmplitudeEnvironmentTuple n r z) target.eval
      target.continuous_eval‖ ≤ B + target.coefficientSum := by
  rw [target.initialResidualOffsetL2_eq_initialResidualL2Offset]
  exact target.norm_initialResidualL2Offset_le_fullEntry B A W H z hz

end RealTrigPolynomial

end

end MMNNTrain
