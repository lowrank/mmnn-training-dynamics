import MMNNTrain.Initialization.Fields.Score.InitializationEnvironmentDependentFrozenHiddenTaylorConditionalLaw
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorConditionalAmplitudeFactorization
import MMNNTrain.Initialization.Fields.FrozenResidual.InitializationFrozenWeightedCosineCovarianceContraction
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationStandardizedOutputAmplitudeTails

/-!
Deterministic upper control of the environment-selected frozen hidden-Taylor
coefficient rows.

The conditional covariance route needs upper bounds on the five coefficient
energies.  They are obtained here from the existing standardized-amplitude
operator cap and the literal residual-section `L²` norm.  No concentration
claim is made: the remaining probability problem is exactly to control the
displayed amplitude and residual-section quantities simultaneously.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The standardized raw amplitude is exactly the amplitude retained by the
outer-weight-free environment, scaled by `√n`. -/
theorem initializationStandardizedOutputAmplitudeVector_apply_eq_sqrt_environmentAmplitude
    (n r : ℕ) (z : InitializationCoordinate n r → ℝ) (k : Fin n) :
    initializationStandardizedOutputAmplitudeVector n r z k =
      Real.sqrt (n : ℝ) *
        outerWeightMatrixEnvironmentOutputAmplitude n r
          (outerWeightMatrixEnvironmentTuple n r z) k := by
  simp [initializationStandardizedOutputAmplitudeVector,
    initialAmplitudeStandardizationContinuousLinearMap, initializationOutputAmplitudeVector,
    outerWeightMatrixEnvironmentOutputAmplitude, outerWeightMatrixEnvironmentTuple]

/-- Off the existing simultaneous standardized-amplitude tail, the retained
environment amplitudes satisfy the cap needed by the frozen energy estimate. -/
theorem abs_sqrt_environmentOutputAmplitude_le_of_not_mem_allStandardizedTail
    (n r : ℕ) (z : InitializationCoordinate n r → ℝ) {B : ℝ}
    (hz : z ∉ initializationAllStandardizedOutputAmplitudeAbsTailEvent n r B) :
    ∀ k, |Real.sqrt (n : ℝ) *
      outerWeightMatrixEnvironmentOutputAmplitude n r
        (outerWeightMatrixEnvironmentTuple n r z) k| ≤ B := by
  intro k
  rw [← initializationStandardizedOutputAmplitudeVector_apply_eq_sqrt_environmentAmplitude]
  exact abs_standardizedOutputAmplitude_le_of_not_mem_allTail n r z hz k

/-- Under a standardized output-amplitude cap, the squared coefficient energy
of an environment-selected section is at most that cap squared times the
square of its residual-section `L²` norm. -/
theorem sum_sq_outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient_le
    {n : ℕ} (hn : n ≠ 0) (r M : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (htarget : Continuous target) (hv : ∀ e j, Continuous (v e j))
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) (i : Fin 5)
    {B : ℝ} (hB : 0 ≤ B)
    (hxi : ∀ k, |Real.sqrt (n : ℝ) *
      outerWeightMatrixEnvironmentOutputAmplitude n r ep.1 k| ≤ B) :
    ∑ k, outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient n r M 5 ep.1
      ep.2 target v i k ^ 2 ≤
      B ^ 2 * ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2 n r M ep.1
        ep.2 target (v ep.1 i) htarget (hv ep.1 i)‖ ^ 2 := by
  let f := outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2 n r M ep.1 ep.2
    target (v ep.1 i) htarget (hv ep.1 i)
  let C := outerWeightMatrixEnvironmentFrozenHiddenTaylorStandardizedCosineCovariance n r M
    ep.1 ep.2 (fun k ↦ Real.sqrt (n : ℝ) *
      outerWeightMatrixEnvironmentOutputAmplitude n r ep.1 k)
  have hC : ‖C‖ ≤ B ^ 2 := by
    exact frozenStandardizedCosineCovariance_norm_le_sq_of_abs_le
      hn r M ep.1 ep.2 _ B hB hxi
  have henergy :
      ∑ k, outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient n r M 5 ep.1
        ep.2 target v i k ^ 2 = inner ℝ (C f) f := by
    unfold C f
    simp only [outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient]
    rw [inner_outerWeightMatrixEnvironmentFrozenHiddenTaylorStandardizedCosineCovariance_sqrt_apply
      hn r M ep.1 ep.2]
    rw [inner_outerWeightMatrixEnvironmentFrozenHiddenTaylorWeightedCosineEnergyOperator_apply]
  rw [henergy]
  calc
    inner ℝ (C f) f ≤ ‖C f‖ * ‖f‖ := real_inner_le_norm _ _
    _ ≤ (‖C‖ * ‖f‖) * ‖f‖ := by
      gcongr
      exact C.le_opNorm f
    _ = ‖C‖ * ‖f‖ ^ 2 := by ring
    _ ≤ B ^ 2 * ‖f‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hC (sq_nonneg _)

/-- A standardized coordinate cap bounds the conditional coefficient energy by the corresponding
raw residual-section energy on the fixed non-amplitude fibre. -/
theorem frozenHiddenTaylorConditionalCoefficientEnergy_le_of_standardized_cap
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r) (a : Fin n → ℝ)
    (target v : ℝ → ℝ) (htarget : Continuous target) (hv : Continuous v) {B : ℝ}
    (hB : 0 ≤ B) (hcap : ∀ k, |Real.sqrt (n : ℝ) * a k| ≤ B) :
    frozenHiddenTaylorConditionalCoefficientEnergy n r M e a target v ≤
      B ^ 2 * ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2 n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentAmplitudeLift n r e a))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentAmplitudeLift n r e a))
        target v
        htarget hv‖ ^ 2 := by
  let z : InitializationCoordinate n r → ℝ := nonAmplitudeEnvironmentAmplitudeLift n r e a
  let e0 : OuterWeightMatrixEnvironment n r := outerWeightMatrixEnvironmentTuple n r z
  let A0 : Fin n → Fin r → ℝ := initializationOuterWeightMatrix n r z
  let V : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ := fun _ _ ↦ v
  have hamplitude (k : Fin n) : |Real.sqrt (n : ℝ) *
      outerWeightMatrixEnvironmentOutputAmplitude n r e0 k| ≤ B := by
    simpa only [e0, z, frozenOutputAmplitude_amplitudeLift] using hcap k
  have hraw := sum_sq_outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient_le
    hn r M V htarget (fun _ _ ↦ hv) (e0, A0) 0 hB hamplitude
  calc
    frozenHiddenTaylorConditionalCoefficientEnergy n r M e a target v =
        ∑ k, outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e0 A0 target v k ^ 2 :=
      (frozenHiddenTaylorCoefficientEnergy_amplitudeLift_eq_conditional e a M target v).symm
    _ = ∑ k, outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient n r M 5 e0 A0
        target V 0 k ^ 2 := by rfl
    _ ≤ B ^ 2 * ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2 n r M e0 A0
        target v htarget hv‖ ^ 2 := hraw
    _ = B ^ 2 * ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2 n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentAmplitudeLift n r e a))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentAmplitudeLift n r e a))
        target v
        htarget hv‖ ^ 2 := by rfl

end

end MMNNTrain
