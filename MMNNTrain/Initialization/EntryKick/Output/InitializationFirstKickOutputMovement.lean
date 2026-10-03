import MMNNTrain.Dynamics.Descent.FirstStepAlgebra
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryOutputGradientBounds
import MMNNTrain.Initialization.Covariance.InitializationOutputCovarianceNonAmplitudeInvariance
import MMNNTrain.Initialization.SourceOutput.InitializationSourceOutputContraction
import MMNNTrain.Model.Operators.L2TangentCoordinateEnergy
import MMNNTrain.Dynamics.Schedules.ScheduleParameters

/-!
Exact first-kick output-block movement bounds on the full initialization entry
event.  No claim about hidden geometry or a lower bound is made here.
-/

namespace MMNNTrain

noncomputable section

/-- On the full entry event, the population-gradient kick moves the decoded
output bias by at most the step size times the explicit residual envelope. -/
theorem fullEntryEvent_abs_populationGradientStep_outputBias_displacement_le
    {n r : ℕ} (B A W H eta : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) :
    |(simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval) eta).outputBias -
        (decodeInitialization z).2.outputBias| ≤
      |eta| * (B + (n : ℝ) * A + target.coefficientSum) := by
  rw [populationGradientStep_outputBias]
  rw [← populationGradient_outputBias]
  rw [show (decodeInitialization z).2.outputBias - eta *
      (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval).outputBias -
      (decodeInitialization z).2.outputBias =
      -eta * (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval).outputBias by
        ring, abs_mul, abs_neg]
  exact mul_le_mul_of_nonneg_left
    (fullEntryEvent_abs_decodedPopulationGradient_outputBias_le
      B A W H hB hA z hz target)
    (abs_nonneg _)

/-- On the full entry event, every decoded output amplitude moves by at most
the step size times the same explicit residual envelope. -/
theorem fullEntryEvent_abs_populationGradientStep_outputAmplitude_displacement_le
    {n r : ℕ} (B A W H eta : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) (k : Fin n) :
    |(simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval) eta).outputAmplitude k -
        (decodeInitialization z).2.outputAmplitude k| ≤
      |eta| * (B + (n : ℝ) * A + target.coefficientSum) := by
  rw [populationGradientStep_outputAmplitude]
  rw [← populationGradient_outputAmplitude]
  rw [show (decodeInitialization z).2.outputAmplitude k - eta *
      (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval).outputAmplitude k -
      (decodeInitialization z).2.outputAmplitude k =
      -eta * (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval).outputAmplitude k by
        ring, abs_mul, abs_neg]
  exact mul_le_mul_of_nonneg_left
    (fullEntryEvent_abs_decodedPopulationGradient_outputAmplitude_le
      B A W H hB hA z hz target k)
    (abs_nonneg _)

/-- The exact first-kick amplitude update in TeX `lem: T A_1` is the adjoint source response to
the initial residual.  Its Euclidean norm is controlled by the normalized
source-output operator norm, avoiding coordinatewise summation. -/
theorem initializationFirstKick_outputAmplitude_displacement_norm_le
    {n r : ℕ} (hn : n ≠ 0) (z : InitializationCoordinate n r → ℝ)
    (target : RealTrigPolynomial) (eta : ℝ) :
    ‖(EuclideanSpace.equiv (Fin n) ℝ).symm
        ((simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2
            target.eval) eta).outputAmplitude - (decodeInitialization z).2.outputAmplitude)‖ ≤
      |eta| * Real.sqrt (n : ℝ) *
        ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval‖ := by
  let fixed := (decodeInitialization z).1
  let parameters := (decodeInitialization z).2
  let e := nonAmplitudeEnvironmentTuple n r z
  let S := sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e
  let residualHilbert := residualL2 fixed parameters target.continuous_eval
  let E := EuclideanSpace.equiv (Fin n) ℝ
  let gradient := populationGradient fixed parameters target.eval
  let updated := simultaneousStep parameters gradient eta
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hsqrt_ne : Real.sqrt (n : ℝ) ≠ 0 :=
    (Real.sqrt_pos.2 hnReal).ne'
  have hgradient_coordinate (k : Fin n) :
      gradient.outputAmplitude k =
        inner ℝ (outerFeatureL2 fixed parameters k) residualHilbert := by
    change (populationGradient fixed parameters target.eval).outputAmplitude k = _
    rw [populationGradient_outputAmplitude]
    have hfeature :
        (fun x : ℝ ↦ residual fixed parameters target.eval x *
          (networkTangentFeature fixed parameters x).outputAmplitude k) =
        fun x ↦ residual fixed parameters target.eval x *
          tangentCoordinateFeature fixed parameters (.outputAmplitude k) x := by
      funext x
      rfl
    rw [hfeature]
    calc
      (∫ x, residual fixed parameters target.eval x *
          tangentCoordinateFeature fixed parameters (.outputAmplitude k) x
          ∂normalizedIntervalMeasure) =
          inner ℝ (tangentCoordinateFeatureL2 fixed parameters (.outputAmplitude k))
            residualHilbert := by
            symm
            exact inner_tangentCoordinateFeatureL2_residualL2_eq_integral
              fixed parameters target.continuous_eval (.outputAmplitude k)
      _ = inner ℝ (outerFeatureL2 fixed parameters k) residualHilbert := by
        rw [outerFeatureL2_eq_tangentCoordinateFeatureL2_outputAmplitude]
  have hgradient_eq : E.symm gradient.outputAmplitude =
      Real.sqrt (n : ℝ) • ContinuousLinearMap.adjoint S residualHilbert := by
    apply E.injective
    ext k
    change gradient.outputAmplitude k =
      Real.sqrt (n : ℝ) * (ContinuousLinearMap.adjoint S residualHilbert) k
    calc
      gradient.outputAmplitude k = inner ℝ (outerFeatureL2 fixed parameters k) residualHilbert :=
        hgradient_coordinate k
      _ = inner ℝ (outerFeatureL2
          (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
          (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 k) residualHilbert := by
        rw [outerFeatureL2_eq_nonAmplitudeEnvironmentLift z k]
      _ = Real.sqrt (n : ℝ) * (ContinuousLinearMap.adjoint S residualHilbert) k := by
        rw [sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap_adjoint_apply]
        field_simp [hsqrt_ne]
  have hupdated : updated.outputAmplitude - parameters.outputAmplitude =
      -eta • gradient.outputAmplitude := by
    ext k
    change (simultaneousStep parameters
        (populationGradient fixed parameters target.eval) eta).outputAmplitude k -
        parameters.outputAmplitude k =
      -eta * (populationGradient fixed parameters target.eval).outputAmplitude k
    rw [populationGradientStep_outputAmplitude, populationGradient_outputAmplitude]
    ring
  have hmove : E.symm (updated.outputAmplitude - parameters.outputAmplitude) =
      -eta • E.symm gradient.outputAmplitude := by
    rw [hupdated, map_smul]
  have hS : ‖S‖ ≤ 1 := by
    exact opNorm_sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap_le_one hn e
  have hadjoint : ‖ContinuousLinearMap.adjoint S residualHilbert‖ ≤
      ‖S‖ * ‖residualHilbert‖ := by
    calc
      ‖ContinuousLinearMap.adjoint S residualHilbert‖ ≤
          ‖ContinuousLinearMap.adjoint S‖ * ‖residualHilbert‖ :=
        (ContinuousLinearMap.adjoint S).le_opNorm residualHilbert
      _ = ‖S‖ * ‖residualHilbert‖ := by rw [LinearIsometryEquiv.norm_map]
  have hgradient : ‖E.symm gradient.outputAmplitude‖ ≤
      Real.sqrt (n : ℝ) * ‖residualHilbert‖ := by
    rw [hgradient_eq, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    calc
      Real.sqrt (n : ℝ) * ‖ContinuousLinearMap.adjoint S residualHilbert‖ ≤
          Real.sqrt (n : ℝ) * (‖S‖ * ‖residualHilbert‖) :=
        mul_le_mul_of_nonneg_left hadjoint (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt (n : ℝ) * (1 * ‖residualHilbert‖) := by
        gcongr
      _ = Real.sqrt (n : ℝ) * ‖residualHilbert‖ := by ring
  calc
    ‖E.symm (updated.outputAmplitude - parameters.outputAmplitude)‖ =
        |eta| * ‖E.symm gradient.outputAmplitude‖ := by
          rw [hmove, norm_smul, Real.norm_eq_abs, abs_neg]
    _ ≤ |eta| * (Real.sqrt (n : ℝ) * ‖residualHilbert‖) :=
      mul_le_mul_of_nonneg_left hgradient (abs_nonneg _)
    _ = |eta| * Real.sqrt (n : ℝ) * ‖residualHilbert‖ := by ring

/-- The vector movement estimate specializes to an explicit residual cap. -/
theorem initializationFirstKick_outputAmplitude_displacement_norm_le_of_residualCap
    {n r : ℕ} (hn : n ≠ 0) (z : InitializationCoordinate n r → ℝ)
    (target : RealTrigPolynomial) (eta residualCap : ℝ)
    (hresidual : ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
      target.continuous_eval‖ ≤ residualCap) :
    ‖(EuclideanSpace.equiv (Fin n) ℝ).symm
        ((simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2
            target.eval) eta).outputAmplitude - (decodeInitialization z).2.outputAmplitude)‖ ≤
      |eta| * Real.sqrt (n : ℝ) * residualCap := by
  apply (initializationFirstKick_outputAmplitude_displacement_norm_le
    hn z target eta).trans
  exact mul_le_mul_of_nonneg_left hresidual
    (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))

/-- For the TeX first-step schedule, the initial Gaussian residual cap gives
the stated `sqrt(r) Lambda sqrt(log log n) / sqrt(n)` amplitude displacement. -/
theorem initializationFirstKick_outputAmplitude_displacement_norm_le_of_gaussianResidualCap
    {n r : ℕ} (hn : n ≠ 0) (z : InitializationCoordinate n r → ℝ)
    (target : RealTrigPolynomial) (expansion residualConstant : ℝ)
    (hexpansion : 0 ≤ expansion) (hconstant : 0 ≤ residualConstant)
    (hloglog : 0 ≤ Real.log (Real.log (n : ℝ)))
    (hresidual : ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
      target.continuous_eval‖ ≤
        residualConstant * Real.sqrt (Real.log (Real.log (n : ℝ)))) :
    ‖(EuclideanSpace.equiv (Fin n) ℝ).symm
        ((simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2
            target.eval) (etaKick n r expansion)).outputAmplitude -
          (decodeInitialization z).2.outputAmplitude)‖ ≤
      Real.sqrt (r : ℝ) * expansion * residualConstant *
        Real.sqrt (Real.log (Real.log (n : ℝ))) / Real.sqrt (n : ℝ) := by
  have hgeneric := initializationFirstKick_outputAmplitude_displacement_norm_le_of_residualCap
    hn z target (etaKick n r expansion)
      (residualConstant * Real.sqrt (Real.log (Real.log (n : ℝ)))) hresidual
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hrate : 0 ≤ etaKick n r expansion := by
    unfold etaKick
    positivity
  have hsqrt_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.2 hnReal).ne'
  have hsquare : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := by
    nlinarith [Real.sq_sqrt hnReal.le]
  have hrootRate : Real.sqrt (n : ℝ) / (n : ℝ) =
      (Real.sqrt (n : ℝ))⁻¹ := by
    apply (div_eq_iff (ne_of_gt hnReal)).2
    field_simp [hsqrt_ne]
    nlinarith [hsquare]
  have hrateScale : etaKick n r expansion * Real.sqrt (n : ℝ) =
      Real.sqrt (r : ℝ) * expansion / Real.sqrt (n : ℝ) := by
    unfold etaKick
    calc
      (Real.sqrt (r : ℝ) * expansion / (n : ℝ)) * Real.sqrt (n : ℝ) =
          Real.sqrt (r : ℝ) * expansion *
            (Real.sqrt (n : ℝ) / (n : ℝ)) := by ring
      _ = Real.sqrt (r : ℝ) * expansion * (Real.sqrt (n : ℝ))⁻¹ := by
        rw [hrootRate]
      _ = Real.sqrt (r : ℝ) * expansion / Real.sqrt (n : ℝ) := by ring
  calc
    ‖(EuclideanSpace.equiv (Fin n) ℝ).symm
        ((simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2
            target.eval) (etaKick n r expansion)).outputAmplitude -
          (decodeInitialization z).2.outputAmplitude)‖ ≤
        |etaKick n r expansion| * Real.sqrt (n : ℝ) *
          (residualConstant * Real.sqrt (Real.log (Real.log (n : ℝ)))) := hgeneric
    _ = Real.sqrt (r : ℝ) * expansion * residualConstant *
        Real.sqrt (Real.log (Real.log (n : ℝ))) / Real.sqrt (n : ℝ) := by
      rw [abs_of_nonneg hrate]
      rw [show etaKick n r expansion * Real.sqrt (n : ℝ) =
          Real.sqrt (r : ℝ) * expansion / Real.sqrt (n : ℝ) from hrateScale]
      ring

end

end MMNNTrain
