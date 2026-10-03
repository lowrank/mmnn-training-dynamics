import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorConditionalCovarianceMarkov
import MMNNTrain.Initialization.Fields.FrozenResidual.InitializationFrozenResidualCompactifiedChordScoreTail

/-!
The amplitude-covariance adapter for the compactified frozen-residual route.

The existing finite-coordinate Markov event supplies the amplitude-good set
and its explicit complement charge.  On that set, the standard centered-
covariance perturbation bridge reduces the required actual-energy lower bound
to a restricted lower bound for the deterministic reference covariance.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal NNReal Real

noncomputable section

/-- The canonical amplitude-good event for one frozen non-amplitude
environment in the compactified-chord route. -/
def frozenResidualCompactifiedChordAmplitudeCovarianceGoodEvent
    (n r M : ℕ) (radius : ℝ) (e : NonAmplitudeEnvironment n r) :
    Set (InitialAmplitudeEuclideanSpace n) := by
  let _ : FiniteDimensional ℝ
      (frozenHiddenTaylorCosineFeatureSpan n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e))) :=
    finiteDimensional_frozenHiddenTaylorCosineFeatureSpan n r M
      (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
      (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e))
  exact frozenHiddenTaylorConditionalCenteredCosineCoordinateGoodEvent n r M e radius

/-- The canonical amplitude-good event has the dimension-free Markov
complement charge needed by the determinant-event energy tail. -/
theorem measure_frozenResidualCompactifiedChordAmplitudeCovarianceGoodEvent_compl_le
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    {radius : ℝ} (hradius : 0 < radius) :
    ((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
      (initializationStandardizedOutputAmplitudeEuclideanVector n r))
        (frozenResidualCompactifiedChordAmplitudeCovarianceGoodEvent
          n r M radius e)ᶜ ≤
      ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / radius ^ 2) := by
  let _ : FiniteDimensional ℝ
      (frozenHiddenTaylorCosineFeatureSpan n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e))) :=
    finiteDimensional_frozenHiddenTaylorCosineFeatureSpan n r M
      (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
      (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e))
  rw [← ofReal_measureReal]
  simpa only [frozenResidualCompactifiedChordAmplitudeCovarianceGoodEvent] using
    ENNReal.ofReal_le_ofReal
    (measureReal_frozenHiddenTaylorConditionalCenteredCosineCoordinateGoodEvent_compl_le
      n r M hn e hradius)

/-- On the canonical amplitude-good event, a reference-covariance margin
larger by `radius` gives the actual compactified coefficient-energy margin.
This is the exact deterministic adapter for the `hlower` premise of the
determinant-event score theorem. -/
theorem compactifiedChordConditionalCoefficientEnergy_lower_of_mem_covarianceGoodEvent
    {n r M : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial) (x y : ℝ)
    (e : NonAmplitudeEnvironment n r) (xi : InitialAmplitudeEuclideanSpace n)
    {kappa radius : ℝ} (hradius : 0 ≤ radius)
    (hgood : xi ∈ frozenResidualCompactifiedChordAmplitudeCovarianceGoodEvent
      n r M radius e)
    (hreference :
      (kappa + radius) *
          ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target.eval
            (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
            target.continuous_eval
            (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)‖ ^ 2 ≤
        inner ℝ
          (frozenHiddenTaylorConditionalReferenceCosineCovariance n r M e
            (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target.eval
              (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
              target.continuous_eval
              (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)))
          (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target.eval
            (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
            target.continuous_eval
            (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e))) :
    kappa * ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target.eval
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) target.continuous_eval
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)‖ ^ 2 ≤
      compactifiedChordConditionalCoefficientEnergy n r M target x y e xi := by
  let _ : FiniteDimensional ℝ
      (frozenHiddenTaylorCosineFeatureSpan n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e))) :=
    finiteDimensional_frozenHiddenTaylorCosineFeatureSpan n r M
      (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
      (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e))
  let f := frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target.eval
    (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) target.continuous_eval
    (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
  have hperturb :
      ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorCenteredCosineCovariance n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e))
        (EuclideanSpace.equiv (Fin n) ℝ xi)‖ ≤ radius := by
    apply opNorm_frozenHiddenTaylorConditionalCenteredCosineCovariance_le_of_mem_goodEvent
      hn e hradius xi
    simpa only [frozenResidualCompactifiedChordAmplitudeCovarianceGoodEvent] using hgood
  have hactual :=
    frozenHiddenTaylorConditionalCoefficientEnergy_actualReference_sub_opNorm_le
      hn e xi target.eval
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
        target.continuous_eval
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
        radius hperturb
  calc
    kappa * ‖f‖ ^ 2 =
        (kappa + radius) * ‖f‖ ^ 2 - radius * ‖f‖ ^ 2 := by ring
    _ ≤ inner ℝ (frozenHiddenTaylorConditionalReferenceCosineCovariance n r M e f) f -
          radius * ‖f‖ ^ 2 := sub_le_sub_right (by simpa only [f] using hreference) _
    _ ≤ frozenHiddenTaylorConditionalCoefficientEnergy n r M e
          (physicalInitialAmplitudeOfEuclidean xi) target.eval
          (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) := by
      simpa only [f] using hactual
    _ = compactifiedChordConditionalCoefficientEnergy n r M target x y e xi := rfl

/-- The two fibre inputs for the determinant-event score theorem, packaged
with the canonical covariance-good event.  The sole remaining premise is the
restricted deterministic reference-covariance margin on the moving residual. -/
theorem frozenResidualCompactifiedChord_covarianceGood_fiber_inputs
    {n r M : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial) (x y : ℝ)
    (E : Set (NonAmplitudeEnvironment n r)) {kappa radius : ℝ}
    (hradius : 0 < radius)
    (hreference : ∀ e ∈ E, ∀ xi ∈
      frozenResidualCompactifiedChordAmplitudeCovarianceGoodEvent n r M radius e,
      (kappa + radius) *
          ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target.eval
            (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
            target.continuous_eval
            (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)‖ ^ 2 ≤
        inner ℝ
          (frozenHiddenTaylorConditionalReferenceCosineCovariance n r M e
            (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target.eval
              (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
              target.continuous_eval
              (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)))
          (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target.eval
            (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
            target.continuous_eval
            (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e))) :
    (∀ e ∈ E,
      ((initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).map
        (initializationStandardizedOutputAmplitudeEuclideanVector n r))
          (frozenResidualCompactifiedChordAmplitudeCovarianceGoodEvent
            n r M radius e)ᶜ ≤
        ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / radius ^ 2)) ∧
    (∀ e ∈ E, ∀ xi ∈
      frozenResidualCompactifiedChordAmplitudeCovarianceGoodEvent n r M radius e,
      kappa * ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target.eval
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) target.continuous_eval
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)‖ ^ 2 ≤
        compactifiedChordConditionalCoefficientEnergy n r M target x y e xi) := by
  constructor
  · intro e _
    exact measure_frozenResidualCompactifiedChordAmplitudeCovarianceGoodEvent_compl_le
      hn e hradius
  · intro e he xi hxi
    exact compactifiedChordConditionalCoefficientEnergy_lower_of_mem_covarianceGoodEvent
      hn target x y e xi hradius.le hxi (hreference e he xi hxi)

end

end MMNNTrain
