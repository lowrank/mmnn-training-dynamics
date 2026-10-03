import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationAmplitudeLinearFields
import MMNNTrain.Dynamics.Schedules.ScheduleParameters

/-!
The exact initialized hidden kick at the manuscript's first-step rate.  This
is a normalization identity only: it imports neither a shell estimate nor a
probability statement.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- At `etaKick`, the normalized-kernel initialized hidden update has the
source coefficient `sqrt r * Lambda` and depends on amplitudes through the
two initial fields. -/
theorem initialHiddenCoordinate_populationGradientStep_etaKick_eq_amplitudeFields
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) {target : ℝ → ℝ}
    (htarget : Continuous target) (hn : n ≠ 0) (expansion x : ℝ) (i : Fin r) :
    hiddenCoordinate (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target)
          (etaKick n r expansion)) i x =
      initialHiddenCoordinateFromEnvironment (nonAmplitudeEnvironmentTuple n r z) i x -
        Real.sqrt (r : ℝ) * expansion *
          ∫ y,
            (initialResidualOffset (nonAmplitudeEnvironmentTuple n r z) target y +
              initialOutputAmplitudeLinearMap (nonAmplitudeEnvironmentTuple n r z) y
                (initializationOutputAmplitudeVector n r z)) *
            initialHiddenResponseLinearMap (nonAmplitudeEnvironmentTuple n r z) i y
              (initializationOutputAmplitudeVector n r z) *
            innerKernel (decodeInitialization z).1 x y
              ∂normalizedIntervalMeasure := by
  rw [hiddenCoordinate_populationGradientStep_eq_integral_innerKernel
    (decodeInitialization z).1 (decodeInitialization z).2 htarget hn
    (etaKick n r expansion) x i]
  rw [← initialHiddenCoordinateFromEnvironment_nonAmplitudeEnvironmentTuple,
    width_mul_etaKick expansion hn]
  refine congrArg (fun q : ℝ =>
    initialHiddenCoordinateFromEnvironment (nonAmplitudeEnvironmentTuple n r z) i x -
      Real.sqrt (r : ℝ) * expansion * q) ?_
  apply integral_congr_ae
  filter_upwards [] with y
  rw [← residual_decodeInitialization_eq_initialResidualOffset_add_amplitudeField]
  rw [initialHiddenResponseLinearMap_apply_nonAmplitudeEnvironmentTuple]

end

end MMNNTrain
