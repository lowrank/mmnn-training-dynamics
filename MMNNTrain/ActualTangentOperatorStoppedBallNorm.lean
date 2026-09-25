import MMNNTrain.ActualTangentOperatorFeatureDrift
import MMNNTrain.StoppedBallTangentCertificate
import MMNNTrain.L2TangentCoordinateEnergy

/-!
# Actual tangent-operator norm from the stopped-ball diagonal envelope

The full unnormalized population tangent operator is a finite sum of
rank-one source-`L²` features.  Its trace bound is the source integral of
the literal pointwise tangent-kernel diagonal.  Thus the existing spatial
diagonal envelope also controls its operator norm, with no coordinate-count
loss.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

private theorem norm_sq_tangentCoordinateFeatureL2_eq_integral
    {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) (c : TangentCoordinate n r) :
    ‖tangentCoordinateFeatureL2 fixed parameters c‖ ^ 2 =
      ∫ x, tangentCoordinateFeature fixed parameters c x ^ 2
        ∂normalizedIntervalMeasure := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [tangentCoordinateFeatureL2_coeFn_ae fixed parameters c] with x hx
  rw [hx, Real.inner_apply]
  ring

private theorem sum_sq_tangentCoordinateFeature_eq_tangentKernel_diagonal
    {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) (x : ℝ) :
    (∑ c, tangentCoordinateFeature fixed parameters c x ^ 2) =
      tangentKernel fixed parameters x x := by
  rw [sum_tangentCoordinate_expand]
  simp [tangentKernel, trainableInner, tangentCoordinateFeature,
    tangentFeatureCoordinateValue, pow_two]

/-- The diagonal kernel envelope bounds the norm of the literal full
unnormalized population tangent operator at every point of a stopped ball. -/
theorem norm_populationL2TangentOperator_le_stoppedBallEnvelope
    {n r : ℕ} (fixed : FixedParameters n r)
    (center parameters : TrainableParameters n r) (hn : n ≠ 0) (radius : ℝ)
    (hball : trainableEuclideanDistance center parameters ≤ radius) :
    ‖populationL2TangentOperator fixed parameters‖ ≤
      stoppedBallTangentKernelDiagonalEnvelope fixed center radius := by
  let _ : IsFiniteMeasure normalizedIntervalMeasure :=
    ⟨by rw [normalizedIntervalMeasure_univ]; norm_num⟩
  let φ := tangentCoordinateFeatureL2 fixed parameters
  let f : TangentCoordinate n r → ℝ → ℝ := fun c x ↦
    tangentCoordinateFeature fixed parameters c x ^ 2
  have hfint (c : TangentCoordinate n r) : Integrable (f c) normalizedIntervalMeasure := by
    change Integrable (fun x ↦ tangentCoordinateFeature fixed parameters c x ^ 2)
      normalizedIntervalMeasure
    rw [normalizedIntervalMeasure]
    exact ((continuous_tangentCoordinateFeature fixed parameters c).pow 2).integrableOn_Icc
      |>.smul_measure (by norm_num)
  have hsumint : Integrable (fun x ↦ ∑ c, f c x) normalizedIntervalMeasure :=
    integrable_finsetSum _ (fun c _ ↦ hfint c)
  have hpoint (x : ℝ) : (∑ c, f c x) ≤
      stoppedBallTangentKernelDiagonalEnvelope fixed center radius := by
    rw [show (∑ c, f c x) = tangentKernel fixed parameters x x by
      exact sum_sq_tangentCoordinateFeature_eq_tangentKernel_diagonal fixed parameters x]
    exact tangentKernel_diagonal_le_stoppedBallEnvelope fixed center parameters
      radius x hball
  rw [populationL2TangentOperator_eq_finiteRankL2EnergyOperator fixed parameters hn]
  calc
    ‖finiteRankL2EnergyOperator normalizedIntervalMeasure φ‖ ≤
        ∑ c, ‖φ c‖ ^ 2 :=
      norm_finiteRankL2EnergyOperator_le_sum_norm_sq normalizedIntervalMeasure φ
    _ = ∑ c, ∫ x, f c x ∂normalizedIntervalMeasure := by
      apply Finset.sum_congr rfl
      intro c _
      exact norm_sq_tangentCoordinateFeatureL2_eq_integral fixed parameters c
    _ = ∫ x, ∑ c, f c x ∂normalizedIntervalMeasure := by
      rw [integral_finsetSum Finset.univ (by intro c _; exact hfint c)]
    _ ≤ ∫ _x, stoppedBallTangentKernelDiagonalEnvelope fixed center radius
        ∂normalizedIntervalMeasure := by
      exact integral_mono hsumint (integrable_const _) hpoint
    _ = stoppedBallTangentKernelDiagonalEnvelope fixed center radius := by
      rw [integral_const]
      rw [show normalizedIntervalMeasure.real Set.univ = 1 by
        change (normalizedIntervalMeasure Set.univ).toReal = 1
        rw [normalizedIntervalMeasure_univ]
        norm_num]
      ring

#print axioms norm_populationL2TangentOperator_le_stoppedBallEnvelope

end

end MMNNTrain
