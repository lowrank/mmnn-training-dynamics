import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryBounds
import MMNNTrain.Dynamics.StoppedPath.StoppedBallTangentCertificate

/-!
Output and residual envelopes on a genuine Euclidean/Frobenius ball about a
decoded full-entry initialization.  Only the output block moves in these
estimates; the nonlinear hidden parameters need no coordinatewise bound.
-/

namespace MMNNTrain

noncomputable section

/-- One output-bias coordinate changes by at most the Euclidean/Frobenius distance. -/
theorem abs_outputBias_sub_le_trainableEuclideanDistance
    {n r : ℕ} (center parameters : TrainableParameters n r) :
    |parameters.outputBias - center.outputBias| ≤ trainableEuclideanDistance center parameters := by
  rw [trainableEuclideanDistance_eq_sqrt_trainableDistanceSq]
  apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).1
  rw [sq_abs, Real.sq_sqrt (trainableDistanceSq_nonneg center parameters)]
  unfold trainableDistanceSq
  have hAmplitude : 0 ≤ ∑ k,
      (parameters.outputAmplitude k - center.outputAmplitude k) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hHiddenBias : 0 ≤ ∑ i, (parameters.hiddenBias i - center.hiddenBias i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hHiddenWeight : 0 ≤ ∑ i, ∑ j,
      (parameters.hiddenWeight i j - center.hiddenWeight i j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  nlinarith

/-- A point in a Euclidean/Frobenius ball has output bias bounded by its center value plus
the ball radius. -/
theorem abs_outputBias_le_of_trainableEuclideanDistance_le
    {n r : ℕ} (center parameters : TrainableParameters n r) (radius : ℝ)
    (hball : trainableEuclideanDistance center parameters ≤ radius) :
    |parameters.outputBias| ≤ |center.outputBias| + radius := by
  calc
    |parameters.outputBias| =
        |(parameters.outputBias - center.outputBias) + center.outputBias| := by
      congr 1
      ring
    _ ≤ |parameters.outputBias - center.outputBias| + |center.outputBias| := abs_add_le _ _
    _ ≤ trainableEuclideanDistance center parameters + |center.outputBias| :=
      add_le_add (abs_outputBias_sub_le_trainableEuclideanDistance center parameters) le_rfl
    _ ≤ radius + |center.outputBias| := add_le_add_left hball _
    _ = |center.outputBias| + radius := by ring

/-- Full entry transfers the output-bias cap to every point in the stated stopped ball. -/
theorem fullEntryEvent_abs_outputBias_le_of_trainableEuclideanDistance_le
    {n r : ℕ} (B A W H radius : ℝ) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H) (parameters : TrainableParameters n r)
    (hball : trainableEuclideanDistance (decodeInitialization z).2 parameters ≤ radius) :
    |parameters.outputBias| ≤ B + radius := by
  calc
    |parameters.outputBias| ≤ |(decodeInitialization z).2.outputBias| + radius :=
      abs_outputBias_le_of_trainableEuclideanDistance_le (decodeInitialization z).2 parameters
        radius hball
    _ ≤ B + radius := add_le_add_left
      (fullEntryEvent_decoded_outputBlock_bounds B A W H z hz).1 radius

/-- Full entry transfers every output-amplitude cap to the stopped ball. -/
theorem fullEntryEvent_abs_outputAmplitude_le_of_trainableEuclideanDistance_le
    {n r : ℕ} (B A W H radius : ℝ) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H) (parameters : TrainableParameters n r)
    (hball : trainableEuclideanDistance (decodeInitialization z).2 parameters ≤ radius)
    (k : Fin n) :
    |parameters.outputAmplitude k| ≤ A + radius := by
  calc
    |parameters.outputAmplitude k| ≤ |(decodeInitialization z).2.outputAmplitude k| + radius :=
      abs_outputAmplitude_le_of_trainableEuclideanDistance_le (decodeInitialization z).2
        parameters radius hball k
    _ ≤ A + radius := add_le_add_left
      ((fullEntryEvent_decoded_outputBlock_bounds B A W H z hz).2 k) radius

/-- The transferred coordinatewise amplitude bounds sum to the literal width factor. -/
theorem fullEntryEvent_sum_abs_outputAmplitude_le_of_trainableEuclideanDistance_le
    {n r : ℕ} (B A W H radius : ℝ) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H) (parameters : TrainableParameters n r)
    (hball : trainableEuclideanDistance (decodeInitialization z).2 parameters ≤ radius) :
    ∑ k, |parameters.outputAmplitude k| ≤ (n : ℝ) * (A + radius) := by
  calc
    ∑ k, |parameters.outputAmplitude k| ≤ ∑ _k : Fin n, (A + radius) := by
      apply Finset.sum_le_sum
      intro k _
      exact fullEntryEvent_abs_outputAmplitude_le_of_trainableEuclideanDistance_le
        B A W H radius z hz parameters hball k
    _ = (n : ℝ) * (A + radius) := by
      simp
      ring

/-- The full-entry output block gives a pointwise network envelope throughout the stopped ball. -/
theorem fullEntryEvent_abs_network_le_of_trainableEuclideanDistance_le
    {n r : ℕ} (B A W H radius : ℝ) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H) (parameters : TrainableParameters n r)
    (hball : trainableEuclideanDistance (decodeInitialization z).2 parameters ≤ radius) (x : ℝ) :
    |network (decodeInitialization z).1 parameters x| ≤ B + radius + (n : ℝ) * (A + radius) := by
  calc
    |network (decodeInitialization z).1 parameters x| ≤
        |parameters.outputBias| + ∑ k, |parameters.outputAmplitude k| :=
      abs_network_le_outputBias_add_amplitudeSum (decodeInitialization z).1 parameters x
    _ ≤ (B + radius) + (n : ℝ) * (A + radius) :=
      add_le_add
        (fullEntryEvent_abs_outputBias_le_of_trainableEuclideanDistance_le
          B A W H radius z hz parameters hball)
        (fullEntryEvent_sum_abs_outputAmplitude_le_of_trainableEuclideanDistance_le
          B A W H radius z hz parameters hball)

/-- The full-entry output block gives the explicit residual cap throughout the stopped ball. -/
theorem fullEntryEvent_abs_residual_le_of_trainableEuclideanDistance_le
    {n r : ℕ} (B A W H radius : ℝ) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H) (parameters : TrainableParameters n r)
    (hball : trainableEuclideanDistance (decodeInitialization z).2 parameters ≤ radius)
    (target : RealTrigPolynomial) (x : ℝ) :
    |residual (decodeInitialization z).1 parameters target.eval x| ≤
      B + radius + (n : ℝ) * (A + radius) + target.coefficientSum := by
  calc
    |residual (decodeInitialization z).1 parameters target.eval x| ≤
        |parameters.outputBias| + ∑ k, |parameters.outputAmplitude k| +
          (∑ k, ‖target.cosine k‖) + ∑ k, ‖target.sine k‖ :=
      abs_residual_trig_le_outputBias_add_amplitudeSum_add_coefficientSum
        (decodeInitialization z).1 parameters target x
    _ = (|parameters.outputBias| + ∑ k, |parameters.outputAmplitude k|) +
          target.coefficientSum := by
      unfold RealTrigPolynomial.coefficientSum
      ring
    _ ≤ (B + radius + (n : ℝ) * (A + radius)) + target.coefficientSum := by
      exact add_le_add
        (add_le_add
          (fullEntryEvent_abs_outputBias_le_of_trainableEuclideanDistance_le
            B A W H radius z hz parameters hball)
          (fullEntryEvent_sum_abs_outputAmplitude_le_of_trainableEuclideanDistance_le
            B A W H radius z hz parameters hball))
        le_rfl
    _ = B + radius + (n : ℝ) * (A + radius) + target.coefficientSum := by ring

end

end MMNNTrain
