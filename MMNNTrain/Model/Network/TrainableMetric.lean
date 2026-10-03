import MMNNTrain.Dynamics.StoppedPath.PostEntryPath
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
The genuine Euclidean/Frobenius metric on the four trainable MMNN blocks.
Flattening into Mathlib's finite Euclidean space imports the metric triangle
inequality without replacing the geometry by an `ℓ¹` surrogate.
-/

namespace MMNNTrain

noncomputable section

/-- One finite coordinate type for the four trainable MMNN blocks. -/
abbrev TrainableCoordinate (n r : ℕ) : Type :=
  Unit ⊕ (Fin n ⊕ (Fin r ⊕ (Fin r × Fin n)))

/-- The coordinate flattening of the trainable MMNN blocks. -/
def trainableCoordinateValue {n r : ℕ} (parameters : TrainableParameters n r) :
    TrainableCoordinate n r → ℝ
  | Sum.inl _ => parameters.outputBias
  | Sum.inr (Sum.inl k) => parameters.outputAmplitude k
  | Sum.inr (Sum.inr (Sum.inl i)) => parameters.hiddenBias i
  | Sum.inr (Sum.inr (Sum.inr (i, j))) => parameters.hiddenWeight i j

/-- The trainable blocks as a finite real Euclidean vector. -/
def trainableEuclideanVector {n r : ℕ} (parameters : TrainableParameters n r) :
    EuclideanSpace ℝ (TrainableCoordinate n r) :=
  WithLp.toLp 2 (trainableCoordinateValue parameters)

/-- The true Euclidean/Frobenius distance on trainable MMNN parameters. -/
def trainableEuclideanDistance {n r : ℕ}
    (u v : TrainableParameters n r) : ℝ :=
  dist (trainableEuclideanVector u) (trainableEuclideanVector v)

/-- Flattening recovers exactly the existing four-block squared distance. -/
theorem trainableEuclideanDistance_eq_sqrt_trainableDistanceSq {n r : ℕ}
    (u v : TrainableParameters n r) :
    trainableEuclideanDistance u v = Real.sqrt (trainableDistanceSq u v) := by
  unfold trainableEuclideanDistance
  rw [EuclideanSpace.dist_eq]
  change Real.sqrt (∑ c : TrainableCoordinate n r,
    dist (trainableCoordinateValue u c) (trainableCoordinateValue v c) ^ 2) = _
  congr 1
  simp only [Fintype.sum_sum_type, trainableCoordinateValue, Real.dist_eq]
  simp only [Fintype.sum_unique, Fintype.sum_prod_type, sq_abs]
  have hBias : (u.outputBias - v.outputBias) ^ 2 =
      (v.outputBias - u.outputBias) ^ 2 := by ring
  have hAmplitude :
      (∑ k, (u.outputAmplitude k - v.outputAmplitude k) ^ 2) =
        ∑ k, (v.outputAmplitude k - u.outputAmplitude k) ^ 2 := by
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hHiddenBias :
      (∑ i, (u.hiddenBias i - v.hiddenBias i) ^ 2) =
        ∑ i, (v.hiddenBias i - u.hiddenBias i) ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hWeight :
      (∑ i, ∑ j, (u.hiddenWeight i j - v.hiddenWeight i j) ^ 2) =
        ∑ i, ∑ j, (v.hiddenWeight i j - u.hiddenWeight i j) ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hBias, hAmplitude, hHiddenBias, hWeight]
  unfold trainableDistanceSq
  ring

/-- The flattened metric obeys the Euclidean triangle inequality. -/
theorem trainableEuclideanDistance_triangle {n r : ℕ}
    (u v w : TrainableParameters n r) :
    trainableEuclideanDistance u w ≤
      trainableEuclideanDistance u v + trainableEuclideanDistance v w :=
  by
    simpa only [trainableEuclideanDistance] using
      (dist_triangle (trainableEuclideanVector u) (trainableEuclideanVector v)
        (trainableEuclideanVector w))

/-- The endpoint displacement of the first `N` post-entry iterates is at
most their accumulated Euclidean/Frobenius path length. -/
theorem ScheduledMMNNRun.trainableEuclideanDistance_postEntry_le_pathLength
    {n r : ℕ} (run : ScheduledMMNNRun n r) (N : ℕ) :
    trainableEuclideanDistance (run.postEntryTrajectory 0)
      (run.postEntryTrajectory N) ≤ run.postEntryPathLength N := by
  induction N with
  | zero =>
      simp only [ScheduledMMNNRun.postEntryPathLength, Finset.range_zero,
        Finset.sum_empty]
      unfold trainableEuclideanDistance
      exact le_of_eq (dist_self _)
  | succ N ih =>
      calc
        trainableEuclideanDistance (run.postEntryTrajectory 0)
            (run.postEntryTrajectory (N + 1)) ≤
            trainableEuclideanDistance (run.postEntryTrajectory 0)
              (run.postEntryTrajectory N) +
              trainableEuclideanDistance (run.postEntryTrajectory N)
                (run.postEntryTrajectory (N + 1)) :=
          trainableEuclideanDistance_triangle _ _ _
        _ ≤ run.postEntryPathLength N +
              trainableEuclideanDistance (run.postEntryTrajectory N)
                (run.postEntryTrajectory (N + 1)) :=
          add_le_add_left ih _
        _ = run.postEntryPathLength N +
              Real.sqrt (trainableDistanceSq (run.postEntryTrajectory N)
                (run.postEntryTrajectory (N + 1))) := by
          rw [trainableEuclideanDistance_eq_sqrt_trainableDistanceSq]
        _ = run.postEntryPathLength (N + 1) := by
          unfold ScheduledMMNNRun.postEntryPathLength
          rw [Finset.sum_range_succ]

end

end MMNNTrain
