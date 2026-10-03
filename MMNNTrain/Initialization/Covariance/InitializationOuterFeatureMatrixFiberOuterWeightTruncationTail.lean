import MMNNTrain.Initialization.ProbabilityBounds.InitializationMaxTails
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberDirectTaylorTruncation

/-!
The explicit outer-weight row cap on the complete-row product fiber.

This is the probabilistic half of a usable direct-Taylor truncation: rejecting
a row whose outer-weight coordinate exceeds `W` has the existing Gaussian
finite-union charge.  A separate common-environment bound is still required
to turn this cap into a Taylor-correlation envelope.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The bad set for one phase/outer-weight row: one weight coordinate reaches
the prescribed cap. -/
def outerFeatureMatrixFiberOuterWeightRowBadSet (r : ℕ) (W : ℝ) :
    Set (ℝ × (Fin r → ℝ)) :=
  ⋃ i, {p | W ≤ |p.2 i|}

/-- Membership in the fiber row bad set is exactly an excessive outer-weight
coordinate. -/
theorem mem_outerFeatureMatrixFiberOuterWeightRowBadSet_iff (r : ℕ) (W : ℝ)
    (p : ℝ × (Fin r → ℝ)) :
    p ∈ outerFeatureMatrixFiberOuterWeightRowBadSet r W ↔
      ∃ i : Fin r, W ≤ |p.2 i| := by
  simp only [outerFeatureMatrixFiberOuterWeightRowBadSet, Set.mem_iUnion,
    Set.mem_ofPred_eq]

/-- The fiber outer-weight row bad set is Borel. -/
theorem measurableSet_outerFeatureMatrixFiberOuterWeightRowBadSet (r : ℕ) (W : ℝ) :
    MeasurableSet (outerFeatureMatrixFiberOuterWeightRowBadSet r W) := by
  unfold outerFeatureMatrixFiberOuterWeightRowBadSet
  apply MeasurableSet.iUnion
  intro i
  exact measurableSet_Ici.preimage
    (((measurable_pi_apply i).comp measurable_snd).norm)

/-- The retained outer-weight row set is the complement of the explicit
Gaussian tail event. -/
def outerFeatureMatrixFiberOuterWeightRowGoodSet (r : ℕ) (W : ℝ) :
    Set (ℝ × (Fin r → ℝ)) :=
  (outerFeatureMatrixFiberOuterWeightRowBadSet r W)ᶜ

/-- The retained outer-weight row set is Borel. -/
theorem measurableSet_outerFeatureMatrixFiberOuterWeightRowGoodSet (r : ℕ) (W : ℝ) :
    MeasurableSet (outerFeatureMatrixFiberOuterWeightRowGoodSet r W) := by
  unfold outerFeatureMatrixFiberOuterWeightRowGoodSet
  exact (measurableSet_outerFeatureMatrixFiberOuterWeightRowBadSet r W).compl

/-- Under the literal law of one complete outer row, the outer-weight cap has
the existing finite Gaussian union bound. -/
theorem measureReal_outerFeatureMatrixFiberOuterWeightRowBadSet_le
    (n r : ℕ) (k : Fin n) {W : ℝ} (hW : 0 ≤ W) :
    ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (initializationOuterFeatureRowPair n r k)).real
      (outerFeatureMatrixFiberOuterWeightRowBadSet r W) ≤
      ∑ _i : Fin r, 2 * Real.exp (-W ^ 2 /
        (2 * (outerWeightVariance r : ℝ))) := by
  rw [map_measureReal_apply]
  · have hpreimage : (initializationOuterFeatureRowPair n r k) ⁻¹'
        outerFeatureMatrixFiberOuterWeightRowBadSet r W =
        outerWeightRowAbsTailEvent n r k W := by
      ext z
      simp only [Set.mem_preimage, mem_outerFeatureMatrixFiberOuterWeightRowBadSet_iff,
        mem_outerWeightRowAbsTailEvent_iff, initializationOuterFeatureRowPair,
        initializationOuterWeightRowVector]
    rw [hpreimage]
    exact initialization_outerWeight_row_absTail_measure_le n r k hW
  · exact (measurable_pi_apply _).prodMk
      (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)
  · exact measurableSet_outerFeatureMatrixFiberOuterWeightRowBadSet r W

/-- The complete-row product-fiber event that some outer-weight row is
discarded by the cap. -/
def outerFeatureMatrixFiberOuterWeightTruncationBadEvent {n r : ℕ} (W : ℝ) :
    Set (Fin n → ℝ × (Fin r → ℝ)) :=
  RealTrigPolynomial.outerFeatureMatrixFiberDirectTaylorTruncationBadEvent
    (outerFeatureMatrixFiberOuterWeightRowGoodSet r W)

/-- The outer-weight truncation event is the finite union of its coordinate
row bad events. -/
theorem outerFeatureMatrixFiberOuterWeightTruncationBadEvent_eq_iUnion
    {n r : ℕ} (W : ℝ) :
    outerFeatureMatrixFiberOuterWeightTruncationBadEvent (n := n) (r := r) W =
      ⋃ k, (Function.eval k) ⁻¹'
        outerFeatureMatrixFiberOuterWeightRowBadSet r W := by
  ext rows
  simp only [outerFeatureMatrixFiberOuterWeightTruncationBadEvent,
    RealTrigPolynomial.outerFeatureMatrixFiberDirectTaylorTruncationBadEvent,
    outerFeatureMatrixFiberOuterWeightRowGoodSet, Set.mem_ofPred_eq,
    Set.mem_iUnion, Set.mem_preimage, Set.mem_compl_iff,
    not_not]

/-- The full complete-row truncation failure has the explicit width times
row-cap Gaussian union bound. -/
theorem measureReal_outerFeatureMatrixFiberOuterWeightTruncationBadEvent_le
    {n r : ℕ} {W : ℝ} (hW : 0 ≤ W) :
    (outerFeatureMatrixFiberRowMeasure n r).real
      (outerFeatureMatrixFiberOuterWeightTruncationBadEvent (n := n) (r := r) W) ≤
      ∑ _k : Fin n, ∑ _i : Fin r,
        2 * Real.exp (-W ^ 2 / (2 * (outerWeightVariance r : ℝ))) := by
  let ν : Fin n → Measure (ℝ × (Fin r → ℝ)) := fun k ↦
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (initializationOuterFeatureRowPair n r k)
  let _ : ∀ k : Fin n, IsProbabilityMeasure (ν k) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let μ : Measure (Fin n → ℝ × (Fin r → ℝ)) := Measure.pi ν
  let bad : Set (ℝ × (Fin r → ℝ)) := outerFeatureMatrixFiberOuterWeightRowBadSet r W
  have hbad : MeasurableSet bad := measurableSet_outerFeatureMatrixFiberOuterWeightRowBadSet r W
  have heval (k : Fin n) :
      μ.real ((Function.eval k) ⁻¹' bad) = (ν k).real bad := by
    calc
      μ.real ((Function.eval k) ⁻¹' bad) =
          (μ.map (Function.eval k)).real bad := by
        symm
        exact map_measureReal_apply (measurable_pi_apply k) hbad
      _ = (ν k).real bad := by
        rw [(measurePreserving_eval ν k).map_eq]
  change μ.real (outerFeatureMatrixFiberOuterWeightTruncationBadEvent W) ≤ _
  rw [outerFeatureMatrixFiberOuterWeightTruncationBadEvent_eq_iUnion]
  calc
    μ.real (⋃ k, (Function.eval k) ⁻¹' bad) ≤
        ∑ k, μ.real ((Function.eval k) ⁻¹' bad) :=
      measureReal_iUnion_fintype_le (fun k : Fin n ↦ (Function.eval k) ⁻¹' bad)
    _ = ∑ k, (ν k).real bad := by
      apply Finset.sum_congr rfl
      intro k _
      exact heval k
    _ ≤ ∑ _k : Fin n, ∑ _i : Fin r,
        2 * Real.exp (-W ^ 2 / (2 * (outerWeightVariance r : ℝ))) := by
      apply Finset.sum_le_sum
      intro k _
      exact measureReal_outerFeatureMatrixFiberOuterWeightRowBadSet_le n r k hW

end

end MMNNTrain
