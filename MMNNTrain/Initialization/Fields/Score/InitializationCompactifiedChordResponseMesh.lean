import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedChordFullMesh

/-!
The deterministic source-response mesh transfer for compactified first-kick sections.

A uniform `L²` bound on the finitely many hidden-response components makes
section perturbations into Euclidean source-response perturbations.  This is
only a pathwise Hilbert-space estimate: it supplies the future finite-net
covering hypothesis but makes no Gaussian or probability assertion.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- If each hidden-response component has `L²` norm at most `C`, then its
Euclidean source response is `sqrt r * C`-Lipschitz in the test section. -/
theorem norm_sub_sourceAmplitudeHiddenResponseSectionEuclideanPostcompose_le
    {r : ℕ} (v w : Lp ℝ 2 normalizedIntervalMeasure) (f : InitialAmplitudeL2HilbertField r)
    {C : ℝ} (hC : 0 ≤ C) (hresponse : ∀ i, ‖f (some i)‖ ≤ C) :
    ‖sourceAmplitudeHiddenResponseSectionEuclideanPostcompose v f -
        sourceAmplitudeHiddenResponseSectionEuclideanPostcompose w f‖ ≤
      Real.sqrt (r : ℝ) * C * ‖v - w‖ := by
  have hcoordinate (i : Fin r) :
      ‖(sourceAmplitudeHiddenResponseSectionEuclideanPostcompose v f -
          sourceAmplitudeHiddenResponseSectionEuclideanPostcompose w f) i‖ ≤ ‖v - w‖ * C := by
    change ‖inner ℝ v (f (some i)) - inner ℝ w (f (some i))‖ ≤ ‖v - w‖ * C
    rw [← inner_sub_left]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hresponse i) (norm_nonneg _))
  have hnormsq :
      ‖sourceAmplitudeHiddenResponseSectionEuclideanPostcompose v f -
          sourceAmplitudeHiddenResponseSectionEuclideanPostcompose w f‖ ^ 2 ≤
        (r : ℝ) * (‖v - w‖ * C) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      ∑ i, ‖(sourceAmplitudeHiddenResponseSectionEuclideanPostcompose v f -
          sourceAmplitudeHiddenResponseSectionEuclideanPostcompose w f) i‖ ^ 2 ≤
          ∑ _ : Fin r, (‖v - w‖ * C) ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        exact pow_le_pow_left₀ (norm_nonneg _) (hcoordinate i) 2
      _ = (r : ℝ) * (‖v - w‖ * C) ^ 2 := by
        simp [mul_comm]
  have hright : 0 ≤ Real.sqrt (r : ℝ) * C * ‖v - w‖ := by positivity
  have hsqrt : Real.sqrt (r : ℝ) ^ 2 = (r : ℝ) := by
    exact Real.sq_sqrt (by positivity)
  nlinarith [norm_nonneg
    (sourceAmplitudeHiddenResponseSectionEuclideanPostcompose v f -
      sourceAmplitudeHiddenResponseSectionEuclideanPostcompose w f)]

/-- The explicit compactified-section mesh transfers to the corresponding
source response under a uniform `L²` hidden-response envelope. -/
theorem norm_sub_sourceAmplitudeResidualWeightedCompactifiedChordResponse_le_full_mesh
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (fixed : FixedParameters n r) (x y x' y' : ℝ) (htarget : Continuous target)
    (f : InitialAmplitudeL2HilbertField r) {C R : ℝ} (hC : 0 ≤ C)
    (hresponse : ∀ i, ‖f (some i)‖ ≤ C) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1) (hR : 0 ≤ R)
    (hresidual : ∀ z, |initialResidualOffset e target z| ≤ R) :
    ‖sourceAmplitudeHiddenResponseSectionEuclideanPostcompose
          (initialHiddenKickResidualWeightedCompactifiedChordSectionL2 e target fixed x y htarget) f -
        sourceAmplitudeHiddenResponseSectionEuclideanPostcompose
          (initialHiddenKickResidualWeightedCompactifiedChordSectionL2 e target fixed x' y' htarget)
          f‖ ≤
      Real.sqrt (r : ℝ) * C * (R * (|x - x'| + |y - y'|)) := by
  calc
    ‖sourceAmplitudeHiddenResponseSectionEuclideanPostcompose
          (initialHiddenKickResidualWeightedCompactifiedChordSectionL2 e target fixed x y htarget) f -
        sourceAmplitudeHiddenResponseSectionEuclideanPostcompose
          (initialHiddenKickResidualWeightedCompactifiedChordSectionL2 e target fixed x' y' htarget)
          f‖ ≤
        Real.sqrt (r : ℝ) * C *
          ‖initialHiddenKickResidualWeightedCompactifiedChordSectionL2 e target fixed x y htarget -
            initialHiddenKickResidualWeightedCompactifiedChordSectionL2 e target fixed x' y' htarget‖ :=
      norm_sub_sourceAmplitudeHiddenResponseSectionEuclideanPostcompose_le
        (initialHiddenKickResidualWeightedCompactifiedChordSectionL2 e target fixed x y htarget)
        (initialHiddenKickResidualWeightedCompactifiedChordSectionL2 e target fixed x' y' htarget)
        f hC hresponse
    _ ≤ Real.sqrt (r : ℝ) * C * (R * (|x - x'| + |y - y'|)) := by
      apply mul_le_mul_of_nonneg_left
      · exact norm_sub_initialHiddenKickResidualWeightedCompactifiedChordSectionL2_le_full_mesh
          e target fixed x y x' y' htarget hn hfrequency hR hresidual
      · exact mul_nonneg (Real.sqrt_nonneg _) hC

end

end MMNNTrain
