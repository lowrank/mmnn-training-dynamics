import MMNNTrain.InitializationSourceAmplitudeFiveMinorRestrictedFiniteNet

/-!
Good-set finite-net small balls for the source-amplitude field.

This is the intersection form of the restricted finite-net reduction.  It
charges no complement mass because the event is already intersected with the
set on which the pathwise mesh cover is available.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real

noncomputable section

local notation "finiteSourceFiveMinorSmallBall" =>
  measure_exists_norm_le_of_finite_sourceAmplitudeHiddenResponseSectionEuclidean_of_fiveAdjointCovarianceMinor_eq_diagonal

/-- On the amplitude-sample set where the source-amplitude mesh cover holds,
the endpoint small-ball event has only the finite five-minor charge. -/
theorem measure_inter_exists_norm_le_of_restricted_sourceAmplitude_fiveMinor_finite_net
    {ι κ : Type*} {n r : ℕ} [Fintype ι] (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (v : κ → Lp ℝ 2 normalizedIntervalMeasure) (net : ι → κ)
    (a : ι → Fin 5 → EuclideanSpace ℝ (Fin r)) (d : ι → Fin 5 → ℝ)
    (ha_norm : ∀ i j, ‖a i j‖ ≤ 1)
    (hminor : ∀ i, fiveAdjointCovarianceMinor
      (Real.sqrt (1 / 3 : ℝ) •
        (sourceAmplitudeHiddenResponseSectionEuclideanPostcompose (v (net i))).comp
          (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e)).toLinearMap (a i) =
        Matrix.diagonal (d i))
    {σ u δ : ℝ} (hσ : 0 < σ) (hlower : ∀ i j, σ ^ 2 ≤ d i j)
    (E : Set (InitializationCoordinate n r → ℝ))
    (hcover : ∀ k z, z ∈ E → ∃ i,
      ‖sourceAmplitudeHiddenResponseSectionEuclideanPostcompose (v k)
          (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z)) -
        sourceAmplitudeHiddenResponseSectionEuclideanPostcompose (v (net i))
          (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z))‖ ≤ δ) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      ({z | ∃ k, ‖sourceAmplitudeHiddenResponseSectionEuclideanPostcompose (v k)
        (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z))‖ ≤ u} ∩ E) ≤
      ∑ _ : ι,
        (ENNReal.ofReal ((√(2 * Real.pi) * σ)⁻¹) * ENNReal.ofReal (2 * (u + δ))) ^ 5 := by
  let P : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let smallBall : Set (InitializationCoordinate n r → ℝ) :=
    {z | ∃ k, ‖sourceAmplitudeHiddenResponseSectionEuclideanPostcompose (v k)
      (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z))‖ ≤ u}
  let netSmallBall : Set (InitializationCoordinate n r → ℝ) :=
    {z | ∃ i, ‖sourceAmplitudeHiddenResponseSectionEuclideanPostcompose (v (net i))
      (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z))‖ ≤ u + δ}
  have hnet : P netSmallBall ≤
      ∑ _ : ι,
        (ENNReal.ofReal ((√(2 * Real.pi) * σ)⁻¹) * ENNReal.ofReal (2 * (u + δ))) ^ 5 := by
    exact
      finiteSourceFiveMinorSmallBall hn e (fun i ↦ v (net i)) a d ha_norm hminor hσ hlower
  change P (smallBall ∩ E) ≤ _
  calc
    P (smallBall ∩ E) ≤ P netSmallBall := by
      apply measure_mono
      intro z hz
      rcases hz with ⟨⟨k, hk⟩, hzE⟩
      rcases hcover k z hzE with ⟨i, hi⟩
      refine ⟨i, ?_⟩
      calc
        ‖sourceAmplitudeHiddenResponseSectionEuclideanPostcompose (v (net i))
            (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z))‖ =
            ‖(sourceAmplitudeHiddenResponseSectionEuclideanPostcompose (v (net i))
                (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
                  (initializationStandardizedOutputAmplitudeEuclideanVector n r z)) -
              sourceAmplitudeHiddenResponseSectionEuclideanPostcompose (v k)
                (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
                  (initializationStandardizedOutputAmplitudeEuclideanVector n r z))) +
              sourceAmplitudeHiddenResponseSectionEuclideanPostcompose (v k)
                (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
                  (initializationStandardizedOutputAmplitudeEuclideanVector n r z))‖ := by
              rw [sub_add_cancel]
        _ ≤ ‖sourceAmplitudeHiddenResponseSectionEuclideanPostcompose (v (net i))
              (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
                (initializationStandardizedOutputAmplitudeEuclideanVector n r z)) -
            sourceAmplitudeHiddenResponseSectionEuclideanPostcompose (v k)
              (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
                (initializationStandardizedOutputAmplitudeEuclideanVector n r z))‖ +
            ‖sourceAmplitudeHiddenResponseSectionEuclideanPostcompose (v k)
              (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
                (initializationStandardizedOutputAmplitudeEuclideanVector n r z))‖ :=
              norm_add_le _ _
        _ = ‖sourceAmplitudeHiddenResponseSectionEuclideanPostcompose (v k)
              (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
                (initializationStandardizedOutputAmplitudeEuclideanVector n r z)) -
            sourceAmplitudeHiddenResponseSectionEuclideanPostcompose (v (net i))
              (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
                (initializationStandardizedOutputAmplitudeEuclideanVector n r z))‖ +
            ‖sourceAmplitudeHiddenResponseSectionEuclideanPostcompose (v k)
              (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
                (initializationStandardizedOutputAmplitudeEuclideanVector n r z))‖ := by
              rw [norm_sub_rev]
        _ ≤ δ + u := add_le_add hi hk
        _ = u + δ := add_comm _ _
    _ ≤ _ := hnet

end

end MMNNTrain
