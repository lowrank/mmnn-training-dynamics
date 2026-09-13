import MMNNTrain.InitializationSourceAmplitudeFiveMinorFiniteNet

/-!
Restricted finite-net form of the source-amplitude five-minor bound.

A pathwise source-amplitude envelope generally holds only on a selected set of
amplitude samples.  This lemma keeps that restriction explicit: the complement
of the selected set is charged directly, and the existing finite-net
five-minor estimate is used without any new Gaussian argument.  In
particular, this is not an adaptive or conditional small-ball statement.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real

noncomputable section

/-- If a source-amplitude finite net covers the response family only on an
amplitude-sample set `E`, the global small-ball event is bounded by the mass of
`Eᶜ` plus the usual finite-net five-minor bound.  No measurability assumption
on `E` is needed for this outer-measure inequality. -/
theorem measure_exists_norm_le_of_restricted_sourceAmplitude_fiveMinor_finite_net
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
      {z | ∃ k, ‖sourceAmplitudeHiddenResponseSectionEuclideanPostcompose (v k)
        (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z))‖ ≤ u} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) Eᶜ +
        ∑ _ : ι,
          (ENNReal.ofReal ((√(2 * Real.pi) * σ)⁻¹) *
            ENNReal.ofReal (2 * (u + δ))) ^ 5 := by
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
        (ENNReal.ofReal ((√(2 * Real.pi) * σ)⁻¹) *
          ENNReal.ofReal (2 * (u + δ))) ^ 5 := by
    exact
      measure_exists_norm_le_of_finite_sourceAmplitudeHiddenResponseSectionEuclidean_of_fiveAdjointCovarianceMinor_eq_diagonal
        hn e (fun i ↦ v (net i)) a d ha_norm hminor hσ hlower
  change P smallBall ≤ P Eᶜ + _
  calc
    P smallBall ≤ P (Eᶜ ∪ netSmallBall) := by
      apply measure_mono
      intro z hz
      by_cases hzE : z ∈ E
      · rcases hz with ⟨k, hk⟩
        rcases hcover k z hzE with ⟨i, hi⟩
        right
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
      · exact Or.inl hzE
    _ ≤ P Eᶜ + P netSmallBall := measure_union_le _ _
    _ ≤ P Eᶜ +
        ∑ _ : ι,
          (ENNReal.ofReal ((√(2 * Real.pi) * σ)⁻¹) *
            ENNReal.ofReal (2 * (u + δ))) ^ 5 := add_le_add (le_refl _) hnet

end

end MMNNTrain
