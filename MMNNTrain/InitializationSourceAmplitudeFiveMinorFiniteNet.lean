import MMNNTrain.InitializationSourceAmplitudeFiveMinorSmallBall

/-!
Finite-union and finite-net forms of the source-amplitude five-minor bound.

The hypotheses are deliberately certificates for the selected finite mesh
only: each mesh section supplies five bounded test covectors, a diagonal
adjoint covariance minor, and a common diagonal floor.  The conclusion is a
literal union bound.  No singular values, continuity of singular values, or
choice of a minor is used here.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real

noncomputable section

/-- A finite family of source hidden-response sections with certified
five-coordinate covariance minors satisfies the literal finite-union
small-ball bound. -/
theorem measure_exists_norm_le_of_finite_sourceAmplitudeHiddenResponseSectionEuclidean_of_fiveAdjointCovarianceMinor_eq_diagonal
    {ι : Type*} {n r : ℕ} [Fintype ι] (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (v : ι → Lp ℝ 2 normalizedIntervalMeasure)
    (a : ι → Fin 5 → EuclideanSpace ℝ (Fin r)) (d : ι → Fin 5 → ℝ)
    (ha_norm : ∀ p i, ‖a p i‖ ≤ 1)
    (hminor : ∀ p, fiveAdjointCovarianceMinor
      (Real.sqrt (1 / 3 : ℝ) •
        (sourceAmplitudeHiddenResponseSectionEuclideanPostcompose (v p)).comp
          (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e)).toLinearMap (a p) =
        Matrix.diagonal (d p))
    {σ u : ℝ} (hσ : 0 < σ) (hlower : ∀ p i, σ ^ 2 ≤ d p i) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∃ p, ‖sourceAmplitudeHiddenResponseSectionEuclideanPostcompose (v p)
        (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z))‖ ≤ u} ≤
      ∑ _ : ι,
        (ENNReal.ofReal ((√(2 * Real.pi) * σ)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5 := by
  classical
  let P : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  change P
      {z | ∃ p, ‖sourceAmplitudeHiddenResponseSectionEuclideanPostcompose (v p)
        (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z))‖ ≤ u} ≤ _
  let C : ENNReal :=
    (ENNReal.ofReal ((√(2 * Real.pi) * σ)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5
  have hpoint (p : ι) :
      P
        {z | ‖sourceAmplitudeHiddenResponseSectionEuclideanPostcompose (v p)
          (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z))‖ ≤ u} ≤ C := by
    simpa [P, C] using
      measure_norm_le_of_sourceAmplitudeHiddenResponseSectionEuclidean_of_fiveAdjointCovarianceMinor_eq_diagonal
        hn e (v p) (a p) (d p) (ha_norm p) (hminor p) hσ (hlower p)
  calc
    P
      {z | ∃ p, ‖sourceAmplitudeHiddenResponseSectionEuclideanPostcompose (v p)
        (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z))‖ ≤ u} =
        P
          (⋃ p, {z | ‖sourceAmplitudeHiddenResponseSectionEuclideanPostcompose (v p)
            (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z))‖ ≤ u}) := by
        congr 1
        ext z
        simp
    _ ≤ ∑ p, P
        {z | ‖sourceAmplitudeHiddenResponseSectionEuclideanPostcompose (v p)
          (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z))‖ ≤ u} :=
      measure_iUnion_fintype_le _ _
    _ ≤ ∑ _ : ι, C := by
      apply Finset.sum_le_sum
      intro p _
      exact hpoint p
    _ = ∑ _ : ι,
        (ENNReal.ofReal ((√(2 * Real.pi) * σ)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5 := by
      rfl

/-- A deterministic pointwise `δ`-cover transfers the certified finite-mesh
five-minor bound to an arbitrary family of source hidden-response sections.
Only the finite mesh needs covariance-minor certificates. -/
theorem measure_exists_norm_le_of_sourceAmplitudeHiddenResponseSectionEuclidean_of_fiveAdjointCovarianceMinor_eq_diagonal_of_finite_net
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
    (hcover : ∀ k z, ∃ i,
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
      ∑ _ : ι,
        (ENNReal.ofReal ((√(2 * Real.pi) * σ)⁻¹) *
          ENNReal.ofReal (2 * (u + δ))) ^ 5 := by
  let P : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  change P
      {z | ∃ k, ‖sourceAmplitudeHiddenResponseSectionEuclideanPostcompose (v k)
        (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z))‖ ≤ u} ≤ _
  calc
    P
        {z | ∃ k, ‖sourceAmplitudeHiddenResponseSectionEuclideanPostcompose (v k)
          (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z))‖ ≤ u} ≤
        P
          {z | ∃ i, ‖sourceAmplitudeHiddenResponseSectionEuclideanPostcompose (v (net i))
            (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z))‖ ≤ u + δ} := by
        apply measure_mono
        intro z hz
        rcases hz with ⟨k, hk⟩
        rcases hcover k z with ⟨i, hi⟩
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
    _ ≤ ∑ _ : ι,
        (ENNReal.ofReal ((√(2 * Real.pi) * σ)⁻¹) *
          ENNReal.ofReal (2 * (u + δ))) ^ 5 := by
      exact
        measure_exists_norm_le_of_finite_sourceAmplitudeHiddenResponseSectionEuclidean_of_fiveAdjointCovarianceMinor_eq_diagonal
          hn e (fun i ↦ v (net i)) a d ha_norm hminor hσ hlower

end

end MMNNTrain
