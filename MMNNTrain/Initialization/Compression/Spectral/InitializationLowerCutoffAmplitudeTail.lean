import MMNNTrain.Initialization.Compression.Spectral.InitializationActualCompressionCutoffNesting
import MMNNTrain.Initialization.Reference.InitializationActualStrictComplementSourceFiberMarkovTail

/-!
The lower continuous-cutoff amplitude has a direct global tail.  No spectral
calculation is needed: its projector is orthogonal, hence contractive, and
the event is contained in the tail of the standardized Gaussian amplitude.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The orthogonal projector onto a continuous cutoff range is contractive. -/
theorem norm_sourceLowerCutoffProjection_apply_le
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (a : ℝ)
    (x : InitialAmplitudeEuclideanSpace n) :
    ‖(sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
      (M := M) e a).toEuclideanLin x‖ ≤ ‖x‖ := by
  let K : Submodule ℝ (InitialAmplitudeEuclideanSpace n) := LinearMap.range
    (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff
      (M := M) e a).toEuclideanLin
  let _ : CompleteSpace K := FiniteDimensional.complete ℝ K
  have hprojection :
      (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
        (M := M) e a).toEuclideanLin = K.starProjection := by
    simpa only [K] using
     sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjection_toEuclideanLin_eq
       (M := M) e a
  rw [hprojection]
  exact K.norm_starProjection_apply_le x

private theorem euclideanBasisHilbertSchmidtNorm_id_le_sqrt_card (n : ℕ) :
    euclideanBasisHilbertSchmidtNorm
      (ContinuousLinearMap.id ℝ (InitialAmplitudeEuclideanSpace n)) ≤ Real.sqrt (n : ℝ) := by
  apply le_of_sq_le_sq
  · rw [euclideanBasisHilbertSchmidtNorm_sq, Real.sq_sqrt (Nat.cast_nonneg _)]
    simp
  · exact Real.sqrt_nonneg _

/-- The exposed lower-cutoff amplitude has the ordinary Gaussian quadratic
tail.  This tail is uniform in the environment and cutoff because the
cutoff projector is norm-contractive. -/
theorem measureReal_norm_initializationLowerCutoffAmplitude_ge_le
    {n r M : ℕ} (hn : n ≠ 0) (sigma : ℝ) {radius : ℝ} (hradius : 0 < radius) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      {z | radius ≤ ‖
        (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
          (M := M) (nonAmplitudeEnvironmentTuple n r z) (sigma ^ 2)).toEuclideanLin
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖} ≤
      (1 / 3 : ℝ) * (Real.sqrt (n : ℝ)) ^ 2 / radius ^ 2 := by
  let xi : (InitializationCoordinate n r → ℝ) → InitialAmplitudeEuclideanSpace n :=
    initializationStandardizedOutputAmplitudeEuclideanVector n r
  have hsubset :
      {z | radius ≤ ‖
        (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
          (M := M) (nonAmplitudeEnvironmentTuple n r z) (sigma ^ 2)).toEuclideanLin
          (xi z)‖} ⊆ {z | radius ≤ ‖xi z‖} := by
    intro z hz
    exact hz.trans (norm_sourceLowerCutoffProjection_apply_le
      (M := M) (nonAmplitudeEnvironmentTuple n r z) (sigma ^ 2) (xi z))
  have hmarkov :=
    measureReal_norm_apply_initializationStandardizedOutputAmplitude_ge_le_markov_of_hs
      (r := r) hn (ContinuousLinearMap.id ℝ (InitialAmplitudeEuclideanSpace n))
      (Real.sqrt (n : ℝ)) hradius (euclideanBasisHilbertSchmidtNorm_id_le_sqrt_card n)
  change (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      {z | radius ≤ ‖
        (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
          (M := M) (nonAmplitudeEnvironmentTuple n r z) (sigma ^ 2)).toEuclideanLin
          (xi z)‖} ≤ _
  exact (measureReal_mono hsubset).trans hmarkov

end

end MMNNTrain
