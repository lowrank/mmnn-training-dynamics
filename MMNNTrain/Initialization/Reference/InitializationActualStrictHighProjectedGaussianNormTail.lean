import MMNNTrain.Initialization.Compression.Spectral.InitializationActualCompressionCutoffNesting
import MMNNTrain.Initialization.ProbabilityBounds.InitializationFiniteGaussianSynthesisNormTail
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightNormalProjectionCoordinateTrace

/-!
# Finite-rank Gaussian size of the actual strict-high amplitude

The measurable strict-high cutoff acts on a space whose rank is bounded by
the finite shifted-Legendre compression, independently of the source width.
This gives the projected Gaussian amplitude the corresponding rank-sized tail.
-/

namespace MMNNTrain

open MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder

noncomputable section

/-- At zero threshold the continuous positive cutoff is the original
nonnegative coordinate Gram. -/
theorem sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff_zero
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) :
    sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff (M := M) e 0 =
      sourceShiftedLegendreHilbertOrthonormalCoordinateGram (M := M) e := by
  rw [sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff_eq_posPart]
  simp only [sourceShiftedLegendreHilbertOrthonormalCoordinateGramShift, zero_smul, sub_zero]
  exact (CFC.posPart_eq_self _).2
    (sourceShiftedLegendreHilbertOrthonormalCoordinateGram_posSemidef (M := M) e).nonneg

/-- The range of the positive cutoff is contained in the range of the
original finite-compression Gram. -/
theorem range_sourceActualCompressionStrictHighProjection_le_sourceGram
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (tau : ℝ) :
    LinearMap.range (sourceActualCompressionStrictHighProjectionMatrix
      (M := M) e tau).toEuclideanLin ≤
      (sourceShiftedLegendreL2HilbertEuclideanGram e M).range := by
  rw [range_sourceActualCompressionStrictHighProjectionMatrix,
    sourceShiftedLegendreL2HilbertEuclideanGram_eq_coordinateGram_toEuclideanLin]
  have h := range_sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff_le
    (M := M) e (a := 0) (b := tau ^ 2) (sq_nonneg tau)
  simpa only [sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff_zero]
    using h

/-- The actual strict-high projection has at most the shifted-Legendre
coefficient count of Gaussian dimensions. -/
theorem finrank_range_sourceActualCompressionStrictHighProjection_le
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (tau : ℝ) :
    Module.finrank ℝ (LinearMap.range (sourceActualCompressionStrictHighProjectionMatrix
      (M := M) e tau).toEuclideanLin) ≤ (r + 1) * (M + 1) := by
  exact (Submodule.finrank_mono
    (range_sourceActualCompressionStrictHighProjection_le_sourceGram e tau)).trans
      (finrank_range_sourceShiftedLegendreL2HilbertEuclideanGram_le e M)

/-- Mathlib's projection-trace formula gives exactly one unit of coordinate
Hilbert--Schmidt mass for each dimension in a Euclidean subspace. -/
theorem sum_norm_sq_starProjection_basisFun_eq_finrank
    {n : ℕ} (K : Submodule ℝ (InitialAmplitudeEuclideanSpace n)) :
    ∑ i : Fin n, ‖K.starProjection (EuclideanSpace.basisFun (Fin n) ℝ i)‖ ^ 2 =
      (Module.finrank ℝ K : ℝ) := by
  let _ : CompleteSpace K := FiniteDimensional.complete ℝ K
  have htrace :
      LinearMap.trace ℝ (InitialAmplitudeEuclideanSpace n) K.starProjection.toLinearMap =
        (Module.finrank ℝ K : ℝ) := by
    have hidempotent : IsIdempotentElem K.starProjection.toLinearMap :=
      ContinuousLinearMap.IsIdempotentElem.toLinearMap K.isIdempotentElem_starProjection
    have hprojection : LinearMap.IsProj
        (LinearMap.range K.starProjection.toLinearMap) K.starProjection.toLinearMap :=
      LinearMap.IsIdempotentElem.isProj_range K.starProjection.toLinearMap hidempotent
    rw [hprojection.trace, Submodule.range_starProjection]
  calc
    ∑ i : Fin n, ‖K.starProjection (EuclideanSpace.basisFun (Fin n) ℝ i)‖ ^ 2 =
        ∑ i : Fin n, inner ℝ (K.starProjection
          (EuclideanSpace.basisFun (Fin n) ℝ i))
          (EuclideanSpace.basisFun (Fin n) ℝ i) := by
            apply Finset.sum_congr rfl
            intro i _
            change ‖K.orthogonalProjectionOnto
              (EuclideanSpace.basisFun (Fin n) ℝ i)‖ ^ 2 = _
            simpa only [RCLike.re_to_real] using
              (Submodule.re_inner_starProjection_eq_normSq K
                (EuclideanSpace.basisFun (Fin n) ℝ i)).symm
    _ = ∑ i : Fin n, inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ i)
        (K.starProjection (EuclideanSpace.basisFun (Fin n) ℝ i)) := by
          apply Finset.sum_congr rfl
          intro i _
          exact real_inner_comm _ _
    _ = LinearMap.trace ℝ (InitialAmplitudeEuclideanSpace n)
        K.starProjection.toLinearMap := by
          symm
          rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin n) ℝ)]
          apply Finset.sum_congr rfl
          intro i _
          rfl
    _ = (Module.finrank ℝ K : ℝ) := htrace

/-- The strict-high projector has width-independent coordinate mass. -/
theorem sum_norm_sq_sourceActualCompressionStrictHighProjection_basisFun_le
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (tau : ℝ) :
    ∑ i : Fin n, ‖(sourceActualCompressionStrictHighProjectionMatrix
      (M := M) e tau).toEuclideanLin
        (EuclideanSpace.basisFun (Fin n) ℝ i)‖ ^ 2 ≤
      ((r + 1) * (M + 1) : ℕ) := by
  let K : Submodule ℝ (InitialAmplitudeEuclideanSpace n) := LinearMap.range
    (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff
      (M := M) e (tau ^ 2)).toEuclideanLin
  let _ : CompleteSpace K := FiniteDimensional.complete ℝ K
  rw [sourceActualCompressionStrictHighProjectionMatrix_toEuclideanLin_eq]
  change ∑ i : Fin n, ‖K.starProjection
    (EuclideanSpace.basisFun (Fin n) ℝ i)‖ ^ 2 ≤ _
  rw [sum_norm_sq_starProjection_basisFun_eq_finrank]
  have hfin : Module.finrank ℝ K ≤ (r + 1) * (M + 1) := by
    apply (Submodule.finrank_mono ?_).trans
      (finrank_range_sourceShiftedLegendreL2HilbertEuclideanGram_le e M)
    exact range_sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff_le
      (M := M) e (a := 0) (b := tau ^ 2) (sq_nonneg tau) |>.trans (by
        rw [sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff_zero,
          ← sourceShiftedLegendreL2HilbertEuclideanGram_eq_coordinateGram_toEuclideanLin])
  exact_mod_cast hfin

/-- For each fixed exposed environment, the actual strict-high amplitude
has a Gaussian norm tail at the shifted-Legendre rank scale, not the full
output-width scale. -/
theorem measureReal_sourceActualCompressionStrictHighProjection_norm_sq_ge_of_failureBudget
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r) (tau : ℝ)
    {delta : ℝ} (hdelta : 0 < delta) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      {z | (4 * (((r + 1) * (M + 1) : ℕ) : ℝ) / 3) *
          (Real.log delta⁻¹ + 1 / 2) ≤
        ‖(sourceActualCompressionStrictHighProjectionMatrix
          (M := M) e tau).toEuclideanLin
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ^ 2} ≤
      delta := by
  let K : Submodule ℝ (InitialAmplitudeEuclideanSpace n) := LinearMap.range
    (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff
      (M := M) e (tau ^ 2)).toEuclideanLin
  let _ : CompleteSpace K := FiniteDimensional.complete ℝ K
  let S : InitialAmplitudeEuclideanSpace n →L[ℝ] InitialAmplitudeEuclideanSpace n :=
    K.starProjection
  have hpositive : (0 : ℝ) < (((r + 1) * (M + 1) : ℕ) : ℝ) := by positivity
  have hmass : ∑ i : Fin n,
      ‖S (EuclideanSpace.basisFun (Fin n) ℝ i)‖ ^ 2 ≤
        (((r + 1) * (M + 1) : ℕ) : ℝ) := by
    change ∑ i : Fin n, ‖K.starProjection
      (EuclideanSpace.basisFun (Fin n) ℝ i)‖ ^ 2 ≤ _
    rw [sum_norm_sq_starProjection_basisFun_eq_finrank]
    have hfin : Module.finrank ℝ K ≤ (r + 1) * (M + 1) := by
      have h := finrank_range_sourceActualCompressionStrictHighProjection_le (M := M) e tau
      rw [range_sourceActualCompressionStrictHighProjectionMatrix] at h
      exact h
    exact_mod_cast hfin
  have htail := measureReal_norm_sq_standardizedOutputAmplitude_synthesis_ge_of_failureBudget
    (r := r) S hn hpositive hdelta hmass
  rw [sourceActualCompressionStrictHighProjectionMatrix_toEuclideanLin_eq]
  exact htail

#print axioms measureReal_sourceActualCompressionStrictHighProjection_norm_sq_ge_of_failureBudget

end

end MMNNTrain
