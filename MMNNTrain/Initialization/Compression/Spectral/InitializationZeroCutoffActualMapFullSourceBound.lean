import MMNNTrain.Initialization.Compression.Spectral.InitializationZeroCutoffSmallFieldProbability
import MMNNTrain.Initialization.Reference.InitializationActualStrictHighSourceTail

/-!
# Full-source form of the zero-cutoff actual-map error

The positive-spectrum source field is the full source field minus its
compression-null part. This removes the need for a separate positive-spectrum
source-tail event when bounding the correlated actual-map term.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The zero-cutoff positive-spectrum source field is controlled by the full
source field and the ambient compression remainder. -/
theorem norm_sourceInitialAmplitude_zeroCutoffPositive_le_full_add
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (rho : ℝ)
    (hTail : euclideanBasisHilbertSchmidtNorm
      (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e -
        sourceShiftedLegendreL2HilbertEuclideanCompressionAmbient e M) ≤ rho)
    (xi : InitialAmplitudeEuclideanSpace n) :
    ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
      ((sourceActualCompressionStrictHighProjectionMatrix (M := M) e 0).toEuclideanLin xi)‖ ≤
      ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e xi‖ + ‖xi‖ * rho := by
  have hnull := norm_sourceInitialAmplitude_zeroCutoffComplement_le e rho hTail xi
  have hidentity :
      (sourceActualCompressionStrictHighProjectionMatrix (M := M) e 0).toEuclideanLin xi =
        xi - sourceActualCompressionLowerCutoffComplementVector (M := M) e 0 xi := by
    rw [sourceActualCompressionLowerCutoffComplementVector]
    rw [map_sub, Matrix.toLpLin_one, LinearMap.sub_apply, LinearMap.id_apply]
    simp only [sourceActualCompressionStrictHighProjectionMatrix,
      show (0 : ℝ) ^ 2 = 0 by norm_num]
    abel
  rw [hidentity, map_sub]
  exact (norm_sub_le _ _).trans (add_le_add_right hnull _)

/-- The actual/high-plus-small map term is bounded using only the full source
field, the ambient compression remainder, and the ordinary row envelope. -/
theorem norm_initializationPostFirstKickActualZeroCutoffComplementErrorField_le_fullSource
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0) (expansion tau rho : ℝ)
    (z : InitializationCoordinate n r → ℝ) (D F L : ℝ)
    (hTail : euclideanBasisHilbertSchmidtNorm
      (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
          (nonAmplitudeEnvironmentTuple n r z) -
        sourceShiftedLegendreL2HilbertEuclideanCompressionAmbient
          (nonAmplitudeEnvironmentTuple n r z) M) ≤ rho)
    (hD : ‖initialResidualOffsetL2 (nonAmplitudeEnvironmentTuple n r z) target.eval
      target.continuous_eval‖ ≤ D)
    (hF : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ≤ F)
    (hL : 0 ≤ L)
    (hrow : ∀ k : Fin n, ∑ i, |(decodeInitialization z).1.outerWeight k i| ≤ L) :
    let e := nonAmplitudeEnvironmentTuple n r z
    let xi := initializationStandardizedOutputAmplitudeEuclideanVector n r z
    let high := (sourceActualCompressionStrictHighProjectionMatrix (M := M)
      e tau).toEuclideanLin xi
    let small := (sourceActualCompressionStrictHighProjectionMatrix (M := M)
      e 0).toEuclideanLin xi - high
    ‖initializationPostFirstKickActualHighSmallComplementErrorField target
      (etaKick n r expansion) z high small
      ((sourceActualCompressionStrictHighComplementMatrix (M := M)
        e tau).toEuclideanLin xi)‖ ≤
      ‖(sourceActualCompressionStrictHighComplementMatrix (M := M)
        e tau).toEuclideanLin xi‖ *
        (L * (Real.sqrt (r : ℝ) * |expansion| *
          (2 * (‖xi‖ * rho) * (D + 2 * (F + ‖xi‖ * rho) + ‖xi‖ * rho)))) := by
  let e := nonAmplitudeEnvironmentTuple n r z
  let xi := initializationStandardizedOutputAmplitudeEuclideanVector n r z
  have hpositive :
      ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
        ((sourceActualCompressionStrictHighProjectionMatrix (M := M) e 0).toEuclideanLin xi)‖ ≤
        F + ‖xi‖ * rho :=
    (norm_sourceInitialAmplitude_zeroCutoffPositive_le_full_add e rho hTail xi).trans
      (add_le_add_left hF _)
  exact norm_initializationPostFirstKickActualZeroCutoffComplementErrorField_le
    target hn expansion tau rho z D (F + ‖xi‖ * rho) L hTail hD hpositive hL hrow

/-- On a full-amplitude energy shell, the actual-map field has a completely
scalar radius. The compression remainder appears with two amplitude factors,
which is harmless at the `n^(-20)` approximation scale. -/
theorem norm_initializationPostFirstKickActualZeroCutoffComplementErrorField_le_radius
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0) (expansion tau rho : ℝ)
    (z : InitializationCoordinate n r → ℝ) (A D F L : ℝ)
    (hTail : euclideanBasisHilbertSchmidtNorm
      (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
          (nonAmplitudeEnvironmentTuple n r z) -
        sourceShiftedLegendreL2HilbertEuclideanCompressionAmbient
          (nonAmplitudeEnvironmentTuple n r z) M) ≤ rho)
    (hA : ‖initializationStandardizedOutputAmplitudeEuclideanVector n r z‖ ≤ A)
    (hD : ‖initialResidualOffsetL2 (nonAmplitudeEnvironmentTuple n r z) target.eval
      target.continuous_eval‖ ≤ D)
    (hF : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ≤ F)
    (hL : 0 ≤ L)
    (hrow : ∀ k : Fin n, ∑ i, |(decodeInitialization z).1.outerWeight k i| ≤ L) :
    let e := nonAmplitudeEnvironmentTuple n r z
    let xi := initializationStandardizedOutputAmplitudeEuclideanVector n r z
    let high := (sourceActualCompressionStrictHighProjectionMatrix (M := M)
      e tau).toEuclideanLin xi
    let small := (sourceActualCompressionStrictHighProjectionMatrix (M := M)
      e 0).toEuclideanLin xi - high
    ‖initializationPostFirstKickActualHighSmallComplementErrorField target
      (etaKick n r expansion) z high small
      ((sourceActualCompressionStrictHighComplementMatrix (M := M)
        e tau).toEuclideanLin xi)‖ ≤
      A * (L * (Real.sqrt (r : ℝ) * |expansion| *
        (2 * (A * rho) * (D + 2 * (F + A * rho) + A * rho)))) := by
  let e := nonAmplitudeEnvironmentTuple n r z
  let xi := initializationStandardizedOutputAmplitudeEuclideanVector n r z
  have hbase := norm_initializationPostFirstKickActualZeroCutoffComplementErrorField_le_fullSource
    target hn expansion tau rho z D F L hTail hD hF hL hrow
  have hQ : ‖(sourceActualCompressionStrictHighComplementMatrix (M := M)
      e tau).toEuclideanLin xi‖ ≤ A :=
    (norm_sourceActualCompressionStrictHighComplement_apply_le e tau xi).trans hA
  have hrho : 0 ≤ rho := (norm_nonneg _).trans hTail
  have hA0 : 0 ≤ A := (norm_nonneg xi).trans hA
  have hArho : 0 ≤ A * rho := mul_nonneg hA0 hrho
  have hD0 : 0 ≤ D := (norm_nonneg _).trans hD
  have hF0 : 0 ≤ F := (norm_nonneg _).trans hF
  dsimp only at hbase ⊢
  calc
    _ ≤ ‖(sourceActualCompressionStrictHighComplementMatrix (M := M)
        e tau).toEuclideanLin xi‖ *
          (L * (Real.sqrt (r : ℝ) * |expansion| *
            (2 * (‖xi‖ * rho) * (D + 2 * (F + ‖xi‖ * rho) + ‖xi‖ * rho)))) := hbase
    _ ≤ A * (L * (Real.sqrt (r : ℝ) * |expansion| *
          (2 * (A * rho) * (D + 2 * (F + A * rho) + A * rho)))) := by
      gcongr

#print axioms norm_sourceInitialAmplitude_zeroCutoffPositive_le_full_add
#print axioms norm_initializationPostFirstKickActualZeroCutoffComplementErrorField_le_fullSource
#print axioms norm_initializationPostFirstKickActualZeroCutoffComplementErrorField_le_radius

end

end MMNNTrain
