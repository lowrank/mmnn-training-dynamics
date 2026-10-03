import MMNNTrain.Initialization.Compression.Spectral.InitializationAdaptiveComplementErrorThreeWaySplit
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickFeatureMapSplitComparison
import MMNNTrain.Initialization.Reference.InitializationStrictComplementHilbertSchmidtReduction

/-!
# Actual/high-plus-small field at the zero cutoff

At zero cutoff the lower complement is in the kernel of the finite source
compression. Hence its true source field costs only the compression remainder,
even when the actual map error is applied to a correlated amplitude vector.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- At cutoff zero, the literal lower-complement source field costs only the
ambient Hilbert--Schmidt compression error. -/
theorem norm_sourceInitialAmplitude_zeroCutoffComplement_le
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (rho : ℝ)
    (hTail : euclideanBasisHilbertSchmidtNorm
      (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e -
        sourceShiftedLegendreL2HilbertEuclideanCompressionAmbient e M) ≤ rho)
    (xi : InitialAmplitudeEuclideanSpace n) :
    ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
      (sourceActualCompressionLowerCutoffComplementVector (M := M) e 0 xi)‖ ≤
      ‖xi‖ * rho := by
  have hhs := euclideanBasisHilbertSchmidtNorm_sourceInitialAmplitude_comp_strictHighComplement_le
    e 0 rho (by norm_num) hTail
  have happly := norm_apply_le_norm_mul_euclideanBasisHilbertSchmidtNorm
    ((sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e).comp
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        (sourceActualCompressionStrictHighComplementMatrix (M := M) e 0))) xi
  have happly' : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
      (sourceActualCompressionLowerCutoffComplementVector (M := M) e 0 xi)‖ ≤
      ‖xi‖ * euclideanBasisHilbertSchmidtNorm
        ((sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e).comp
          (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
            (sourceActualCompressionStrictHighComplementMatrix (M := M) e 0))) := by
    have hmap (A : Matrix (Fin n) (Fin n) ℝ) :
        Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A xi = A.toEuclideanLin xi :=
      congrArg (fun T : InitialAmplitudeEuclideanSpace n →ₗ[ℝ]
        InitialAmplitudeEuclideanSpace n ↦ T xi)
        (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin A)
    simpa only [ContinuousLinearMap.comp_apply, hmap,
    sourceActualCompressionStrictHighProjectionMatrix, show (0 : ℝ) ^ 2 = 0 by norm_num,
    sourceActualCompressionLowerCutoffComplementVector,
    sourceActualCompressionStrictHighComplementMatrix] using happly
  exact happly'.trans (by simpa using mul_le_mul_of_nonneg_left hhs (norm_nonneg xi))

/-- The actual/high-plus-small term in the strict-complement ledger, using
the zero-cutoff split, has no uncontrolled source factor. -/
theorem norm_initializationPostFirstKickActualZeroCutoffComplementErrorField_le
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0) (expansion tau rho : ℝ)
    (z : InitializationCoordinate n r → ℝ) (D H L : ℝ)
    (hTail : euclideanBasisHilbertSchmidtNorm
      (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
          (nonAmplitudeEnvironmentTuple n r z) -
        sourceShiftedLegendreL2HilbertEuclideanCompressionAmbient
          (nonAmplitudeEnvironmentTuple n r z) M) ≤ rho)
    (hD : ‖initialResidualOffsetL2 (nonAmplitudeEnvironmentTuple n r z) target.eval
      target.continuous_eval‖ ≤ D)
    (hH : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      ((sourceActualCompressionStrictHighProjectionMatrix (M := M)
        (nonAmplitudeEnvironmentTuple n r z) 0).toEuclideanLin
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z))‖ ≤ H)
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
          (2 * (‖xi‖ * rho) * (D + 2 * H + ‖xi‖ * rho)))) := by
  dsimp only
  let e := nonAmplitudeEnvironmentTuple n r z
  let xi := initializationStandardizedOutputAmplitudeEuclideanVector n r z
  let high := (sourceActualCompressionStrictHighProjectionMatrix (M := M) e tau).toEuclideanLin xi
  let small := (sourceActualCompressionStrictHighProjectionMatrix (M := M) e 0).toEuclideanLin xi - high
  let negligible := sourceActualCompressionLowerCutoffComplementVector (M := M) e 0 xi
  have hsplit : (high + small) + negligible = xi := by
    dsimp only [high, small, negligible]
    unfold sourceActualCompressionLowerCutoffComplementVector
    rw [map_sub, Matrix.toLpLin_one, LinearMap.sub_apply, LinearMap.id_apply]
    simp only [sourceActualCompressionStrictHighProjectionMatrix,
      show (0 : ℝ) ^ 2 = 0 by norm_num]
    abel
  have hE : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e negligible‖ ≤
      ‖xi‖ * rho := by
    exact norm_sourceInitialAmplitude_zeroCutoffComplement_le e rho hTail xi
  have hH' : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e (high + small)‖ ≤
      H := by
    have hsum : high + small =
        (sourceActualCompressionStrictHighProjectionMatrix (M := M) e 0).toEuclideanLin xi := by
      dsimp only [high, small]
      abel
    rw [hsum]
    exact hH
  apply norm_initializationPostFirstKickActualHighSmallComplementErrorField_le_of_hs
  exact postKickFeatureMapHS_sub_candidate_of_split_le target hn expansion z
    (high + small) negligible hsplit D H (‖xi‖ * rho) L hD hH' hE hL hrow

#print axioms norm_sourceInitialAmplitude_zeroCutoffComplement_le
#print axioms norm_initializationPostFirstKickActualZeroCutoffComplementErrorField_le

end

end MMNNTrain
