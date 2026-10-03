import MMNNTrain.Initialization.Compression.Spectral.InitializationActualCompressionCutoffNesting
import MMNNTrain.Initialization.Reference.InitializationStrictComplementHilbertSchmidtReduction

/-!
Full-source control of the continuous cutoff band.

The finite Legendre compression costs at most the strict threshold on the
band.  The only remaining term is the already isolated Hilbert--Schmidt
ambient compression error.  This is the economical deterministic input for
the small-sector score bound.
-/

namespace MMNNTrain

noncomputable section

/-- An ambient Hilbert--Schmidt approximation tail, together with continuous
cutoff nesting, controls the full source field on the cutoff band. -/
theorem norm_sourceInitialAmplitude_cutoffBand_le_add_tau_mul_lowerCutoff
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) {a tau rho : ℝ}
    (htau : 0 ≤ tau) (hcutoff : a ≤ tau ^ 2)
    (hTail : euclideanBasisHilbertSchmidtNorm
      (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e -
        sourceShiftedLegendreL2HilbertEuclideanCompressionAmbient e M) ≤ rho)
    (x : InitialAmplitudeEuclideanSpace n) :
    ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
        ((sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
          (M := M) e a).toEuclideanLin x -
          (sourceActualCompressionStrictHighProjectionMatrix (M := M) e tau).toEuclideanLin x)‖ ≤
      (rho + tau) *
        ‖(sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
          (M := M) e a).toEuclideanLin x‖ := by
  let U : InitialAmplitudeEuclideanSpace n :=
    (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
      (M := M) e a).toEuclideanLin x
  let Q := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
    (sourceActualCompressionStrictHighComplementMatrix (M := M) e tau)
  let L := sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
  let C := sourceShiftedLegendreL2HilbertEuclideanCompressionAmbient e M
  have hband :
      (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
        (M := M) e a).toEuclideanLin x -
        (sourceActualCompressionStrictHighProjectionMatrix (M := M) e tau).toEuclideanLin x =
        Q U := by
    dsimp [Q, U]
    exact sourceActualCompressionCutoffBand_apply_eq_strictHighComplement_lowerCutoff
      (M := M) e hcutoff x
  have htail : ‖(L - C) (Q U)‖ ≤ ‖U‖ * rho := by
    calc
      ‖(L - C) (Q U)‖ ≤ ‖Q U‖ * euclideanBasisHilbertSchmidtNorm (L - C) :=
        norm_apply_le_norm_mul_euclideanBasisHilbertSchmidtNorm _ _
      _ ≤ ‖U‖ * rho := by
        apply mul_le_mul
        · change ‖(sourceActualCompressionStrictHighComplementMatrix
            (M := M) e tau).toEuclideanLin U‖ ≤ ‖U‖
          exact norm_sourceActualCompressionStrictHighComplement_apply_le e tau U
        · simpa only [L, C] using hTail
        · exact norm_nonneg _
        · exact norm_nonneg _
  have hcompression : ‖C (Q U)‖ ≤ tau * ‖U‖ := by
    change ‖sourceShiftedLegendreL2HilbertEuclideanCompression e M
      ((sourceActualCompressionStrictHighComplementMatrix
        (M := M) e tau).toEuclideanLin U)‖ ≤ tau * ‖U‖
    exact norm_sourceCompression_strictHighComplement_apply_le e tau htau U
  rw [hband]
  change ‖L (Q U)‖ ≤ (rho + tau) * ‖U‖
  calc
    ‖L (Q U)‖ = ‖(L - C) (Q U) + C (Q U)‖ := by
      congr 1
      simp only [sub_apply]
      abel
    _ ≤ ‖(L - C) (Q U)‖ + ‖C (Q U)‖ := norm_add_le _ _
    _ ≤ ‖U‖ * rho + tau * ‖U‖ := add_le_add htail hcompression
    _ = (rho + tau) * ‖U‖ := by ring

end

end MMNNTrain
