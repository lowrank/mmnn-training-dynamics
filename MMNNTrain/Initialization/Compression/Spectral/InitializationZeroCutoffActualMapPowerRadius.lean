import MMNNTrain.Initialization.Compression.Spectral.InitializationZeroCutoffActualMapFullSourceBound

/-!
# Coarse power radius for the zero-cutoff actual-map field

The source compression error is `n⁻²⁰`. Even deliberately loose fourth-power
envelopes for the row/kick and source/residual factors leave a ninth-power
field radius. This keeps later probability bookkeeping separate from a purely
scalar estimate.
-/

namespace MMNNTrain

noncomputable section

/-- The `n⁻²⁰` source error absorbs two ambient amplitude factors and two
coarse fourth-power envelopes. -/
theorem zeroCutoffActualMap_scalarRadius_le_inverseNinth
    (N rowKick stack : ℝ) (hN : 2 ≤ N)
    (hrowKickUpper : rowKick ≤ N ^ 4)
    (hstack : 0 ≤ stack) (hstackUpper : stack ≤ N ^ 4) :
    N * (rowKick * (2 * (N * (1 / N ^ 20)) * stack)) ≤ 1 / N ^ 9 := by
  have hNpos : 0 < N := by linarith
  have hNnonzero : N ≠ 0 := ne_of_gt hNpos
  have hE : 0 ≤ N * (1 / N ^ 20) := by positivity
  calc
    N * (rowKick * (2 * (N * (1 / N ^ 20)) * stack)) ≤
        N * (N ^ 4 * (2 * (N * (1 / N ^ 20)) * N ^ 4)) := by gcongr
    _ = 2 / N ^ 10 := by field_simp
    _ ≤ 1 / N ^ 9 := by
      apply (div_le_div_iff₀ (by positivity : 0 < N ^ 10)
        (by positivity : 0 < N ^ 9)).mpr
      have hpow : 2 * N ^ 9 ≤ N * N ^ 9 :=
        mul_le_mul_of_nonneg_right hN (by positivity)
      nlinarith [hpow]

/-- The literal actual-map error is ninth-power small whenever the existing
full-source, row/kick, residual, and compression events meet coarse polynomial
caps. No independence between the map and amplitude is used. -/
theorem norm_initializationPostFirstKickActualZeroCutoffComplementErrorField_le_inverseNinth
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0) (N expansion tau : ℝ)
    (z : InitializationCoordinate n r → ℝ) (D F L : ℝ) (hN : 2 ≤ N)
    (hTail : euclideanBasisHilbertSchmidtNorm
      (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
          (nonAmplitudeEnvironmentTuple n r z) -
        sourceShiftedLegendreL2HilbertEuclideanCompressionAmbient
          (nonAmplitudeEnvironmentTuple n r z) M) ≤ 1 / N ^ 20)
    (hA : ‖initializationStandardizedOutputAmplitudeEuclideanVector n r z‖ ≤ N)
    (hD : ‖initialResidualOffsetL2 (nonAmplitudeEnvironmentTuple n r z) target.eval
      target.continuous_eval‖ ≤ D)
    (hF : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ≤ F)
    (hL : 0 ≤ L)
    (hrow : ∀ k : Fin n, ∑ i, |(decodeInitialization z).1.outerWeight k i| ≤ L)
    (hrowKick : L * (Real.sqrt (r : ℝ) * |expansion|) ≤ N ^ 4)
    (hstack : D + 2 * (F + N * (1 / N ^ 20)) + N * (1 / N ^ 20) ≤ N ^ 4) :
    let e := nonAmplitudeEnvironmentTuple n r z
    let xi := initializationStandardizedOutputAmplitudeEuclideanVector n r z
    let high := (sourceActualCompressionStrictHighProjectionMatrix (M := M)
      e tau).toEuclideanLin xi
    let small := (sourceActualCompressionStrictHighProjectionMatrix (M := M)
      e 0).toEuclideanLin xi - high
    ‖initializationPostFirstKickActualHighSmallComplementErrorField target
      (etaKick n r expansion) z high small
      ((sourceActualCompressionStrictHighComplementMatrix (M := M)
        e tau).toEuclideanLin xi)‖ ≤ 1 / N ^ 9 := by
  have hmap := norm_initializationPostFirstKickActualZeroCutoffComplementErrorField_le_radius
    target hn expansion tau (1 / N ^ 20) z N D F L hTail hA hD hF hL hrow
  have hD0 : 0 ≤ D := (norm_nonneg _).trans hD
  have hF0 : 0 ≤ F := (norm_nonneg _).trans hF
  have hstack0 : 0 ≤ D + 2 * (F + N * (1 / N ^ 20)) + N * (1 / N ^ 20) := by
    positivity
  have hscalar := zeroCutoffActualMap_scalarRadius_le_inverseNinth N
    (L * (Real.sqrt (r : ℝ) * |expansion|))
    (D + 2 * (F + N * (1 / N ^ 20)) + N * (1 / N ^ 20))
    hN hrowKick hstack0 hstack
  dsimp only at hmap ⊢
  calc
    _ ≤ N * (L * (Real.sqrt (r : ℝ) * |expansion| *
      (2 * (N * (1 / N ^ 20)) *
        (D + 2 * (F + N * (1 / N ^ 20)) + N * (1 / N ^ 20))))) := hmap
    _ = N * ((L * (Real.sqrt (r : ℝ) * |expansion|)) *
      (2 * (N * (1 / N ^ 20)) *
        (D + 2 * (F + N * (1 / N ^ 20)) + N * (1 / N ^ 20)))) := by ring
    _ ≤ 1 / N ^ 9 := hscalar

#print axioms zeroCutoffActualMap_scalarRadius_le_inverseNinth
#print axioms norm_initializationPostFirstKickActualZeroCutoffComplementErrorField_le_inverseNinth

end

end MMNNTrain
