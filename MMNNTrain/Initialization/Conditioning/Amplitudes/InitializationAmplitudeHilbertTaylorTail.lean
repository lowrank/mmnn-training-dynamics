import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationAmplitudeTaylorField
import MMNNTrain.Initialization.Trajectory.InitializationHilbertComponentAssembly

/-!
The direct source Taylor tail for the complete initialized amplitude Hilbert
field.  This is the deterministic `PiLp` assembly step; the separate
probabilistic task is to control its explicit random envelope.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The degree-`M` polynomial candidate in every initialized output/response
component. -/
def initializedAmplitudeTaylorPolynomialCandidate {n r : ℕ}
    (z : InitializationCoordinate n r → ℝ) (M : ℕ) :
    Option (Fin r) → Polynomial ℝ
  | none => ∑ k, (initializationOutputAmplitudeVector n r z) k •
      sourceTaylorPolynomial (outerFeature (decodeInitialization z).1
        (decodeInitialization z).2 k) M
  | some i => ∑ k, (initializationOutputAmplitudeVector n r z) k •
      sourceTaylorPolynomial (outerWeightCosineFeature (decodeInitialization z).1
        (decodeInitialization z).2 k i) M

/-- Every component polynomial of the initialized Taylor candidate has the
required degree bound. -/
theorem initializedAmplitudeTaylorPolynomialCandidate_mem_degreeLE {n r : ℕ}
    (z : InitializationCoordinate n r → ℝ) (M : ℕ) (q : Option (Fin r)) :
    initializedAmplitudeTaylorPolynomialCandidate z M q ∈ Polynomial.degreeLE ℝ M := by
  cases q with
  | none =>
      unfold initializedAmplitudeTaylorPolynomialCandidate
      apply Submodule.sum_mem
      intro k _
      exact Submodule.smul_mem _ _
        (sourceTaylorPolynomial_mem_degreeLE
          (outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k) M)
  | some i =>
      unfold initializedAmplitudeTaylorPolynomialCandidate
      apply Submodule.sum_mem
      intro k _
      exact Submodule.smul_mem _ _
        (sourceTaylorPolynomial_mem_degreeLE
          (outerWeightCosineFeature (decodeInitialization z).1
            (decodeInitialization z).2 k i) M)

/-- Assemble all degree-`M` initialized component candidates in the exact
finite shifted-Legendre Hilbert subspace. -/
def initializedAmplitudeTaylorHilbertCandidate {n r : ℕ}
    (z : InitializationCoordinate n r → ℝ) (M : ℕ) :
    InitialAmplitudeL2HilbertField r :=
  ∑ q, shiftedLegendreHilbertSingleLinearMap q
    (sourcePolynomialTestL2 (initializedAmplitudeTaylorPolynomialCandidate z M q))

/-- The assembled initialized Taylor candidate lies in the exact finite
Hilbert shifted-Legendre subspace. -/
theorem initializedAmplitudeTaylorHilbertCandidate_mem_shiftedLegendreL2HilbertSubspace
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) (M : ℕ) :
    initializedAmplitudeTaylorHilbertCandidate z M ∈
      shiftedLegendreL2HilbertSubspace r M := by
  unfold initializedAmplitudeTaylorHilbertCandidate
  apply sum_shiftedLegendreHilbertSingleLinearMap_sourcePolynomialTestL2_mem
  exact initializedAmplitudeTaylorPolynomialCandidate_mem_degreeLE z M

private theorem norm_sub_initialAmplitudeL2HilbertLinearMap_none_candidate_le
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) (M : ℕ) :
    ‖initialAmplitudeL2HilbertLinearMap (nonAmplitudeEnvironmentTuple n r z)
        (initializationOutputAmplitudeVector n r z) none -
        sourcePolynomialTestL2 (initializedAmplitudeTaylorPolynomialCandidate z M none)‖ ≤
      ∑ k, |(initializationOutputAmplitudeVector n r z) k| *
        (outerFeatureDerivativeEnvelope (decodeInitialization z).1
          (decodeInitialization z).2 k (M + 1) / M.factorial) := by
  rw [initialAmplitudeL2HilbertLinearMap_apply_none,
    initialOutputAmplitudeL2LinearMap_apply_nonAmplitudeEnvironmentTuple]
  simpa only [initializedAmplitudeTaylorPolynomialCandidate] using
    norm_sub_outerFeatureSynthesis_sourceTaylorPolynomialTestL2_le
      (decodeInitialization z).1 (decodeInitialization z).2
      (initializationOutputAmplitudeVector n r z) M

private theorem norm_sub_initialAmplitudeL2HilbertLinearMap_some_candidate_le
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) (i : Fin r) (M : ℕ) :
    ‖initialAmplitudeL2HilbertLinearMap (nonAmplitudeEnvironmentTuple n r z)
        (initializationOutputAmplitudeVector n r z) (some i) -
        sourcePolynomialTestL2 (initializedAmplitudeTaylorPolynomialCandidate z M (some i))‖ ≤
      ∑ k, |(initializationOutputAmplitudeVector n r z) k| *
        (outerWeightCosineDerivativeEnvelope (decodeInitialization z).1
          (decodeInitialization z).2 k i (M + 1) / M.factorial) := by
  have hAmplitude : (decodeInitialization z).2.outputAmplitude =
      initializationOutputAmplitudeVector n r z := by
    funext k
    rfl
  rw [initialAmplitudeL2HilbertLinearMap_apply_some,
    initialHiddenResponseL2LinearMap_apply_nonAmplitudeEnvironmentTuple,
    tangentCoordinateFeatureL2_hiddenBias_eq_outerWeightCosineFeatureSynthesis]
  rw [hAmplitude]
  simpa only [initializedAmplitudeTaylorPolynomialCandidate] using
    norm_sub_outerWeightCosineFeatureSynthesis_sourceTaylorPolynomialTestL2_le
      (decodeInitialization z).1 (decodeInitialization z).2 i
      (initializationOutputAmplitudeVector n r z) M

private theorem withLp_toLp_initialAmplitudeL2HilbertLinearMap {n r : ℕ}
    (z : InitializationCoordinate n r → ℝ) :
    WithLp.toLp 2 (fun q => initialAmplitudeL2HilbertLinearMap
      (nonAmplitudeEnvironmentTuple n r z) (initializationOutputAmplitudeVector n r z) q) =
      initialAmplitudeL2HilbertLinearMap (nonAmplitudeEnvironmentTuple n r z)
        (initializationOutputAmplitudeVector n r z) := by
  apply PiLp.ext
  intro q
  rfl

/-- The complete initialized amplitude Hilbert field has a direct degree-`M`
Taylor compression tail, with an explicit output-plus-response envelope. -/
theorem norm_sub_initialAmplitudeL2HilbertLinearMap_initializedAmplitudeTaylorHilbertCandidate_le
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) (M : ℕ) :
    ‖initialAmplitudeL2HilbertLinearMap (nonAmplitudeEnvironmentTuple n r z)
        (initializationOutputAmplitudeVector n r z) -
        initializedAmplitudeTaylorHilbertCandidate z M‖ ≤
      (∑ k, |(initializationOutputAmplitudeVector n r z) k| *
        (outerFeatureDerivativeEnvelope (decodeInitialization z).1
          (decodeInitialization z).2 k (M + 1) / M.factorial)) +
      ∑ i, ∑ k, |(initializationOutputAmplitudeVector n r z) k| *
        (outerWeightCosineDerivativeEnvelope (decodeInitialization z).1
          (decodeInitialization z).2 k i (M + 1) / M.factorial) := by
  rw [← withLp_toLp_initialAmplitudeL2HilbertLinearMap z]
  unfold initializedAmplitudeTaylorHilbertCandidate
  refine (norm_sub_sum_shiftedLegendreHilbertSingleLinearMap_le _ _).trans ?_
  rw [Fintype.sum_option]
  apply add_le_add
  · exact norm_sub_initialAmplitudeL2HilbertLinearMap_none_candidate_le z M
  · apply Finset.sum_le_sum
    intro i _
    exact norm_sub_initialAmplitudeL2HilbertLinearMap_some_candidate_le z i M

end

end MMNNTrain
