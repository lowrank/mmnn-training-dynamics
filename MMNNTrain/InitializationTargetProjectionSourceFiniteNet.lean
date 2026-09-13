import MMNNTrain.InitializationTargetProjectionSourceFiniteTests

/-!
Finite-family and finite-net small-ball transfers for off-target initialized
source-output tests.  The geometric construction of the test chart and its
singular-value margin remain explicit hypotheses.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

namespace RealTrigPolynomial

/-- A finite family of off-target test maps has the explicit Gaussian
small-ball union bound once each frozen source map has the displayed fifth
singular-value margin. -/
theorem measure_exists_norm_le_of_sourceInitialAmplitudeOffTargetOutputFiniteTests_fifthMargin
    (target : RealTrigPolynomial) {ι : Type*} {m n r : ℕ} [Fintype ι] (hn : n ≠ 0)
    (e : NonAmplitudeEnvironment n r)
    (tests : ι → Fin m → Lp ℝ 2 normalizedIntervalMeasure)
    {sigma u : ℝ} (hsigma : 0 < sigma)
    (hsingular : ∀ p, sigma ≤ LinearMap.singularValues
      ((Real.sqrt (1 / 3 : ℝ) •
        (target.sourceInitialAmplitudeOffTargetOutputFiniteTestPostcompose (tests p)).comp
          (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e)).toLinearMap)
      4) :
    (initializationProbabilitySpace n r)
      {z | ∃ p, ‖target.sourceInitialAmplitudeOffTargetOutputFiniteTestPostcompose (tests p)
        (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z))‖ ≤ u} ≤
      ∑ _ : ι,
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5 := by
  exact measure_exists_norm_le_of_finite_postcompose_sourceAmplitude_fifthMargin
    hn e (fun p => target.sourceInitialAmplitudeOffTargetOutputFiniteTestPostcompose (tests p))
    hsigma hsingular

/-- A finite net of off-target source test maps transfers the previous
small-ball union bound to every chart element under an explicit uniform
source-field approximation hypothesis. -/
theorem measure_exists_norm_le_of_sourceInitialAmplitudeOffTargetOutputFiniteTests_fifthMargin_of_finite_net
    (target : RealTrigPolynomial) {ι κ : Type*} {m n r : ℕ} [Fintype ι] (hn : n ≠ 0)
    (e : NonAmplitudeEnvironment n r)
    (tests : κ → Fin m → Lp ℝ 2 normalizedIntervalMeasure) (net : ι → κ)
    {sigma u delta : ℝ} (hsigma : 0 < sigma)
    (hsingular : ∀ i, sigma ≤ LinearMap.singularValues
      ((Real.sqrt (1 / 3 : ℝ) •
        (target.sourceInitialAmplitudeOffTargetOutputFiniteTestPostcompose (tests (net i))).comp
          (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e)).toLinearMap)
      4)
    (hcover : ∀ k z, ∃ i,
      ‖target.sourceInitialAmplitudeOffTargetOutputFiniteTestPostcompose (tests k)
          (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z)) -
        target.sourceInitialAmplitudeOffTargetOutputFiniteTestPostcompose (tests (net i))
          (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z))‖ ≤ delta) :
    (initializationProbabilitySpace n r)
      {z | ∃ k, ‖target.sourceInitialAmplitudeOffTargetOutputFiniteTestPostcompose (tests k)
        (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z))‖ ≤ u} ≤
      ∑ _ : ι,
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
          ENNReal.ofReal (2 * (u + delta))) ^ 5 := by
  exact measure_exists_norm_le_of_postcompose_sourceAmplitude_fifthMargin_of_finite_net
    hn e
    (fun k => target.sourceInitialAmplitudeOffTargetOutputFiniteTestPostcompose (tests k))
    net hsigma hsingular hcover

end RealTrigPolynomial

end

end MMNNTrain
