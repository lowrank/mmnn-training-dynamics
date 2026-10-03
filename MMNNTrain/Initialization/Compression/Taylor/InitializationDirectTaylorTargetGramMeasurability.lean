import MMNNTrain.Initialization.Fields.Uniform.InitializationParametricTaylorMeasurability
import MMNNTrain.Initialization.Compression.Taylor.InitializationDirectTaylorHighCompressionError
import MMNNTrain.Initialization.Reference.InitializationTargetProjectionDirectTaylorCompressionMeasurability
import MMNNTrain.Initialization.Compression.Taylor.InitializationTaylorSeriesMajorant
import Mathlib.Algebra.Polynomial.Coeff

/-!
Measurability of the literal uncut direct-Taylor target-Gram determinant.

`Lp` deliberately has no ambient measurable-space structure here.  Instead,
each adjoint coordinate is expanded as a finite real sum of measurable Taylor
coefficients, which makes the four Gram entries and their determinant Borel.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The polynomial representative of a degree-`M` Taylor truncation is a
finite linear combination of fixed monomial representatives. -/
theorem sourcePolynomialTestL2_sourceTaylorPolynomial_eq_sum
    (f : ℝ → ℝ) (M : ℕ) :
    sourcePolynomialTestL2 (sourceTaylorPolynomial f M) =
      ∑ m ∈ Finset.range (M + 1),
        sourceTaylorCoefficient f m • sourcePolynomialTestL2 (Polynomial.X ^ m) := by
  unfold sourceTaylorPolynomial sourceTaylorCoefficient
  change sourcePolynomialTestL2LinearMap (∑ m ∈ Finset.range (M + 1),
    Polynomial.C ((m.factorial : ℝ)⁻¹ *
      iteratedDerivWithin m (sourceTaylorRescaled f) (Icc 0 1) 0) * Polynomial.X ^ m) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [← Polynomial.smul_eq_C_mul, map_smul, sourcePolynomialTestL2LinearMap_apply]

/-- The scalar correlation of a direct Taylor polynomial with a fixed test
function.  This is the measurable scalar replacement for an `Lp`-valued map. -/
def sourceTaylorCorrelation (f : ℝ → ℝ) (M : ℕ)
    (g : Lp ℝ 2 normalizedIntervalMeasure) : ℝ :=
  inner ℝ (sourcePolynomialTestL2 (sourceTaylorPolynomial f M)) g

/-- A Taylor correlation is a finite real sum whose only variable factors are
the boundary Taylor coefficients. -/
theorem sourceTaylorCorrelation_eq_sum (f : ℝ → ℝ) (M : ℕ)
    (g : Lp ℝ 2 normalizedIntervalMeasure) :
    sourceTaylorCorrelation f M g =
      ∑ m ∈ Finset.range (M + 1),
        sourceTaylorCoefficient f m * inner ℝ (sourcePolynomialTestL2 (Polynomial.X ^ m)) g := by
  unfold sourceTaylorCorrelation
  rw [sourcePolynomialTestL2_sourceTaylorPolynomial_eq_sum, sum_inner]
  simp only [real_inner_smul_left]

/-- The Taylor correlation of a lifted outer feature with a fixed test
function is Borel in the non-amplitude environment. -/
theorem measurable_sourceTaylorCorrelation_outerFeature_nonAmplitudeEnvironmentLift
    {n r : ℕ} (k : Fin n) (M : ℕ) (g : Lp ℝ 2 normalizedIntervalMeasure) :
    Measurable (fun e : NonAmplitudeEnvironment n r =>
      sourceTaylorCorrelation
        (outerFeature (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
          (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 k) M g) := by
  rw [show (fun e : NonAmplitudeEnvironment n r =>
      sourceTaylorCorrelation
        (outerFeature (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
          (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 k) M g) =
    fun e => ∑ m ∈ Finset.range (M + 1),
      sourceTaylorCoefficient
        (outerFeature (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
          (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 k) m *
        inner ℝ (sourcePolynomialTestL2 (Polynomial.X ^ m)) g by
      funext e
      exact sourceTaylorCorrelation_eq_sum _ M g]
  apply Finset.measurable_sum
  intro m hm
  exact (measurable_const.mul
    (measurable_outerFeature_nonAmplitudeEnvironmentLift_sourceTaylor_coefficient k m)).mul
      measurable_const

private theorem sum_shiftedLegendreHilbertSingleLinearMap_apply
    {r : ℕ} (f : Option (Fin r) → Lp ℝ 2 normalizedIntervalMeasure)
    (q : Option (Fin r)) :
    (∑ q', shiftedLegendreHilbertSingleLinearMap q' (f q')) q = f q := by
  change (PiLp.projₗ (𝕜 := ℝ)
    (β := fun _ : Option (Fin r) => Lp ℝ 2 normalizedIntervalMeasure) 2 q)
      (∑ q', shiftedLegendreHilbertSingleLinearMap q' (f q')) = f q
  rw [map_sum, Finset.sum_eq_single q]
  · rw [shiftedLegendreHilbertSingleLinearMap_apply]
    change PiLp.single
      (β := fun _ : Option (Fin r) => Lp ℝ 2 normalizedIntervalMeasure) 2 q (f q) q = f q
    rw [PiLp.single_eq_same]
  · intro q' _ hq'
    rw [shiftedLegendreHilbertSingleLinearMap_apply]
    change PiLp.single
      (β := fun _ : Option (Fin r) => Lp ℝ 2 normalizedIntervalMeasure) 2 q' (f q') q = 0
    rw [PiLp.single_eq_of_ne 2 (Ne.symm hq')]
  · simp

/-- The direct-Taylor output column on a Euclidean basis vector is the
source-normalized Taylor representative of its corresponding outer feature. -/
theorem sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorCompression_basisFun
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) (k : Fin n) :
    sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorCompression e M
        (EuclideanSpace.basisFun (Fin n) ℝ k) =
      (Real.sqrt (n : ℝ))⁻¹ • sourcePolynomialTestL2
        (sourceTaylorPolynomial
          (outerFeature (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
            (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 k) M) := by
  change sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompressionAmbient e M
      (EuclideanSpace.basisFun (Fin n) ℝ k) none = _
  rw [sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompressionAmbient_apply,
    sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompression_apply,
    sourceInitialAmplitudeDirectTaylorL2HilbertCompression_apply]
  rw [initialAmplitudeDirectTaylorL2HilbertCompression_coe_apply,
    initialAmplitudeDirectTaylorL2HilbertCompressionAmbient_apply]
  rw [sum_shiftedLegendreHilbertSingleLinearMap_apply]
  change sourcePolynomialTestL2
    (∑ k', ((Real.sqrt (n : ℝ))⁻¹ •
      (EuclideanSpace.equiv (Fin n) ℝ) (EuclideanSpace.basisFun (Fin n) ℝ k)) k' •
      sourceTaylorPolynomial
        (outerFeature (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
          (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 k') M) = _
  have hcoordinate : (EuclideanSpace.equiv (Fin n) ℝ)
      (EuclideanSpace.basisFun (Fin n) ℝ k) = Pi.single k 1 := by
    rw [EuclideanSpace.basisFun_apply]
    rfl
  rw [hcoordinate]
  simp [Pi.single_apply]
  rw [sourcePolynomialTestL2_smul]

/-- Each coordinate of the direct-Taylor adjoint is a source-normalized
Taylor correlation. -/
theorem sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorCompression_adjoint_apply
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ)
    (f : Lp ℝ 2 normalizedIntervalMeasure) (k : Fin n) :
    ContinuousLinearMap.adjoint
      (sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorCompression e M) f k =
      (Real.sqrt (n : ℝ))⁻¹ * sourceTaylorCorrelation
        (outerFeature (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
          (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 k) M f := by
  calc
    ContinuousLinearMap.adjoint
        (sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorCompression e M) f k =
        inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ k)
          (ContinuousLinearMap.adjoint
            (sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorCompression e M) f) := by
          rw [EuclideanSpace.basisFun_inner]
    _ = inner ℝ
        (sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorCompression e M
          (EuclideanSpace.basisFun (Fin n) ℝ k)) f := by
          rw [ContinuousLinearMap.adjoint_inner_right]
    _ = _ := by
      rw [sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorCompression_basisFun]
      simp only [inner_smul_left, starRingEnd_apply, star_trivial, sourceTaylorCorrelation]

/-- Every entry of the raw target Gram is a finite sum of products of the
scalar direct-Taylor adjoint coordinates. -/
theorem directTaylorCompressionTargetGram_entry_eq_sum
    (target : RealTrigPolynomial) {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (M : ℕ) (i j : Fin 2) :
    target.directTaylorCompressionTargetGram e M i j =
      ∑ k, ((Real.sqrt (n : ℝ))⁻¹ * sourceTaylorCorrelation
        (outerFeature (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
          (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 k) M
        (target.centeredTargetL2Basis i)) *
        ((Real.sqrt (n : ℝ))⁻¹ * sourceTaylorCorrelation
          (outerFeature (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
            (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 k) M
          (target.centeredTargetL2Basis j)) := by
  rw [RealTrigPolynomial.directTaylorCompressionTargetGram, Matrix.gram_apply,
    PiLp.inner_apply]
  simp_rw [sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorCompression_adjoint_apply]
  simp_rw [Real.inner_apply]

/-- A raw direct-Taylor target-Gram entry is Borel in the non-amplitude
environment. -/
theorem measurable_directTaylorCompressionTargetGram_entry
    (target : RealTrigPolynomial) {n r : ℕ} (M : ℕ) (i j : Fin 2) :
    Measurable (fun e : NonAmplitudeEnvironment n r =>
      target.directTaylorCompressionTargetGram e M i j) := by
  rw [show (fun e : NonAmplitudeEnvironment n r =>
      target.directTaylorCompressionTargetGram e M i j) =
      fun e => ∑ k, ((Real.sqrt (n : ℝ))⁻¹ * sourceTaylorCorrelation
        (outerFeature (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
          (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 k) M
        (target.centeredTargetL2Basis i)) *
        ((Real.sqrt (n : ℝ))⁻¹ * sourceTaylorCorrelation
          (outerFeature (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
            (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 k) M
          (target.centeredTargetL2Basis j)) by
      funext e
      exact directTaylorCompressionTargetGram_entry_eq_sum target e M i j]
  apply Finset.measurable_sum
  intro k hk
  exact
    (measurable_const.mul
      (measurable_sourceTaylorCorrelation_outerFeature_nonAmplitudeEnvironmentLift k M
        (target.centeredTargetL2Basis i))).mul
      (measurable_const.mul
        (measurable_sourceTaylorCorrelation_outerFeature_nonAmplitudeEnvironmentLift k M
          (target.centeredTargetL2Basis j)))

/-- The literal uncut direct-Taylor target-Gram determinant is Borel. -/
theorem measurable_directTaylorCompressionTargetGram_det
    (target : RealTrigPolynomial) {n r : ℕ} (M : ℕ) :
    Measurable (fun e : NonAmplitudeEnvironment n r =>
      (target.directTaylorCompressionTargetGram e M).det) := by
  exact target.measurable_directTaylorCompressionTargetGram_det_of_measurable_entries M
    (measurable_directTaylorCompressionTargetGram_entry target M)

/-- A determinant lower-tail event for the raw uncut direct-Taylor target
Gram is measurable in the non-amplitude environment. -/
theorem measurableSet_directTaylorCompressionTargetGramDetLowerEvent
    (target : RealTrigPolynomial) {n r : ℕ} (M : ℕ) (d : ℝ) :
    MeasurableSet (target.directTaylorCompressionTargetGramDetLowerEvent
      (n := n) (r := r) M d) := by
  exact target.measurableSet_directTaylorCompressionTargetGramDetLowerEvent_of_measurable_det M d
    (measurable_directTaylorCompressionTargetGram_det target M)

/-- The full-initialization lift of the raw determinant lower-tail event is
measurable. -/
theorem measurableSet_initializationDirectTaylorCompressionTargetGramDetLowerEvent
    (target : RealTrigPolynomial) {n r : ℕ} (M : ℕ) (d : ℝ) :
    MeasurableSet (target.initializationDirectTaylorCompressionTargetGramDetLowerEvent
      (n := n) (r := r) M d) := by
  unfold RealTrigPolynomial.initializationDirectTaylorCompressionTargetGramDetLowerEvent
  apply MeasurableSet.preimage
  · exact measurableSet_directTaylorCompressionTargetGramDetLowerEvent target M d
  · unfold nonAmplitudeEnvironmentTuple
    exact measurable_pi_lambda _ fun j => measurable_pi_apply (j : InitializationCoordinate n r)

end

end MMNNTrain
