import MMNNTrain.InitializationDirectTaylorH10EuclideanGram
import MMNNTrain.InitializationParametricTaylorMeasurability
import MMNNTrain.InitializationTaylorSeriesMajorant
import Mathlib.Algebra.Polynomial.Coeff

/-!
Finite Taylor-coefficient formulas for the direct `H^10` Gram matrix.

The direct smooth-core Gram is finite-dimensional, but its codomain is a
Hilbert space without an ambient measurable structure.  This file avoids
measuring that space: every Gram entry is expanded into a finite real sum of
boundary Taylor coefficients and fixed monomial-jet inner products.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

private def matrixToPi {n : ℕ} : Matrix (Fin n) (Fin n) ℝ → Fin n → Fin n → ℝ :=
  fun A k l ↦ A k l

local instance matrixMeasurableSpace (n : ℕ) :
    MeasurableSpace (Matrix (Fin n) (Fin n) ℝ) :=
  MeasurableSpace.comap matrixToPi inferInstance

private theorem normalizedIntervalH10JetOfContDiff_congr {f g : ℝ → ℝ}
    (hfg : f = g) (hf : ContDiff ℝ 10 f) (hg : ContDiff ℝ 10 g) :
    normalizedIntervalH10JetOfContDiff f hf =
      normalizedIntervalH10JetOfContDiff g hg := by
  subst g
  rfl

/-- The smooth-core polynomial-jet map preserves finite polynomial sums. -/
theorem sourcePolynomialH10Jet_sum {ι : Type*} (s : Finset ι)
    (p : ι → Polynomial ℝ) :
    sourcePolynomialH10Jet (∑ i ∈ s, p i) = ∑ i ∈ s, sourcePolynomialH10Jet (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using sourcePolynomialH10Jet_zero
  | insert i s his ih =>
      rw [Finset.sum_insert his, sourcePolynomialH10Jet_add, ih, Finset.sum_insert his]

/-- The smooth-core jet of a Taylor polynomial is its exact finite monomial
jet synthesis. -/
theorem sourcePolynomialH10Jet_sourceTaylorPolynomial_eq_sum
    (f : ℝ → ℝ) (M : ℕ) :
    sourcePolynomialH10Jet (sourceTaylorPolynomial f M) =
      ∑ m ∈ Finset.range (M + 1),
        sourceTaylorCoefficient f m • sourcePolynomialH10Jet (Polynomial.X ^ m) := by
  unfold sourceTaylorPolynomial sourceTaylorCoefficient
  rw [sourcePolynomialH10Jet_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [← Polynomial.smul_eq_C_mul, sourcePolynomialH10Jet_smul]

/-- The unstandardized source function underlying one direct-Taylor output or
hidden-response column. -/
def initialAmplitudeDirectTaylorColumnSourceFunction {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (q : Option (Fin r)) (k : Fin n) : ℝ → ℝ :=
  match q with
  | none => outerFeature (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
      (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 k
  | some i => outerWeightCosineFeature (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
      (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 k i

/-- The existing direct-Taylor column polynomial is exactly the Taylor
polynomial of its displayed source function. -/
theorem initialAmplitudeDirectTaylorColumnPolynomial_eq_sourceTaylorPolynomial
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (q : Option (Fin r))
    (k : Fin n) (M : ℕ) :
    initialAmplitudeDirectTaylorColumnPolynomial e q k M =
      sourceTaylorPolynomial (initialAmplitudeDirectTaylorColumnSourceFunction e q k) M := by
  cases q <;> rfl

/-- Every Taylor coefficient of a literal direct source column is measurable
in the frozen non-amplitude environment. -/
theorem measurable_sourceTaylorCoefficient_initialAmplitudeDirectTaylorColumn
    {n r : ℕ} (q : Option (Fin r)) (k : Fin n) (m : ℕ) :
    Measurable (fun e : NonAmplitudeEnvironment n r ↦
      sourceTaylorCoefficient (initialAmplitudeDirectTaylorColumnSourceFunction e q k) m) := by
  cases q with
  | none =>
      unfold sourceTaylorCoefficient initialAmplitudeDirectTaylorColumnSourceFunction
      exact measurable_const.mul
        (measurable_outerFeature_nonAmplitudeEnvironmentLift_sourceTaylor_coefficient k m)
  | some i =>
      unfold sourceTaylorCoefficient initialAmplitudeDirectTaylorColumnSourceFunction
      exact measurable_const.mul
        (measurable_outerWeightCosineFeature_nonAmplitudeEnvironmentLift_sourceTaylor_coefficient
          k i m)

/-- One standardized direct-Taylor smooth-core column is a scaled Taylor
polynomial jet of its literal source function. -/
theorem sourceInitialAmplitudeDirectTaylorColumnH10Jet_eq_scaledTaylorJet
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (q : Option (Fin r))
    (k : Fin n) (M : ℕ) :
    sourceInitialAmplitudeDirectTaylorColumnH10Jet e q k M =
      (Real.sqrt (n : ℝ))⁻¹ • sourcePolynomialH10Jet
        (sourceTaylorPolynomial (initialAmplitudeDirectTaylorColumnSourceFunction e q k) M) := by
  have hfun : sourceInitialAmplitudeDirectTaylorColumnFunction e q k M =
      (fun x ↦ (Real.sqrt (n : ℝ))⁻¹ *
        sourcePolynomialTest
          (sourceTaylorPolynomial (initialAmplitudeDirectTaylorColumnSourceFunction e q k) M) x) := by
    funext x
    simp [sourceInitialAmplitudeDirectTaylorColumnFunction,
      initialAmplitudeDirectTaylorColumnPolynomial_eq_sourceTaylorPolynomial]
  unfold sourceInitialAmplitudeDirectTaylorColumnH10Jet sourcePolynomialH10Jet
  calc
    normalizedIntervalH10JetOfContDiff
        (sourceInitialAmplitudeDirectTaylorColumnFunction e q k M)
        (sourceInitialAmplitudeDirectTaylorColumnContDiff e q k M) =
      normalizedIntervalH10JetOfContDiff
        (fun x ↦ (Real.sqrt (n : ℝ))⁻¹ *
          sourcePolynomialTest
            (sourceTaylorPolynomial (initialAmplitudeDirectTaylorColumnSourceFunction e q k) M) x)
        ((contDiff_const.mul
          (contDiff_sourcePolynomialTest
            (sourceTaylorPolynomial (initialAmplitudeDirectTaylorColumnSourceFunction e q k) M) 10))) :=
      normalizedIntervalH10JetOfContDiff_congr hfun
        (sourceInitialAmplitudeDirectTaylorColumnContDiff e q k M) _
    _ = _ := normalizedIntervalH10JetOfContDiff_const_mul _ _ _

/-- The standardized direct-Taylor smooth-core column has an exact finite
monomial-jet coefficient synthesis. -/
theorem sourceInitialAmplitudeDirectTaylorColumnH10Jet_eq_sum
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (q : Option (Fin r))
    (k : Fin n) (M : ℕ) :
    sourceInitialAmplitudeDirectTaylorColumnH10Jet e q k M =
      ∑ m ∈ Finset.range (M + 1),
        ((Real.sqrt (n : ℝ))⁻¹ *
          sourceTaylorCoefficient (initialAmplitudeDirectTaylorColumnSourceFunction e q k) m) •
          sourcePolynomialH10Jet (Polynomial.X ^ m) := by
  rw [sourceInitialAmplitudeDirectTaylorColumnH10Jet_eq_scaledTaylorJet,
    sourcePolynomialH10Jet_sourceTaylorPolynomial_eq_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [smul_smul]

/-- The scalar smooth-core Gram entry of two direct-Taylor columns. -/
def sourceInitialAmplitudeDirectTaylorColumnH10JetGramEntry {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (q : Option (Fin r))
    (k l : Fin n) (M : ℕ) : ℝ :=
  inner ℝ (sourceInitialAmplitudeDirectTaylorColumnH10Jet e q k M)
    (sourceInitialAmplitudeDirectTaylorColumnH10Jet e q l M)

/-- A scalar direct-Taylor smooth-core Gram entry is a finite real polynomial
in measurable Taylor coefficients, with only fixed monomial-jet constants. -/
theorem sourceInitialAmplitudeDirectTaylorColumnH10JetGramEntry_eq_sum
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (q : Option (Fin r))
    (k l : Fin n) (M : ℕ) :
    sourceInitialAmplitudeDirectTaylorColumnH10JetGramEntry e q k l M =
      ∑ m ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1),
        ((Real.sqrt (n : ℝ))⁻¹ *
          sourceTaylorCoefficient (initialAmplitudeDirectTaylorColumnSourceFunction e q k) m) *
          (((Real.sqrt (n : ℝ))⁻¹ *
            sourceTaylorCoefficient (initialAmplitudeDirectTaylorColumnSourceFunction e q l) j) *
            inner ℝ (sourcePolynomialH10Jet (Polynomial.X ^ m))
              (sourcePolynomialH10Jet (Polynomial.X ^ j))) := by
  unfold sourceInitialAmplitudeDirectTaylorColumnH10JetGramEntry
  rw [sourceInitialAmplitudeDirectTaylorColumnH10Jet_eq_sum,
    sourceInitialAmplitudeDirectTaylorColumnH10Jet_eq_sum, sum_inner]
  simp_rw [inner_sum]
  simp only [real_inner_smul_left, real_inner_smul_right]
  apply Finset.sum_congr rfl
  intro m hm
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- Each scalar direct-Taylor smooth-core Gram entry is measurable in the
frozen non-amplitude environment. -/
theorem measurable_sourceInitialAmplitudeDirectTaylorColumnH10JetGramEntry
    {n r : ℕ} (q : Option (Fin r)) (k l : Fin n) (M : ℕ) :
    Measurable (fun e : NonAmplitudeEnvironment n r ↦
      sourceInitialAmplitudeDirectTaylorColumnH10JetGramEntry e q k l M) := by
  rw [show (fun e : NonAmplitudeEnvironment n r ↦
      sourceInitialAmplitudeDirectTaylorColumnH10JetGramEntry e q k l M) =
      fun e ↦ ∑ m ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1),
        ((Real.sqrt (n : ℝ))⁻¹ *
          sourceTaylorCoefficient (initialAmplitudeDirectTaylorColumnSourceFunction e q k) m) *
          (((Real.sqrt (n : ℝ))⁻¹ *
            sourceTaylorCoefficient (initialAmplitudeDirectTaylorColumnSourceFunction e q l) j) *
            inner ℝ (sourcePolynomialH10Jet (Polynomial.X ^ m))
              (sourcePolynomialH10Jet (Polynomial.X ^ j))) by
        funext e
        exact sourceInitialAmplitudeDirectTaylorColumnH10JetGramEntry_eq_sum e q k l M]
  apply Finset.measurable_sum
  intro m hm
  apply Finset.measurable_sum
  intro j hj
  exact
    (measurable_const.mul
      (measurable_sourceTaylorCoefficient_initialAmplitudeDirectTaylorColumn q k m)).mul
      ((measurable_const.mul
        (measurable_sourceTaylorCoefficient_initialAmplitudeDirectTaylorColumn q l j)).mul
        measurable_const)

/-- The inner product of two assembled direct-Taylor smooth-core field columns
is the finite sum of their componentwise scalar Gram entries. -/
theorem inner_sourceInitialAmplitudeDirectTaylorH10JetFieldColumn_eq_sum
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) (k l : Fin n) :
    inner ℝ (sourceInitialAmplitudeDirectTaylorH10JetFieldColumn e M k)
      (sourceInitialAmplitudeDirectTaylorH10JetFieldColumn e M l) =
      ∑ q, sourceInitialAmplitudeDirectTaylorColumnH10JetGramEntry e q k l M := by
  unfold sourceInitialAmplitudeDirectTaylorH10JetFieldColumn
  simp only [PiLp.inner_apply, PiLp.toLp_apply,
    sourceInitialAmplitudeDirectTaylorColumnH10JetGramEntry]

/-- The Euclidean direct-Taylor smooth-core compression maps a standard basis
vector to the corresponding assembled source column. -/
theorem sourceInitialAmplitudeDirectTaylorH10JetEuclideanCompressionAmbient_basisFun
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) (k : Fin n) :
    sourceInitialAmplitudeDirectTaylorH10JetEuclideanCompressionAmbient e M
        (EuclideanSpace.basisFun (Fin n) ℝ k) =
      sourceInitialAmplitudeDirectTaylorH10JetFieldColumn e M k := by
  change sourceInitialAmplitudeDirectTaylorH10JetLinearMap e M
      ((EuclideanSpace.equiv (Fin n) ℝ) (EuclideanSpace.basisFun (Fin n) ℝ k)) = _
  have hcoordinate : (EuclideanSpace.equiv (Fin n) ℝ)
      (EuclideanSpace.basisFun (Fin n) ℝ k) = Pi.single k 1 := by
    rw [EuclideanSpace.basisFun_apply]
    rfl
  rw [hcoordinate, sourceInitialAmplitudeDirectTaylorH10JetLinearMap_apply]
  simp [Pi.single_apply]

/-- Every standard-basis entry of the exact `H^10` Gram matrix is the inner
product of the corresponding direct-Taylor smooth-core field columns. -/
theorem sourceInitialAmplitudeDirectTaylorH10JetEuclideanGramMatrix_apply_eq_inner
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) (k l : Fin n) :
    sourceInitialAmplitudeDirectTaylorH10JetEuclideanGramMatrix e M k l =
      inner ℝ (sourceInitialAmplitudeDirectTaylorH10JetFieldColumn e M k)
        (sourceInitialAmplitudeDirectTaylorH10JetFieldColumn e M l) := by
  letI : FiniteDimensional ℝ (directTaylorH10HilbertSubspace r M) :=
    finiteDimensional_directTaylorH10HilbertSubspace r M
  have hgram : inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ k)
      (sourceInitialAmplitudeDirectTaylorH10JetEuclideanGram e M
        (EuclideanSpace.basisFun (Fin n) ℝ l)) =
      inner ℝ (sourceInitialAmplitudeDirectTaylorH10JetFieldColumn e M k)
        (sourceInitialAmplitudeDirectTaylorH10JetFieldColumn e M l) := by
    rw [sourceInitialAmplitudeDirectTaylorH10JetEuclideanGram,
      sourceInitialAmplitudeDirectTaylorH10JetEuclideanCompressionAdjoint,
      LinearMap.comp_apply, LinearMap.adjoint_inner_right]
    change inner ℝ
      (sourceInitialAmplitudeDirectTaylorH10JetEuclideanCompressionAmbient e M
        (EuclideanSpace.basisFun (Fin n) ℝ k))
      (sourceInitialAmplitudeDirectTaylorH10JetEuclideanCompressionAmbient e M
        (EuclideanSpace.basisFun (Fin n) ℝ l)) = _
    rw [sourceInitialAmplitudeDirectTaylorH10JetEuclideanCompressionAmbient_basisFun,
      sourceInitialAmplitudeDirectTaylorH10JetEuclideanCompressionAmbient_basisFun]
  unfold sourceInitialAmplitudeDirectTaylorH10JetEuclideanGramMatrix
  rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
  rw [← EuclideanSpace.basisFun_inner]
  exact hgram

/-- Every entry of the direct `H^10` Gram matrix is an explicit finite sum of
measurable source Taylor coefficients. -/
theorem sourceInitialAmplitudeDirectTaylorH10JetEuclideanGramMatrix_apply_eq_sum
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) (k l : Fin n) :
    sourceInitialAmplitudeDirectTaylorH10JetEuclideanGramMatrix e M k l =
      ∑ q, ∑ m ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1),
        ((Real.sqrt (n : ℝ))⁻¹ *
          sourceTaylorCoefficient (initialAmplitudeDirectTaylorColumnSourceFunction e q k) m) *
          (((Real.sqrt (n : ℝ))⁻¹ *
            sourceTaylorCoefficient (initialAmplitudeDirectTaylorColumnSourceFunction e q l) j) *
            inner ℝ (sourcePolynomialH10Jet (Polynomial.X ^ m))
              (sourcePolynomialH10Jet (Polynomial.X ^ j))) := by
  rw [sourceInitialAmplitudeDirectTaylorH10JetEuclideanGramMatrix_apply_eq_inner,
    inner_sourceInitialAmplitudeDirectTaylorH10JetFieldColumn_eq_sum]
  apply Finset.sum_congr rfl
  intro q hq
  exact sourceInitialAmplitudeDirectTaylorColumnH10JetGramEntry_eq_sum e q k l M

/-- The exact direct-Taylor `H^10` Euclidean Gram matrix is measurable in the
non-amplitude environment. -/
theorem measurable_sourceInitialAmplitudeDirectTaylorH10JetEuclideanGramMatrix
    {n r : ℕ} (M : ℕ) :
      Measurable (fun e : NonAmplitudeEnvironment n r ↦
      sourceInitialAmplitudeDirectTaylorH10JetEuclideanGramMatrix e M) := by
  rw [measurable_comap_iff]
  change Measurable (fun e : NonAmplitudeEnvironment n r ↦
    fun k : Fin n ↦ fun l : Fin n ↦
      sourceInitialAmplitudeDirectTaylorH10JetEuclideanGramMatrix e M k l)
  apply measurable_pi_lambda
  intro k
  apply measurable_pi_lambda
  intro l
  rw [show (fun e : NonAmplitudeEnvironment n r ↦
      sourceInitialAmplitudeDirectTaylorH10JetEuclideanGramMatrix e M k l) =
      fun e ↦ ∑ q, sourceInitialAmplitudeDirectTaylorColumnH10JetGramEntry e q k l M by
        funext e
        rw [sourceInitialAmplitudeDirectTaylorH10JetEuclideanGramMatrix_apply_eq_inner,
          inner_sourceInitialAmplitudeDirectTaylorH10JetFieldColumn_eq_sum]]
  apply Finset.measurable_sum
  intro q hq
  exact measurable_sourceInitialAmplitudeDirectTaylorColumnH10JetGramEntry q k l M

end

end MMNNTrain
