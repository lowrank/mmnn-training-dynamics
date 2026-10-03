import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorConditionalCovarianceMarkov
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorConditionalResidualSectionGaussian
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorConditionalResidualEnvelope
import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedChordConditionalAmplitudeTailTransport

/-!
The fixed-reference five-test small-ball reduction on one frozen fibre.

The Markov covariance step leaves a lower tail for the deterministic reference
cosine covariance.  Rather than assert an impossible global coercivity bound,
this module isolates the exact finite-test domination needed for that one
quadratic form.  A five-dimensional singular-value margin for those tests then
gives the desired fifth-power reference-energy small ball.

Constructing a suitable cosine-adapted five-test family and proving its
domination uniformly on the required environment event remain analytic input.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

/-- The conditional reference covariance has the literal normalized cosine
sum-of-squares quadratic form. -/
theorem inner_frozenHiddenTaylorConditionalReferenceCosineCovariance_apply
    (n r M : ℕ) (e : NonAmplitudeEnvironment n r)
    (f : Lp ℝ 2 normalizedIntervalMeasure) :
    inner ℝ (frozenHiddenTaylorConditionalReferenceCosineCovariance n r M e f) f =
      (1 / 3 : ℝ) * (n : ℝ)⁻¹ * ∑ k,
        (inner ℝ
          (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M
            (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
            (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) k) f) ^ 2 :=
  by
  simpa only [frozenHiddenTaylorConditionalReferenceCosineCovariance] using
    inner_outerWeightMatrixEnvironmentFrozenHiddenTaylorReferenceCosineCovariance_apply n r M
      (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
      (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) f

/-- A finite test family is reference-cosine dominated when its squared
analysis norm is bounded by three times the literal reference energy. -/
def frozenHiddenTaylorConditionalReferenceCosineFiniteTestDomination
    {m n r M : ℕ} (e : NonAmplitudeEnvironment n r)
    (tests : Fin m → Lp ℝ 2 normalizedIntervalMeasure) : Prop :=
  ∀ f : Lp ℝ 2 normalizedIntervalMeasure,
    ‖RealTrigPolynomial.sourceInitialAmplitudeOutputFiniteTestPostcompose tests f‖ ^ 2 ≤
      3 * inner ℝ (frozenHiddenTaylorConditionalReferenceCosineCovariance n r M e f) f

/-- A finite matrix combines the normalized frozen cosine rows into a finite
test family.  Taking five rows is the intended small-ball specialization. -/
def frozenHiddenTaylorConditionalReferenceCosineRowCombinationTests
    {m n r M : ℕ} (e : NonAmplitudeEnvironment n r)
    (P : Matrix (Fin m) (Fin n) ℝ) : Fin m → Lp ℝ 2 normalizedIntervalMeasure :=
  fun i ↦ (Real.sqrt (n : ℝ))⁻¹ • ∑ k, P i k •
    outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M
      (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
      (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) k

/-- The full normalized frozen cosine family is the identity row combination.
It eliminates any separate test-row selection from the reference-energy
domination step. -/
def frozenHiddenTaylorConditionalReferenceCosineAllTests
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) :
    Fin n → Lp ℝ 2 normalizedIntervalMeasure :=
  frozenHiddenTaylorConditionalReferenceCosineRowCombinationTests
    (n := n) (r := r) (M := M) e (1 : Matrix (Fin n) (Fin n) ℝ)

/-- One row-combination test has the expected normalized cosine-analysis
formula. -/
theorem sourceInitialAmplitudeOutputFiniteTestPostcompose_referenceCosineRowCombination_apply
    {m n r M : ℕ} (e : NonAmplitudeEnvironment n r)
    (P : Matrix (Fin m) (Fin n) ℝ) (f : Lp ℝ 2 normalizedIntervalMeasure) (i : Fin m) :
    RealTrigPolynomial.sourceInitialAmplitudeOutputFiniteTestPostcompose
      (frozenHiddenTaylorConditionalReferenceCosineRowCombinationTests
        (n := n) (r := r) (M := M) e P) f i =
      (Real.sqrt (n : ℝ))⁻¹ * ∑ k, P i k *
        inner ℝ
          (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M
            (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
            (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) k) f := by
  unfold frozenHiddenTaylorConditionalReferenceCosineRowCombinationTests
  rw [RealTrigPolynomial.sourceInitialAmplitudeOutputFiniteTestPostcompose_apply,
    inner_smul_left, sum_inner]
  simp only [inner_smul_left, starRingEnd_apply, star_trivial]

/-- A squared-Euclidean contraction of the row matrix proves the required
reference-cosine domination for its combined tests. -/
theorem frozenHiddenTaylorConditionalReferenceCosineFiniteTestDomination_of_rowContraction
    {m n r M : ℕ} (e : NonAmplitudeEnvironment n r)
    (P : Matrix (Fin m) (Fin n) ℝ)
    (hcontraction : ∀ a : Fin n → ℝ,
      ∑ i, (∑ k, P i k * a k) ^ 2 ≤ ∑ k, a k ^ 2) :
    frozenHiddenTaylorConditionalReferenceCosineFiniteTestDomination
      (n := n) (r := r) (M := M) e
      (frozenHiddenTaylorConditionalReferenceCosineRowCombinationTests
        (n := n) (r := r) (M := M) e P) := by
  intro f
  let a : Fin n → ℝ := fun k ↦
    inner ℝ
      (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) k) f
  have htest (i : Fin m) :
      RealTrigPolynomial.sourceInitialAmplitudeOutputFiniteTestPostcompose
        (frozenHiddenTaylorConditionalReferenceCosineRowCombinationTests
          (n := n) (r := r) (M := M) e P) f i =
        (Real.sqrt (n : ℝ))⁻¹ * ∑ k, P i k * a k := by
    simpa only [a] using
      sourceInitialAmplitudeOutputFiniteTestPostcompose_referenceCosineRowCombination_apply
        (n := n) (r := r) (M := M) e P f i
  have hscale : ((Real.sqrt (n : ℝ))⁻¹) ^ 2 = (n : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    ∑ i, (RealTrigPolynomial.sourceInitialAmplitudeOutputFiniteTestPostcompose
        (frozenHiddenTaylorConditionalReferenceCosineRowCombinationTests
          (n := n) (r := r) (M := M) e P) f i) ^ 2 =
      ∑ i, ((Real.sqrt (n : ℝ))⁻¹ * ∑ k, P i k * a k) ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [htest i]
    _ = ((Real.sqrt (n : ℝ))⁻¹) ^ 2 * ∑ i, (∑ k, P i k * a k) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = (n : ℝ)⁻¹ * ∑ i, (∑ k, P i k * a k) ^ 2 := by rw [hscale]
    _ ≤ (n : ℝ)⁻¹ * ∑ k, a k ^ 2 :=
      mul_le_mul_of_nonneg_left (hcontraction a) (by positivity)
    _ = 3 * inner ℝ (frozenHiddenTaylorConditionalReferenceCosineCovariance n r M e f) f := by
      rw [inner_frozenHiddenTaylorConditionalReferenceCosineCovariance_apply]
      dsimp only [a]
      ring

/-- The identity matrix contracts the finite Euclidean row energy exactly. -/
theorem frozenHiddenTaylorConditionalReferenceCosine_identity_rowContraction
    {n : ℕ} (a : Fin n → ℝ) :
    ∑ i, (∑ k, (1 : Matrix (Fin n) (Fin n) ℝ) i k * a k) ^ 2 ≤ ∑ k, a k ^ 2 := by
  simp [Matrix.one_apply]

/-- All normalized frozen cosine rows are reference-cosine dominated with no
analytic row-selection premise. -/
theorem frozenHiddenTaylorConditionalReferenceCosineAllTests_domination
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) :
    frozenHiddenTaylorConditionalReferenceCosineFiniteTestDomination
      (n := n) (r := r) (M := M) e
      (frozenHiddenTaylorConditionalReferenceCosineAllTests (n := n) (r := r) (M := M) e) := by
  exact frozenHiddenTaylorConditionalReferenceCosineFiniteTestDomination_of_rowContraction
    (n := n) (r := r) (M := M) e (1 : Matrix (Fin n) (Fin n) ℝ)
    frozenHiddenTaylorConditionalReferenceCosine_identity_rowContraction

/-- The literal finite-test field is continuous in the Euclidean standardized
amplitude on a frozen fibre. -/
theorem continuous_frozenHiddenTaylorConditionalResidualSectionFiniteTestField
    {m n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (target v : ℝ → ℝ) (htarget : Continuous target) (hv : Continuous v)
    (tests : Fin m → Lp ℝ 2 normalizedIntervalMeasure) :
    Continuous (fun xi : InitialAmplitudeEuclideanSpace n ↦
      frozenHiddenTaylorConditionalResidualSectionFiniteTestField (M := M)
        e target v htarget hv tests xi) :=
  by
  exact (RealTrigPolynomial.sourceInitialAmplitudeOutputFiniteTestPostcompose tests).continuous.comp
    (continuous_frozenHiddenTaylorConditionalResidualSectionL2 hn e target v htarget hv)

/-- A finite-test norm sublevel is Borel in the frozen Euclidean amplitude. -/
theorem measurableSet_frozenHiddenTaylorConditionalResidualSectionFiniteTestField_norm_le
    {m n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (target v : ℝ → ℝ) (htarget : Continuous target) (hv : Continuous v)
    (tests : Fin m → Lp ℝ 2 normalizedIntervalMeasure) (u : ℝ) :
    MeasurableSet {xi |
      ‖frozenHiddenTaylorConditionalResidualSectionFiniteTestField (M := M)
          e target v htarget hv tests xi‖ ≤ u} :=
  measurableSet_le
    (continuous_frozenHiddenTaylorConditionalResidualSectionFiniteTestField
      hn e target v htarget hv tests).norm.measurable
    measurable_const

/-- The finite-test fifth-small-ball estimate transported to the exact
conditional Euclidean-amplitude law. -/
theorem measure_map_frozenHiddenTaylorConditionalResidualSectionFiniteTestField_norm_le
    {m n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (target v : ℝ → ℝ) (htarget : Continuous target) (hv : Continuous v)
    (tests : Fin m → Lp ℝ 2 normalizedIntervalMeasure) {sigma u : ℝ} (hsigma : 0 < sigma)
    (hsingular : sigma ≤ LinearMap.singularValues
      ((Real.sqrt (1 / 3 : ℝ) •
        (RealTrigPolynomial.sourceInitialAmplitudeOutputFiniteTestPostcompose tests).comp
          (frozenHiddenTaylorConditionalResidualSectionAmplitudeLinearMap
            n r M e v hv)).toLinearMap)
        4) :
    ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (initializationStandardizedOutputAmplitudeEuclideanVector n r))
      {xi |
        ‖frozenHiddenTaylorConditionalResidualSectionFiniteTestField (M := M)
          e target v htarget hv tests xi‖ ≤ u} ≤
      (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5 := by
  rw [Measure.map_apply
    (measurable_initializationStandardizedOutputAmplitudeEuclideanVector n r)
    (measurableSet_frozenHiddenTaylorConditionalResidualSectionFiniteTestField_norm_le
      hn e target v htarget hv tests u)]
  exact measure_frozenHiddenTaylorConditionalResidualSectionFiniteTestField_norm_le
    hn e target v htarget hv tests hsigma hsingular

/-- Reference-cosine domination and a fifth singular-value margin give the
fifth-power small ball for the literal fixed-reference energy. -/
theorem measure_map_frozenHiddenTaylorConditionalReferenceCosineEnergy_le_of_finiteTests
    {m n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (target v : ℝ → ℝ) (htarget : Continuous target) (hv : Continuous v)
    (tests : Fin m → Lp ℝ 2 normalizedIntervalMeasure)
    (hdomination : frozenHiddenTaylorConditionalReferenceCosineFiniteTestDomination
      (n := n) (r := r) (M := M) e tests)
    {sigma u : ℝ} (hu : 0 ≤ u) (hsigma : 0 < sigma)
    (hsingular : sigma ≤ LinearMap.singularValues
      ((Real.sqrt (1 / 3 : ℝ) •
        (RealTrigPolynomial.sourceInitialAmplitudeOutputFiniteTestPostcompose tests).comp
          (frozenHiddenTaylorConditionalResidualSectionAmplitudeLinearMap
            n r M e v hv)).toLinearMap)
        4) :
    ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (initializationStandardizedOutputAmplitudeEuclideanVector n r))
      {xi |
        inner ℝ
          (frozenHiddenTaylorConditionalReferenceCosineCovariance n r M e
            (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv))
          (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv) ≤
            u ^ 2 / 3} ≤
      (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5 := by
  let μ : Measure (InitialAmplitudeEuclideanSpace n) :=
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (initializationStandardizedOutputAmplitudeEuclideanVector n r)
  have hsublevel :
      {xi |
        inner ℝ
          (frozenHiddenTaylorConditionalReferenceCosineCovariance n r M e
            (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv))
          (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv) ≤
            u ^ 2 / 3} ⊆
      {xi |
        ‖frozenHiddenTaylorConditionalResidualSectionFiniteTestField (M := M)
          e target v htarget hv tests xi‖ ≤ u} := by
    intro xi hxi
    change inner ℝ
      (frozenHiddenTaylorConditionalReferenceCosineCovariance n r M e
        (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv))
      (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv) ≤
        u ^ 2 / 3 at hxi
    apply (sq_le_sq₀ (norm_nonneg _) hu).mp
    change ‖RealTrigPolynomial.sourceInitialAmplitudeOutputFiniteTestPostcompose tests
      (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv)‖ ^ 2 ≤
        u ^ 2
    calc
      ‖RealTrigPolynomial.sourceInitialAmplitudeOutputFiniteTestPostcompose tests
          (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv)‖ ^ 2 ≤
          3 * inner ℝ
            (frozenHiddenTaylorConditionalReferenceCosineCovariance n r M e
              (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv))
            (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv) :=
        hdomination _
      _ ≤ u ^ 2 := by nlinarith
  calc
    μ {xi |
      inner ℝ
        (frozenHiddenTaylorConditionalReferenceCosineCovariance n r M e
          (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv))
        (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv) ≤
          u ^ 2 / 3} ≤
        μ {xi |
          ‖frozenHiddenTaylorConditionalResidualSectionFiniteTestField (M := M)
            e target v htarget hv tests xi‖ ≤ u} := measure_mono hsublevel
    _ ≤ _ := measure_map_frozenHiddenTaylorConditionalResidualSectionFiniteTestField_norm_le
      hn e target v htarget hv tests hsigma hsingular

/-- The finite-rank Markov reduction and a reference-cosine five-test small
ball give a three-charge coefficient-energy tail on one frozen fibre. -/
theorem
    measure_frozenHiddenTaylorConditionalCoefficientEnergy_le_of_coordinateMarkov_and_finiteTests
    {m n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    [FiniteDimensional ℝ
      (frozenHiddenTaylorCosineFeatureSpan n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)))]
    (target v : ℝ → ℝ) (htarget : Continuous target) (hv : Continuous v)
    (tests : Fin m → Lp ℝ 2 normalizedIntervalMeasure)
    (hdomination : frozenHiddenTaylorConditionalReferenceCosineFiniteTestDomination
      (n := n) (r := r) (M := M) e tests)
    {radius L q sigma u : ℝ} (hradius : 0 < radius) (hu : 0 ≤ u) (hsigma : 0 < sigma)
    (hbudget : q + radius * L ^ 2 ≤ u ^ 2 / 3)
    (hsingular : sigma ≤ LinearMap.singularValues
      ((Real.sqrt (1 / 3 : ℝ) •
        (RealTrigPolynomial.sourceInitialAmplitudeOutputFiniteTestPostcompose tests).comp
          (frozenHiddenTaylorConditionalResidualSectionAmplitudeLinearMap
            n r M e v hv)).toLinearMap)
        4) :
    ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (initializationStandardizedOutputAmplitudeEuclideanVector n r))
      {xi | frozenHiddenTaylorConditionalCoefficientEnergy n r M e
        (physicalInitialAmplitudeOfEuclidean xi) target v ≤ q} ≤
      ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / radius ^ 2) +
        ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (initializationStandardizedOutputAmplitudeEuclideanVector n r))
          {xi | L < ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi
            target v htarget hv‖} +
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5 := by
  let μ : Measure (InitialAmplitudeEuclideanSpace n) :=
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (initializationStandardizedOutputAmplitudeEuclideanVector n r)
  have hreference : μ {xi |
      inner ℝ
        (frozenHiddenTaylorConditionalReferenceCosineCovariance n r M e
          (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv))
        (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv) ≤
          q + radius * L ^ 2} ≤
      (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5 := by
    calc
      μ {xi |
        inner ℝ
          (frozenHiddenTaylorConditionalReferenceCosineCovariance n r M e
            (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv))
          (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv) ≤
            q + radius * L ^ 2} ≤
          μ {xi |
            inner ℝ
              (frozenHiddenTaylorConditionalReferenceCosineCovariance n r M e
                (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv))
              (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv) ≤
                u ^ 2 / 3} := by
          apply measure_mono
          intro xi hxi
          exact hxi.trans hbudget
      _ ≤ _ := measure_map_frozenHiddenTaylorConditionalReferenceCosineEnergy_le_of_finiteTests
        hn e target v htarget hv tests hdomination hu hsigma hsingular
  have hmarkov :=
    measure_frozenHiddenTaylorConditionalCoefficientEnergy_le_of_coordinateMarkov_and_norm
      (M := M) hn e target v htarget hv hradius (L := L) (u := q)
  calc
    μ {xi | frozenHiddenTaylorConditionalCoefficientEnergy n r M e
      (physicalInitialAmplitudeOfEuclidean xi) target v ≤ q} ≤
        ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / radius ^ 2) +
          μ {xi | L < ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi
            target v htarget hv‖} +
          μ {xi |
            inner ℝ
              (frozenHiddenTaylorConditionalReferenceCosineCovariance n r M e
                (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv))
              (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv) ≤
                q + radius * L ^ 2} := by
          simpa only [μ] using hmarkov
    _ ≤ ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / radius ^ 2) +
        μ {xi | L < ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi
          target v htarget hv‖} +
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5 :=
      by gcongr

/-- The finite-rank covariance reduction, cosine-test small ball, and the
finite-rank residual-envelope Markov bound give a fully explicit fibre tail. -/
theorem
    measure_frozenConditionalCoefficientEnergy_le_of_markov_finiteTests_sectionEnvelope
    {m n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (target v : ℝ → ℝ) (htarget : Continuous target) (hv : Continuous v)
    (tests : Fin m → Lp ℝ 2 normalizedIntervalMeasure)
    (hdomination : frozenHiddenTaylorConditionalReferenceCosineFiniteTestDomination
      (n := n) (r := r) (M := M) e tests)
    {covarianceRadius sectionCap offsetCap envelopeRadius q sigma u : ℝ}
    (hcovarianceRadius : 0 < covarianceRadius) (hsectionCap : 0 ≤ sectionCap)
    (hsection : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |v x| ≤ sectionCap)
    (hoffset : ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e 0 target v htarget hv‖ ≤
      offsetCap)
    (henvelopeRadius : 0 < envelopeRadius) (hu : 0 ≤ u) (hsigma : 0 < sigma)
    (hbudget : q + covarianceRadius * (offsetCap + envelopeRadius) ^ 2 ≤ u ^ 2 / 3)
    (hsingular : sigma ≤ LinearMap.singularValues
      ((Real.sqrt (1 / 3 : ℝ) •
        (RealTrigPolynomial.sourceInitialAmplitudeOutputFiniteTestPostcompose tests).comp
          (frozenHiddenTaylorConditionalResidualSectionAmplitudeLinearMap
            n r M e v hv)).toLinearMap)
        4)
    [FiniteDimensional ℝ
      (frozenHiddenTaylorCosineFeatureSpan n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)))] :
    ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (initializationStandardizedOutputAmplitudeEuclideanVector n r))
      {xi | frozenHiddenTaylorConditionalCoefficientEnergy n r M e
        (physicalInitialAmplitudeOfEuclidean xi) target v ≤ q} ≤
      ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / covarianceRadius ^ 2) +
        ENNReal.ofReal (((1 / 3 : ℝ) * sectionCap ^ 2) / envelopeRadius ^ 2) +
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5 := by
  let μ : Measure (InitialAmplitudeEuclideanSpace n) :=
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (initializationStandardizedOutputAmplitudeEuclideanVector n r)
  have hresidual : μ {xi | offsetCap + envelopeRadius <
      ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv‖} ≤
      ENNReal.ofReal (((1 / 3 : ℝ) * sectionCap ^ 2) / envelopeRadius ^ 2) := by
    calc
      μ {xi | offsetCap + envelopeRadius <
        ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv‖} ≤
        μ {xi | offsetCap + envelopeRadius ≤
          ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv‖} := by
          apply measure_mono
          intro xi hxi
          change offsetCap + envelopeRadius <
            ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv‖ at hxi
          exact le_of_lt hxi
      _ ≤ ENNReal.ofReal (((1 / 3 : ℝ) * sectionCap ^ 2) / envelopeRadius ^ 2) := by
        simpa only [μ] using
          measure_map_frozenHiddenTaylorConditionalResidualSectionL2_norm_ge_le_of_sectionBound
            hn e target v htarget hv hsectionCap hsection hoffset henvelopeRadius
  have htail :=
    measure_frozenHiddenTaylorConditionalCoefficientEnergy_le_of_coordinateMarkov_and_finiteTests
      hn e target v htarget hv tests hdomination hcovarianceRadius hu hsigma hbudget hsingular
      (L := offsetCap + envelopeRadius) (q := q)
  calc
    μ {xi | frozenHiddenTaylorConditionalCoefficientEnergy n r M e
      (physicalInitialAmplitudeOfEuclidean xi) target v ≤ q} ≤
        ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / covarianceRadius ^ 2) +
          μ {xi | offsetCap + envelopeRadius <
            ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv‖} +
          (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5 := by
          simpa only [μ] using htail
    _ ≤ ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / covarianceRadius ^ 2) +
        ENNReal.ofReal (((1 / 3 : ℝ) * sectionCap ^ 2) / envelopeRadius ^ 2) +
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5 := by
      gcongr

/-- The preceding explicit fibre tail with its zero-amplitude offset supplied
directly by deterministic bias, target, and section bounds. -/
theorem measure_frozenConditionalEnergy_le_of_markov_finiteTests_zeroBounds
    {m n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (target v : ℝ → ℝ) (htarget : Continuous target) (hv : Continuous v)
    (tests : Fin m → Lp ℝ 2 normalizedIntervalMeasure)
    (hdomination : frozenHiddenTaylorConditionalReferenceCosineFiniteTestDomination
      (n := n) (r := r) (M := M) e tests)
    {covarianceRadius biasCap targetCap sectionCap envelopeRadius q sigma u : ℝ}
    (hcovarianceRadius : 0 < covarianceRadius) (hbiasCap : 0 ≤ biasCap)
    (htargetCap : 0 ≤ targetCap) (hsectionCap : 0 ≤ sectionCap)
    (hbias : |outerWeightMatrixEnvironmentOutputBias n r
      (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))| ≤ biasCap)
    (htargetBound : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |target x| ≤ targetCap)
    (hsection : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |v x| ≤ sectionCap)
    (henvelopeRadius : 0 < envelopeRadius) (hu : 0 ≤ u) (hsigma : 0 < sigma)
    (hbudget : q + covarianceRadius *
      ((biasCap + targetCap) * sectionCap + envelopeRadius) ^ 2 ≤ u ^ 2 / 3)
    (hsingular : sigma ≤ LinearMap.singularValues
      ((Real.sqrt (1 / 3 : ℝ) •
        (RealTrigPolynomial.sourceInitialAmplitudeOutputFiniteTestPostcompose tests).comp
          (frozenHiddenTaylorConditionalResidualSectionAmplitudeLinearMap
            n r M e v hv)).toLinearMap)
        4)
    [FiniteDimensional ℝ
      (frozenHiddenTaylorCosineFeatureSpan n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)))] :
    ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (initializationStandardizedOutputAmplitudeEuclideanVector n r))
      {xi | frozenHiddenTaylorConditionalCoefficientEnergy n r M e
        (physicalInitialAmplitudeOfEuclidean xi) target v ≤ q} ≤
      ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / covarianceRadius ^ 2) +
        ENNReal.ofReal (((1 / 3 : ℝ) * sectionCap ^ 2) / envelopeRadius ^ 2) +
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5 := by
  exact measure_frozenConditionalCoefficientEnergy_le_of_markov_finiteTests_sectionEnvelope
    hn e target v htarget hv tests hdomination hcovarianceRadius hsectionCap hsection
    (norm_frozenHiddenTaylorConditionalResidualSectionL2_zero_le_of_bounds
      e target v htarget hv hbiasCap htargetCap hsectionCap hbias htargetBound hsection)
    henvelopeRadius hu hsigma hbudget hsingular

/-- On an environment event carrying a cosine-adapted finite-test domination,
the Markov and fifth-small-ball fibre bound transports to compactified chord
energy.  The residual-envelope charge remains explicit. -/
theorem
    measure_compactifiedChordConditionalCoefficientEnergy_le_of_coordinateMarkov_and_finiteTests_on
    {m n r M : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial) (x y : ℝ)
    (E : Set (NonAmplitudeEnvironment n r)) (hE : MeasurableSet E)
    (tests : NonAmplitudeEnvironment n r → Fin m → Lp ℝ 2 normalizedIntervalMeasure)
    {radius L q sigma u : ℝ} {d : ℝ≥0∞} (hradius : 0 < radius) (hu : 0 ≤ u)
    (hsigma : 0 < sigma) (hbudget : q + radius * L ^ 2 ≤ u ^ 2 / 3)
    (hdomination : ∀ e ∈ E,
      frozenHiddenTaylorConditionalReferenceCosineFiniteTestDomination
        (n := n) (r := r) (M := M) e (tests e))
    (henvelope : ∀ e ∈ E,
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationStandardizedOutputAmplitudeEuclideanVector n r))
        {xi | L < ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target.eval
          (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) target.continuous_eval
          (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)‖} ≤ d)
    (hsingular : ∀ e ∈ E, sigma ≤ LinearMap.singularValues
      ((Real.sqrt (1 / 3 : ℝ) •
        (RealTrigPolynomial.sourceInitialAmplitudeOutputFiniteTestPostcompose (tests e)).comp
          (frozenHiddenTaylorConditionalResidualSectionAmplitudeLinearMap n r M e
            (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
            (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e))).toLinearMap)
        4) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | compactifiedChordConditionalCoefficientEnergy n r M target x y
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤ q} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r) Eᶜ +
        (ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / radius ^ 2) + d +
          (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5) := by
  apply measure_compactifiedChordConditionalCoefficientEnergy_le_of_on target n r M x y E hE
  intro e he
  let v : ℝ → ℝ := nonAmplitudeEnvironmentCompactifiedChordSection n r x y e
  have hv : Continuous v := by
    simpa only [v] using continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e
  let : FiniteDimensional ℝ
      (frozenHiddenTaylorCosineFeatureSpan n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e))) :=
    finiteDimensional_frozenHiddenTaylorCosineFeatureSpan n r M
      (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
      (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e))
  calc
    ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationStandardizedOutputAmplitudeEuclideanVector n r))
        {xi | compactifiedChordConditionalCoefficientEnergy n r M target x y e xi ≤ q} =
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationStandardizedOutputAmplitudeEuclideanVector n r))
        {xi | frozenHiddenTaylorConditionalCoefficientEnergy n r M e
          (physicalInitialAmplitudeOfEuclidean xi) target.eval v ≤ q} := by
        rfl
    _ ≤ ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / radius ^ 2) +
        ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (initializationStandardizedOutputAmplitudeEuclideanVector n r))
          {xi | L < ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target.eval v
            target.continuous_eval hv‖} +
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5 := by
      exact
       measure_frozenHiddenTaylorConditionalCoefficientEnergy_le_of_coordinateMarkov_and_finiteTests
          hn e target.eval v target.continuous_eval hv (tests e) (hdomination e he) hradius hu
          hsigma hbudget (by simpa only [v] using hsingular e he)
    _ ≤ ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / radius ^ 2) + d +
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5 := by
      gcongr
      simpa only [v] using henvelope e he

end

end MMNNTrain
