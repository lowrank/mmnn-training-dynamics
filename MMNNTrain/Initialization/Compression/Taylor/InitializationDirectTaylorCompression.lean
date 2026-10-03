import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationAmplitudeHilbertTaylorTail
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationAmplitudeStandardization

/-!
The direct, degree-bounded Taylor compression of the source amplitude map.

Unlike `sourceShiftedLegendreL2HilbertCompression`, this is assembled from
Taylor polynomials and is not an orthogonal projector.  Its purpose is to
give the analytic approximation argument a genuinely linear finite-rank map
before one compares it with the shifted-Legendre projection.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The degree-`M` Taylor polynomial map for one source-field component at a
fixed non-amplitude environment. -/
def initialAmplitudeTaylorPolynomialLinearMap {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (q : Option (Fin r)) :
    (Fin n → ℝ) →ₗ[ℝ] Polynomial ℝ :=
  match q with
  | none =>
      { toFun := fun a => ∑ k, a k • sourceTaylorPolynomial
          (outerFeature (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
            (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 k) M
        map_add' := by
          intro a b
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := by
          intro c a
          simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
          rfl }
  | some i =>
      { toFun := fun a => ∑ k, a k • sourceTaylorPolynomial
          (outerWeightCosineFeature
            (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
            (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 k i) M
        map_add' := by
          intro a b
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := by
          intro c a
          simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
          rfl }

/-- Each component of the direct Taylor compression has polynomial degree at
most `M`. -/
theorem initialAmplitudeTaylorPolynomialLinearMap_mem_degreeLE {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (q : Option (Fin r))
    (a : Fin n → ℝ) :
    initialAmplitudeTaylorPolynomialLinearMap e M q a ∈ Polynomial.degreeLE ℝ M := by
  cases q with
  | none =>
      change (∑ k, a k • sourceTaylorPolynomial
        (outerFeature (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
          (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 k) M) ∈
        Polynomial.degreeLE ℝ M
      apply Submodule.sum_mem
      intro k _
      exact Submodule.smul_mem _ _
        (sourceTaylorPolynomial_mem_degreeLE
          (outerFeature (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
            (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 k) M)
  | some i =>
      change (∑ k, a k • sourceTaylorPolynomial
        (outerWeightCosineFeature
          (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
          (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 k i) M) ∈
        Polynomial.degreeLE ℝ M
      apply Submodule.sum_mem
      intro k _
      exact Submodule.smul_mem _ _
        (sourceTaylorPolynomial_mem_degreeLE
          (outerWeightCosineFeature
            (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
            (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 k i) M)

/-- Passing a polynomial to its normalized-interval `L²` representative is a
linear map. -/
noncomputable def sourcePolynomialTestL2LinearMap :
    Polynomial ℝ →ₗ[ℝ] Lp ℝ 2 normalizedIntervalMeasure where
  toFun := sourcePolynomialTestL2
  map_add' := sourcePolynomialTestL2_add
  map_smul' := sourcePolynomialTestL2_smul

theorem sourcePolynomialTestL2LinearMap_apply (p : Polynomial ℝ) :
    sourcePolynomialTestL2LinearMap p = sourcePolynomialTestL2 p := rfl

/-- The ambient direct Taylor field compression, linear in the source
amplitude coordinates. -/
noncomputable def initialAmplitudeDirectTaylorL2HilbertCompressionAmbient {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    (Fin n → ℝ) →ₗ[ℝ] InitialAmplitudeL2HilbertField r :=
  ∑ q, (shiftedLegendreHilbertSingleLinearMap q).comp
    (sourcePolynomialTestL2LinearMap.comp
      (initialAmplitudeTaylorPolynomialLinearMap e M q))

/-- The direct Taylor field is explicitly the finite sum of its scalar
polynomial components. -/
theorem initialAmplitudeDirectTaylorL2HilbertCompressionAmbient_apply {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (a : Fin n → ℝ) :
    initialAmplitudeDirectTaylorL2HilbertCompressionAmbient e M a =
      ∑ q, shiftedLegendreHilbertSingleLinearMap q
        (sourcePolynomialTestL2 (initialAmplitudeTaylorPolynomialLinearMap e M q a)) := by
  simp only [initialAmplitudeDirectTaylorL2HilbertCompressionAmbient,
    LinearMap.sum_apply, LinearMap.comp_apply, sourcePolynomialTestL2LinearMap_apply]

/-- The ambient direct Taylor field belongs to the exact finite polynomial
Hilbert subspace. -/
theorem initialAmplitudeDirectTaylorL2HilbertCompressionAmbient_mem {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (a : Fin n → ℝ) :
    initialAmplitudeDirectTaylorL2HilbertCompressionAmbient e M a ∈
      shiftedLegendreL2HilbertSubspace r M := by
  rw [initialAmplitudeDirectTaylorL2HilbertCompressionAmbient_apply]
  apply sum_shiftedLegendreHilbertSingleLinearMap_sourcePolynomialTestL2_mem
  exact fun q => initialAmplitudeTaylorPolynomialLinearMap_mem_degreeLE e M q a

/-- The direct Taylor compression with the finite polynomial Hilbert
subspace as codomain. -/
noncomputable def initialAmplitudeDirectTaylorL2HilbertCompression {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    (Fin n → ℝ) →ₗ[ℝ] shiftedLegendreL2HilbertSubspace r M where
  toFun a := ⟨initialAmplitudeDirectTaylorL2HilbertCompressionAmbient e M a,
    initialAmplitudeDirectTaylorL2HilbertCompressionAmbient_mem e M a⟩
  map_add' a b := by
    apply Subtype.ext
    exact (initialAmplitudeDirectTaylorL2HilbertCompressionAmbient e M).map_add a b
  map_smul' c a := by
    apply Subtype.ext
    exact (initialAmplitudeDirectTaylorL2HilbertCompressionAmbient e M).map_smul c a

/-- Coercing the finite-codomain direct Taylor compression recovers its
ambient field exactly. -/
theorem initialAmplitudeDirectTaylorL2HilbertCompression_coe_apply {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (a : Fin n → ℝ) :
    (initialAmplitudeDirectTaylorL2HilbertCompression e M a :
      InitialAmplitudeL2HilbertField r) =
      initialAmplitudeDirectTaylorL2HilbertCompressionAmbient e M a := rfl

/-- The ambient range of the direct Taylor compression is contained in the
finite degree-`M` Hilbert subspace. -/
theorem range_initialAmplitudeDirectTaylorL2HilbertCompressionAmbient_le {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    LinearMap.range (initialAmplitudeDirectTaylorL2HilbertCompressionAmbient e M) ≤
      shiftedLegendreL2HilbertSubspace r M := by
  rintro _ ⟨a, rfl⟩
  exact initialAmplitudeDirectTaylorL2HilbertCompressionAmbient_mem e M a

/-- The direct Taylor compression has the same finite rank budget as the
degree-`M` polynomial Hilbert subspace. -/
theorem finrank_range_initialAmplitudeDirectTaylorL2HilbertCompression {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    Module.finrank ℝ
        (LinearMap.range (initialAmplitudeDirectTaylorL2HilbertCompression e M)) ≤
      (r + 1) * (M + 1) := by
  let _ : FiniteDimensional ℝ (shiftedLegendreL2HilbertSubspace r M) :=
    finiteDimensional_shiftedLegendreL2HilbertSubspace r M
  calc
    Module.finrank ℝ
        (LinearMap.range (initialAmplitudeDirectTaylorL2HilbertCompression e M)) ≤
      Module.finrank ℝ (shiftedLegendreL2HilbertSubspace r M) :=
        Submodule.finrank_le _
    _ ≤ (r + 1) * (M + 1) := finrank_shiftedLegendreL2HilbertSubspace_le r M

/-- The source-normalized direct Taylor compression acts on the standardized
amplitude coordinates `ξ`, just as the source operator does. -/
noncomputable def sourceInitialAmplitudeDirectTaylorL2HilbertCompression {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    (Fin n → ℝ) →ₗ[ℝ] shiftedLegendreL2HilbertSubspace r M :=
  (Real.sqrt (n : ℝ))⁻¹ • initialAmplitudeDirectTaylorL2HilbertCompression e M

/-- The source-normalized direct compression is the physical direct Taylor
map evaluated at `n⁻¹ᐟ² ξ`. -/
theorem sourceInitialAmplitudeDirectTaylorL2HilbertCompression_apply {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (ξ : Fin n → ℝ) :
    sourceInitialAmplitudeDirectTaylorL2HilbertCompression e M ξ =
      initialAmplitudeDirectTaylorL2HilbertCompression e M
        ((Real.sqrt (n : ℝ))⁻¹ • ξ) := by
  simp [sourceInitialAmplitudeDirectTaylorL2HilbertCompression]

/-- The source-normalized direct Taylor compression retains the finite rank
budget `(r + 1) (M + 1)`. -/
theorem finrank_range_sourceInitialAmplitudeDirectTaylorL2HilbertCompression
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    Module.finrank ℝ
        (LinearMap.range (sourceInitialAmplitudeDirectTaylorL2HilbertCompression e M)) ≤
      (r + 1) * (M + 1) := by
  let _ : FiniteDimensional ℝ (shiftedLegendreL2HilbertSubspace r M) :=
    finiteDimensional_shiftedLegendreL2HilbertSubspace r M
  calc
    Module.finrank ℝ
        (LinearMap.range (sourceInitialAmplitudeDirectTaylorL2HilbertCompression e M)) ≤
      Module.finrank ℝ (shiftedLegendreL2HilbertSubspace r M) :=
        Submodule.finrank_le _
    _ ≤ (r + 1) * (M + 1) := finrank_shiftedLegendreL2HilbertSubspace_le r M

end

end MMNNTrain
