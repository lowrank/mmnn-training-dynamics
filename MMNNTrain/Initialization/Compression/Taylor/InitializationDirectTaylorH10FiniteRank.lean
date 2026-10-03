import MMNNTrain.Model.Analysis.BoundedIntervalSobolev10Algebra
import MMNNTrain.Initialization.Compression.Taylor.InitializationDirectTaylorH10Operator
import MMNNTrain.Initialization.Compression.Legendre.InitializationShiftedLegendrePolynomialL2Span

/-!
The finite-rank factorization of the direct-Taylor smooth-core operator.

The direct Taylor remainder already has an `H^10` Hilbert--Schmidt tail.  To
use it in a spectral split, the polynomial part must have the same explicit
finite rank budget as the old `L²` Legendre compression.  This file gives
that factorization without an inverse-Legendre estimate: degree-`M`
polynomials are sent directly to their smooth-core jets.

This is deterministic finite-dimensional algebra.  It does not construct a
measurable Gram cutoff, a conditional Gaussian law, or a post-kick covariance
comparison.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The smooth-core `H^10` jet attached to an affinely evaluated polynomial. -/
def sourcePolynomialH10Jet (p : Polynomial ℝ) : NormalizedIntervalH10Jet :=
  normalizedIntervalH10JetOfContDiff
    (sourcePolynomialTest p) (contDiff_sourcePolynomialTest p 10)

private theorem normalizedIntervalH10JetOfContDiff_congr {f g : ℝ → ℝ}
    (hfg : f = g) (hf : ContDiff ℝ 10 f) (hg : ContDiff ℝ 10 g) :
    normalizedIntervalH10JetOfContDiff f hf =
      normalizedIntervalH10JetOfContDiff g hg := by
  subst g
  rfl

/-- Polynomial smooth-core jets preserve zero. -/
theorem sourcePolynomialH10Jet_zero : sourcePolynomialH10Jet 0 = 0 := by
  unfold sourcePolynomialH10Jet
  have hzero : sourcePolynomialTest (0 : Polynomial ℝ) = (0 : ℝ → ℝ) := by
    ext x
    simp [sourcePolynomialTest]
  rw [normalizedIntervalH10JetOfContDiff_congr hzero
    (contDiff_sourcePolynomialTest 0 10) contDiff_const]
  exact normalizedIntervalH10JetOfContDiff_zero

/-- Polynomial smooth-core jets preserve addition. -/
theorem sourcePolynomialH10Jet_add (p q : Polynomial ℝ) :
    sourcePolynomialH10Jet (p + q) =
      sourcePolynomialH10Jet p + sourcePolynomialH10Jet q := by
  unfold sourcePolynomialH10Jet
  have hadd := sourcePolynomialTest_add p q
  calc
    normalizedIntervalH10JetOfContDiff (sourcePolynomialTest (p + q)) _ =
        normalizedIntervalH10JetOfContDiff
          (sourcePolynomialTest p + sourcePolynomialTest q) _ :=
      normalizedIntervalH10JetOfContDiff_congr hadd
        (contDiff_sourcePolynomialTest (p + q) 10)
        ((contDiff_sourcePolynomialTest p 10).add
          (contDiff_sourcePolynomialTest q 10))
    _ = _ := normalizedIntervalH10JetOfContDiff_add
      (sourcePolynomialTest p) (sourcePolynomialTest q)
      (contDiff_sourcePolynomialTest p 10) (contDiff_sourcePolynomialTest q 10)

/-- Polynomial smooth-core jets preserve real scalar multiplication. -/
theorem sourcePolynomialH10Jet_smul (a : ℝ) (p : Polynomial ℝ) :
    sourcePolynomialH10Jet (a • p) = a • sourcePolynomialH10Jet p := by
  unfold sourcePolynomialH10Jet
  have hsmul : sourcePolynomialTest (a • p) =
      (fun x => a * sourcePolynomialTest p x) := by
    ext x
    rw [sourcePolynomialTest_smul]
    rfl
  calc
    normalizedIntervalH10JetOfContDiff (sourcePolynomialTest (a • p)) _ =
        normalizedIntervalH10JetOfContDiff
          (fun x => a * sourcePolynomialTest p x) _ :=
      normalizedIntervalH10JetOfContDiff_congr hsmul
        (contDiff_sourcePolynomialTest (a • p) 10)
        ((contDiff_const.mul (contDiff_sourcePolynomialTest p 10)))
    _ = _ := normalizedIntervalH10JetOfContDiff_const_mul a (sourcePolynomialTest p)
      (contDiff_sourcePolynomialTest p 10)

/-- The scalar degree-`M` smooth-core polynomial-jet space. -/
def sourcePolynomialH10JetSubspace (M : ℕ) : Submodule ℝ NormalizedIntervalH10Jet :=
  Submodule.span ℝ
    (Set.range fun j : Fin (M + 1) ↦
      sourcePolynomialH10Jet (realShiftedLegendrePolynomial j))

/-- A degree-`M` polynomial has its literal smooth-core jet in the finite
shifted-Legendre smooth-core space. -/
theorem sourcePolynomialH10Jet_mem_subspace_of_mem_degreeLE
    {M : ℕ} {p : Polynomial ℝ} (hp : p ∈ Polynomial.degreeLE ℝ M) :
    sourcePolynomialH10Jet p ∈ sourcePolynomialH10JetSubspace M := by
  have hspan := mem_span_realShiftedLegendrePolynomial_of_mem_degreeLE hp
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hspan
  · rintro q ⟨j, rfl⟩
    exact Submodule.subset_span ⟨j, rfl⟩
  · rw [sourcePolynomialH10Jet_zero]
    exact Submodule.zero_mem _
  · intro p q _ _ hp hq
    rw [sourcePolynomialH10Jet_add]
    exact Submodule.add_mem _ hp hq
  · intro a p _ hp
    rw [sourcePolynomialH10Jet_smul]
    exact Submodule.smul_mem _ a hp

/-- Each direct Taylor column polynomial has degree at most its Taylor order. -/
theorem initialAmplitudeDirectTaylorColumnPolynomial_mem_degreeLE {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (q : Option (Fin r)) (k : Fin n) (M : ℕ) :
    initialAmplitudeDirectTaylorColumnPolynomial e q k M ∈ Polynomial.degreeLE ℝ M := by
  cases q with
  | none =>
      exact sourceTaylorPolynomial_mem_degreeLE
        (outerFeature (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
          (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 k) M
  | some i =>
      exact sourceTaylorPolynomial_mem_degreeLE
        (outerWeightCosineFeature (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
          (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 k i) M

/-- A standardized direct-Taylor column belongs to the scalar finite
smooth-core polynomial-jet space. -/
theorem sourceInitialAmplitudeDirectTaylorColumnH10Jet_mem_subspace {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (q : Option (Fin r)) (k : Fin n) (M : ℕ) :
    sourceInitialAmplitudeDirectTaylorColumnH10Jet e q k M ∈
      sourcePolynomialH10JetSubspace M := by
  have hpoly : sourcePolynomialH10Jet
      (initialAmplitudeDirectTaylorColumnPolynomial e q k M) ∈
      sourcePolynomialH10JetSubspace M :=
    sourcePolynomialH10Jet_mem_subspace_of_mem_degreeLE
      (initialAmplitudeDirectTaylorColumnPolynomial_mem_degreeLE e q k M)
  have hjet : sourceInitialAmplitudeDirectTaylorColumnH10Jet e q k M =
      (Real.sqrt (n : ℝ))⁻¹ • sourcePolynomialH10Jet
        (initialAmplitudeDirectTaylorColumnPolynomial e q k M) := by
    unfold sourceInitialAmplitudeDirectTaylorColumnH10Jet sourcePolynomialH10Jet
    convert normalizedIntervalH10JetOfContDiff_const_mul (Real.sqrt (n : ℝ))⁻¹
        (sourcePolynomialTest (initialAmplitudeDirectTaylorColumnPolynomial e q k M))
        (contDiff_sourcePolynomialTest
          (initialAmplitudeDirectTaylorColumnPolynomial e q k M) 10) using 1
    rfl
  rw [hjet]
  exact Submodule.smul_mem _ _ hpoly

/-- Linear injection of one smooth-core jet into an output/hidden-response
component of the direct-Taylor smooth-core Hilbert field. -/
noncomputable def directTaylorH10HilbertSingleLinearMap {r : ℕ}
    (q : Option (Fin r)) :
    NormalizedIntervalH10Jet →ₗ[ℝ] InitialAmplitudeH10JetHilbertField r :=
  (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap.comp
    (LinearMap.single ℝ (fun _ : Option (Fin r) ↦ NormalizedIntervalH10Jet) q)

/-- The direct-Taylor smooth-core component injection is `PiLp.single`. -/
theorem directTaylorH10HilbertSingleLinearMap_apply {r : ℕ}
    (q : Option (Fin r)) (f : NormalizedIntervalH10Jet) :
    directTaylorH10HilbertSingleLinearMap q f = PiLp.single 2 q f := by
  rfl

/-- The componentwise shifted-Legendre smooth-core generators. -/
def directTaylorH10HilbertGenerator (r M : ℕ) :
    Option (Fin r) × Fin (M + 1) → InitialAmplitudeH10JetHilbertField r :=
  fun q ↦ directTaylorH10HilbertSingleLinearMap q.1
    (sourcePolynomialH10Jet (realShiftedLegendrePolynomial q.2))

/-- The finite smooth-core field subspace generated by degree-`M` polynomial
jets in every output and hidden-response component. -/
def directTaylorH10HilbertSubspace (r M : ℕ) :
    Submodule ℝ (InitialAmplitudeH10JetHilbertField r) :=
  Submodule.span ℝ (Set.range (directTaylorH10HilbertGenerator r M))

/-- Every displayed smooth-core generator belongs to its finite field space. -/
theorem directTaylorH10HilbertGenerator_mem_subspace (r M : ℕ)
    (q : Option (Fin r) × Fin (M + 1)) :
    directTaylorH10HilbertGenerator r M q ∈ directTaylorH10HilbertSubspace r M :=
  Submodule.subset_span ⟨q, rfl⟩

/-- The direct-Taylor smooth-core polynomial subspace is finite-dimensional. -/
theorem finiteDimensional_directTaylorH10HilbertSubspace (r M : ℕ) :
    FiniteDimensional ℝ (directTaylorH10HilbertSubspace r M) :=
  FiniteDimensional.span_of_finite ℝ
    (Set.finite_range (directTaylorH10HilbertGenerator r M))

/-- The direct-Taylor smooth-core field has the same degree-count rank budget
as the old shifted-Legendre `L²` field. -/
theorem finrank_directTaylorH10HilbertSubspace_le (r M : ℕ) :
    Module.finrank ℝ (directTaylorH10HilbertSubspace r M) ≤ (r + 1) * (M + 1) := by
  change (Set.range (directTaylorH10HilbertGenerator r M)).finrank ℝ ≤
    (r + 1) * (M + 1)
  simpa using (finrank_range_le_card (directTaylorH10HilbertGenerator r M))

/-- Injecting a scalar finite smooth-core polynomial jet into any component
keeps it in the finite direct-Taylor field subspace. -/
theorem directTaylorH10HilbertSingleLinearMap_mem_subspace {r M : ℕ}
    (q : Option (Fin r)) (f : NormalizedIntervalH10Jet)
    (hf : f ∈ sourcePolynomialH10JetSubspace M) :
    directTaylorH10HilbertSingleLinearMap q f ∈ directTaylorH10HilbertSubspace r M := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro f ⟨j, rfl⟩
    simpa [directTaylorH10HilbertGenerator] using
      directTaylorH10HilbertGenerator_mem_subspace r M (q, j)
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro f g _ _ hf hg
    rw [map_add]
    exact Submodule.add_mem _ hf hg
  · intro a f _ hf
    rw [map_smul]
    exact Submodule.smul_mem _ a hf

private theorem sum_directTaylorH10HilbertSingleLinearMap_apply
    {r : ℕ} (f : Option (Fin r) → NormalizedIntervalH10Jet) (q : Option (Fin r)) :
    (∑ q', directTaylorH10HilbertSingleLinearMap q' (f q')) q = f q := by
  change (PiLp.projₗ (𝕜 := ℝ)
    (β := fun _ : Option (Fin r) ↦ NormalizedIntervalH10Jet) 2 q)
      (∑ q', directTaylorH10HilbertSingleLinearMap q' (f q')) = f q
  rw [map_sum, Finset.sum_eq_single q]
  · rw [directTaylorH10HilbertSingleLinearMap_apply]
    change PiLp.single
      (β := fun _ : Option (Fin r) ↦ NormalizedIntervalH10Jet) 2 q (f q) q = f q
    rw [PiLp.single_eq_same]
  · intro q' _ hq'
    rw [directTaylorH10HilbertSingleLinearMap_apply]
    change PiLp.single
      (β := fun _ : Option (Fin r) ↦ NormalizedIntervalH10Jet) 2 q' (f q') q = 0
    rw [PiLp.single_eq_of_ne 2 (Ne.symm hq')]
  · simp

/-- One direct-Taylor smooth-core source column is the finite assembly of its
componentwise polynomial jets. -/
theorem sourceInitialAmplitudeDirectTaylorH10JetFieldColumn_eq_sum {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (k : Fin n) :
    sourceInitialAmplitudeDirectTaylorH10JetFieldColumn e M k =
      ∑ q, directTaylorH10HilbertSingleLinearMap q
        (sourceInitialAmplitudeDirectTaylorColumnH10Jet e q k M) := by
  apply PiLp.ext
  intro q
  rw [sum_directTaylorH10HilbertSingleLinearMap_apply]
  rfl

/-- Every direct-Taylor smooth-core source column belongs to the explicit
finite degree-`M` Hilbert subspace. -/
theorem sourceInitialAmplitudeDirectTaylorH10JetFieldColumn_mem_subspace {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (k : Fin n) :
    sourceInitialAmplitudeDirectTaylorH10JetFieldColumn e M k ∈
      directTaylorH10HilbertSubspace r M := by
  rw [sourceInitialAmplitudeDirectTaylorH10JetFieldColumn_eq_sum]
  apply Submodule.sum_mem
  intro q _
  exact directTaylorH10HilbertSingleLinearMap_mem_subspace q _
    (sourceInitialAmplitudeDirectTaylorColumnH10Jet_mem_subspace e q k M)

/-- The direct-Taylor `H^10` source operator has range in its explicit finite
polynomial-jet field subspace. -/
theorem range_sourceInitialAmplitudeDirectTaylorH10JetLinearMap_le {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    LinearMap.range (sourceInitialAmplitudeDirectTaylorH10JetLinearMap e M) ≤
      directTaylorH10HilbertSubspace r M := by
  rintro _ ⟨ξ, rfl⟩
  rw [sourceInitialAmplitudeDirectTaylorH10JetLinearMap_apply]
  apply Submodule.sum_mem
  intro k _
  exact Submodule.smul_mem _ _
    (sourceInitialAmplitudeDirectTaylorH10JetFieldColumn_mem_subspace e M k)

/-- The source direct-Taylor operator, now with its finite smooth-core
polynomial-jet field as literal codomain. -/
noncomputable def sourceInitialAmplitudeDirectTaylorH10JetFiniteCompression {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    (Fin n → ℝ) →ₗ[ℝ] directTaylorH10HilbertSubspace r M where
  toFun ξ := ⟨sourceInitialAmplitudeDirectTaylorH10JetLinearMap e M ξ,
    range_sourceInitialAmplitudeDirectTaylorH10JetLinearMap_le e M ⟨ξ, rfl⟩⟩
  map_add' ξ ζ := by
    apply Subtype.ext
    exact (sourceInitialAmplitudeDirectTaylorH10JetLinearMap e M).map_add ξ ζ
  map_smul' c ξ := by
    apply Subtype.ext
    exact (sourceInitialAmplitudeDirectTaylorH10JetLinearMap e M).map_smul c ξ

/-- Coercing the finite-codomain direct-Taylor smooth-core operator recovers
the original direct `H^10` source operator. -/
theorem sourceInitialAmplitudeDirectTaylorH10JetFiniteCompression_coe_apply {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (ξ : Fin n → ℝ) :
    (sourceInitialAmplitudeDirectTaylorH10JetFiniteCompression e M ξ :
      InitialAmplitudeH10JetHilbertField r) =
      sourceInitialAmplitudeDirectTaylorH10JetLinearMap e M ξ :=
  rfl

/-- The direct-Taylor smooth-core compression retains the explicit
`(r + 1) * (M + 1)` rank budget needed by a finite spectral cutoff. -/
theorem finrank_range_sourceInitialAmplitudeDirectTaylorH10JetFiniteCompression
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    Module.finrank ℝ
        (LinearMap.range (sourceInitialAmplitudeDirectTaylorH10JetFiniteCompression e M)) ≤
      (r + 1) * (M + 1) := by
  let _ : FiniteDimensional ℝ (directTaylorH10HilbertSubspace r M) :=
    finiteDimensional_directTaylorH10HilbertSubspace r M
  calc
    Module.finrank ℝ
        (LinearMap.range (sourceInitialAmplitudeDirectTaylorH10JetFiniteCompression e M)) ≤
      Module.finrank ℝ (directTaylorH10HilbertSubspace r M) :=
        Submodule.finrank_le _
    _ ≤ (r + 1) * (M + 1) := finrank_directTaylorH10HilbertSubspace_le r M

end

end MMNNTrain
