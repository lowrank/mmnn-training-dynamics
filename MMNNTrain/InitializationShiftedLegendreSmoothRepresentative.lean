import MMNNTrain.InitializationShiftedLegendreHilbertProjection
import MMNNTrain.InitializationAmplitudeEuclideanDomain
import MMNNTrain.InitializationSourceTaylorH10Jet

/-!
Smooth representatives for the literal finite shifted-Legendre `L²` projection.

The compression itself lives in an `L²` Hilbert space, where arbitrary
elements cannot be evaluated pointwise.  This file proves that every element
of the designated finite shifted-Legendre subspace has a componentwise
`C^{10}` representative.  It is therefore legitimate to formulate the later
finite-dimensional `H^{10}` and `C^8` estimates for the actual projection.
No quantitative inverse-Legendre, Sobolev, or spectral-tail bound is claimed
here.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- A `C^{10}` source function has a normalized source `L²` representative. -/
theorem contDiff_normalizedInterval_memLpTwo (f : ℝ → ℝ) (hf : ContDiff ℝ 10 f) :
    MemLp f 2 normalizedIntervalMeasure := by
  rw [memLp_two_iff_integrable_sq hf.continuous.aestronglyMeasurable]
  rw [normalizedIntervalMeasure]
  exact (hf.continuous.pow 2).integrableOn_Icc |>.smul_measure (by norm_num)

/-- The normalized source `L²` representative selected from a `C^{10}` function. -/
def normalizedIntervalL2OfContDiff (f : ℝ → ℝ) (hf : ContDiff ℝ 10 f) :
    NormalizedIntervalL2 :=
  (contDiff_normalizedInterval_memLpTwo f hf).toLp f

/-- The selected `L²` representative of the zero smooth function is zero. -/
theorem normalizedIntervalL2OfContDiff_zero :
    normalizedIntervalL2OfContDiff (fun _ : ℝ ↦ 0) contDiff_const = 0 := by
  unfold normalizedIntervalL2OfContDiff
  exact MemLp.toLp_zero _

/-- The smooth `L²` representative of a shifted-Legendre test is its existing
concrete `L²` test representative. -/
theorem normalizedIntervalL2OfContDiff_shiftedLegendreTest (m : ℕ) :
    normalizedIntervalL2OfContDiff (shiftedLegendreTest m)
      (contDiff_sourcePolynomialTest (realShiftedLegendrePolynomial m) 10) =
      shiftedLegendreTestL2 m := by
  apply Lp.ext
  unfold normalizedIntervalL2OfContDiff
  filter_upwards [
    (contDiff_normalizedInterval_memLpTwo (shiftedLegendreTest m)
      (contDiff_sourcePolynomialTest (realShiftedLegendrePolynomial m) 10)).coeFn_toLp,
    shiftedLegendreTestL2_coeFn_ae m] with x hleft hright
  rw [hleft, hright]

/-- A componentwise `C^{10}` realization of an `L²` Hilbert field.  The
representative is selected explicitly enough for later derivative estimates,
but no uniqueness outside almost-everywhere equality is asserted. -/
def HasNormalizedIntervalSmoothRepresentative {r : ℕ}
    (F : InitialAmplitudeL2HilbertField r) : Prop :=
  ∃ (f : Option (Fin r) → ℝ → ℝ) (hf : ∀ q, ContDiff ℝ 10 (f q)),
    ∀ q, F q = normalizedIntervalL2OfContDiff (f q) (hf q)

/-- Smooth representatives are closed under Hilbert-field addition. -/
theorem HasNormalizedIntervalSmoothRepresentative.add {r : ℕ}
    {F G : InitialAmplitudeL2HilbertField r}
    (hF : HasNormalizedIntervalSmoothRepresentative F)
    (hG : HasNormalizedIntervalSmoothRepresentative G) :
    HasNormalizedIntervalSmoothRepresentative (F + G) := by
  rcases hF with ⟨f, hf, hF⟩
  rcases hG with ⟨g, hg, hG⟩
  refine ⟨fun q x ↦ f q x + g q x, fun q ↦ (hf q).add (hg q), ?_⟩
  intro q
  calc
    (F + G) q = F q + G q := rfl
    _ = normalizedIntervalL2OfContDiff (f q) (hf q) +
        normalizedIntervalL2OfContDiff (g q) (hg q) := by rw [hF q, hG q]
    _ = normalizedIntervalL2OfContDiff (fun x ↦ f q x + g q x) ((hf q).add (hg q)) := by
      unfold normalizedIntervalL2OfContDiff
      symm
      exact MemLp.toLp_add
        (contDiff_normalizedInterval_memLpTwo (f q) (hf q))
        (contDiff_normalizedInterval_memLpTwo (g q) (hg q))

/-- Smooth representatives are closed under real scalar multiplication. -/
theorem HasNormalizedIntervalSmoothRepresentative.smul {r : ℕ}
    (c : ℝ) {F : InitialAmplitudeL2HilbertField r}
    (hF : HasNormalizedIntervalSmoothRepresentative F) :
    HasNormalizedIntervalSmoothRepresentative (c • F) := by
  rcases hF with ⟨f, hf, hF⟩
  refine ⟨fun q ↦ c • f q, fun q ↦ (hf q).const_smul c, ?_⟩
  intro q
  calc
    (c • F) q = c • F q := rfl
    _ = c • normalizedIntervalL2OfContDiff (f q) (hf q) := by rw [hF q]
    _ = normalizedIntervalL2OfContDiff (c • f q) ((hf q).const_smul c) := by
      unfold normalizedIntervalL2OfContDiff
      symm
      exact MemLp.toLp_const_smul c
        (contDiff_normalizedInterval_memLpTwo (f q) (hf q))

/-- The zero Hilbert field has its literal zero smooth representative. -/
theorem hasNormalizedIntervalSmoothRepresentative_zero {r : ℕ} :
    HasNormalizedIntervalSmoothRepresentative (0 : InitialAmplitudeL2HilbertField r) := by
  refine ⟨fun _ _ ↦ 0, fun _ ↦ contDiff_const, ?_⟩
  intro q
  simpa using normalizedIntervalL2OfContDiff_zero.symm

/-- Every coordinate-injected shifted-Legendre generator has a componentwise
smooth representative. -/
theorem shiftedLegendreHilbertGenerator_hasNormalizedIntervalSmoothRepresentative
    (r M : ℕ) (q : Option (Fin r) × Fin (M + 1)) :
    HasNormalizedIntervalSmoothRepresentative (shiftedLegendreHilbertGenerator r M q) := by
  refine ⟨fun q' x ↦ if q' = q.1 then shiftedLegendreTest q.2 x else 0, ?_, ?_⟩
  · intro q'
    by_cases hq : q' = q.1
    · subst q'
      simpa using contDiff_sourcePolynomialTest (realShiftedLegendrePolynomial q.2) 10
    · simp [hq]
  · intro q'
    by_cases hq : q' = q.1
    · subst q'
      rw [PiLp.single_eq_same]
      simpa using (normalizedIntervalL2OfContDiff_shiftedLegendreTest q.2).symm
    · rw [PiLp.single_eq_of_ne' 2 hq]
      simpa [hq] using normalizedIntervalL2OfContDiff_zero.symm

/-- Every element of the literal finite shifted-Legendre Hilbert subspace
has a componentwise `C^{10}` representative. -/
theorem shiftedLegendreL2HilbertSubspace_hasNormalizedIntervalSmoothRepresentative
    {r M : ℕ} {F : InitialAmplitudeL2HilbertField r}
    (hF : F ∈ shiftedLegendreL2HilbertSubspace r M) :
    HasNormalizedIntervalSmoothRepresentative F := by
  refine Submodule.span_induction ?_ hasNormalizedIntervalSmoothRepresentative_zero
    (fun _ _ _ _ hG hH ↦ hG.add hH) (fun c _ _ hG ↦ hG.smul c) hF
  rintro _ ⟨q, rfl⟩
  exact shiftedLegendreHilbertGenerator_hasNormalizedIntervalSmoothRepresentative r M q

/-- The actual finite shifted-Legendre compression has a componentwise
`C^{10}` representative, despite being defined as an orthogonal `L²`
projection. -/
theorem initialShiftedLegendreL2HilbertCompression_hasNormalizedIntervalSmoothRepresentative
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) (a : Fin n → ℝ) :
    HasNormalizedIntervalSmoothRepresentative
      ((initialShiftedLegendreL2HilbertCompression e M a :
        shiftedLegendreL2HilbertSubspace r M) : InitialAmplitudeL2HilbertField r) :=
  shiftedLegendreL2HilbertSubspace_hasNormalizedIntervalSmoothRepresentative
    (initialShiftedLegendreL2HilbertCompression e M a).property

/-- The standardized Euclidean compression used by the literal singular-value
split has the same componentwise `C^{10}` representative property. -/
theorem sourceShiftedLegendreL2HilbertEuclideanCompression_hasNormalizedIntervalSmoothRepresentative
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ)
    (xi : InitialAmplitudeEuclideanSpace n) :
    HasNormalizedIntervalSmoothRepresentative
      ((sourceShiftedLegendreL2HilbertEuclideanCompression e M xi :
        shiftedLegendreL2HilbertSubspace r M) : InitialAmplitudeL2HilbertField r) :=
  shiftedLegendreL2HilbertSubspace_hasNormalizedIntervalSmoothRepresentative
    (sourceShiftedLegendreL2HilbertEuclideanCompression e M xi).property

end

end MMNNTrain
