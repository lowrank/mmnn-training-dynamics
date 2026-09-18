import MMNNTrain.InitializationShiftedLegendreH10Synthesis

/-!
Literal coefficient synthesis for the finite shifted-Legendre Hilbert range.

The orthogonal projection has a finite-dimensional codomain, but a bare
membership proof does not display the polynomial coefficients that are needed
for deterministic `H^10` estimates.  This file records their exact existence.
It intentionally gives no bound of those coefficients by the `L²` norm.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- Finite shifted-Legendre synthesis preserves coefficientwise addition. -/
theorem shiftedLegendreScalarSynthesis_add (M : ℕ) (c d : Fin (M + 1) → ℝ) :
    shiftedLegendreScalarSynthesis M (c + d) =
      shiftedLegendreScalarSynthesis M c + shiftedLegendreScalarSynthesis M d := by
  funext x
  simp only [shiftedLegendreScalarSynthesis, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Finite shifted-Legendre synthesis preserves scalar multiplication. -/
theorem shiftedLegendreScalarSynthesis_const_mul (M : ℕ) (a : ℝ)
    (c : Fin (M + 1) → ℝ) :
    shiftedLegendreScalarSynthesis M (fun j ↦ a * c j) =
      fun x ↦ a * shiftedLegendreScalarSynthesis M c x := by
  funext x
  simp only [shiftedLegendreScalarSynthesis]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The single-coordinate synthesis is its designated shifted-Legendre test. -/
theorem shiftedLegendreScalarSynthesis_single (M : ℕ) (m : Fin (M + 1)) :
    shiftedLegendreScalarSynthesis M (fun j ↦ if j = m then 1 else 0) =
      shiftedLegendreTest m := by
  funext x
  simp [shiftedLegendreScalarSynthesis]

/-- A Hilbert field has an exact componentwise finite shifted-Legendre
synthesis. -/
def HasShiftedLegendreCoordinateSynthesis {r M : ℕ}
    (F : InitialAmplitudeL2HilbertField r) : Prop :=
  ∃ c : Option (Fin r) → Fin (M + 1) → ℝ,
    ∀ q, F q = normalizedIntervalL2OfContDiff (shiftedLegendreScalarSynthesis M (c q))
      (contDiff_shiftedLegendreScalarSynthesis M (c q))

/-- Exact shifted-Legendre coefficient syntheses are closed under addition. -/
theorem HasShiftedLegendreCoordinateSynthesis.add {r M : ℕ}
    {F G : InitialAmplitudeL2HilbertField r}
    (hF : HasShiftedLegendreCoordinateSynthesis (M := M) F)
    (hG : HasShiftedLegendreCoordinateSynthesis (M := M) G) :
    HasShiftedLegendreCoordinateSynthesis (M := M) (F + G) := by
  rcases hF with ⟨c, hF⟩
  rcases hG with ⟨d, hG⟩
  refine ⟨fun q j ↦ c q j + d q j, ?_⟩
  intro q
  calc
    (F + G) q = F q + G q := rfl
    _ = normalizedIntervalL2OfContDiff (shiftedLegendreScalarSynthesis M (c q))
          (contDiff_shiftedLegendreScalarSynthesis M (c q)) +
        normalizedIntervalL2OfContDiff (shiftedLegendreScalarSynthesis M (d q))
          (contDiff_shiftedLegendreScalarSynthesis M (d q)) := by rw [hF q, hG q]
    _ = normalizedIntervalL2OfContDiff
          (shiftedLegendreScalarSynthesis M (c q) + shiftedLegendreScalarSynthesis M (d q))
          ((contDiff_shiftedLegendreScalarSynthesis M (c q)).add
            (contDiff_shiftedLegendreScalarSynthesis M (d q))) := by
      unfold normalizedIntervalL2OfContDiff
      symm
      exact MemLp.toLp_add
        (contDiff_normalizedInterval_memLpTwo _
          (contDiff_shiftedLegendreScalarSynthesis M (c q)))
        (contDiff_normalizedInterval_memLpTwo _
          (contDiff_shiftedLegendreScalarSynthesis M (d q)))
    _ = normalizedIntervalL2OfContDiff
          (shiftedLegendreScalarSynthesis M (fun j ↦ c q j + d q j))
          (contDiff_shiftedLegendreScalarSynthesis M (fun j ↦ c q j + d q j)) := by
      simpa only [shiftedLegendreScalarSynthesis_add]

/-- Exact shifted-Legendre coefficient syntheses are closed under scalars. -/
theorem HasShiftedLegendreCoordinateSynthesis.smul {r M : ℕ}
    (a : ℝ) {F : InitialAmplitudeL2HilbertField r}
    (hF : HasShiftedLegendreCoordinateSynthesis (M := M) F) :
    HasShiftedLegendreCoordinateSynthesis (M := M) (a • F) := by
  rcases hF with ⟨c, hF⟩
  refine ⟨fun q j ↦ a * c q j, ?_⟩
  intro q
  calc
    (a • F) q = a • F q := rfl
    _ = a • normalizedIntervalL2OfContDiff (shiftedLegendreScalarSynthesis M (c q))
          (contDiff_shiftedLegendreScalarSynthesis M (c q)) := by rw [hF q]
    _ = normalizedIntervalL2OfContDiff (fun x ↦ a * shiftedLegendreScalarSynthesis M (c q) x)
          (contDiff_const.mul (contDiff_shiftedLegendreScalarSynthesis M (c q))) := by
      unfold normalizedIntervalL2OfContDiff
      symm
      exact MemLp.toLp_const_smul a
        (contDiff_normalizedInterval_memLpTwo _
          (contDiff_shiftedLegendreScalarSynthesis M (c q)))
    _ = normalizedIntervalL2OfContDiff (shiftedLegendreScalarSynthesis M (fun j ↦ a * c q j))
          (contDiff_shiftedLegendreScalarSynthesis M (fun j ↦ a * c q j)) := by
      simpa only [shiftedLegendreScalarSynthesis_const_mul]

/-- The zero Hilbert field has its literal zero coefficient synthesis. -/
theorem hasShiftedLegendreCoordinateSynthesis_zero {r M : ℕ} :
    HasShiftedLegendreCoordinateSynthesis (M := M) (0 : InitialAmplitudeL2HilbertField r) := by
  refine ⟨fun _ _ ↦ 0, ?_⟩
  intro q
  simpa [shiftedLegendreScalarSynthesis] using normalizedIntervalL2OfContDiff_zero.symm

/-- Every coordinate-injected test has its literal one-coordinate synthesis. -/
theorem shiftedLegendreHilbertGenerator_hasShiftedLegendreCoordinateSynthesis
    {r M : ℕ} (q : Option (Fin r) × Fin (M + 1)) :
    HasShiftedLegendreCoordinateSynthesis (M := M) (shiftedLegendreHilbertGenerator r M q) := by
  classical
  refine ⟨fun q' j ↦ if q' = q.1 then if j = q.2 then 1 else 0 else 0, ?_⟩
  intro q'
  by_cases hq : q' = q.1
  · subst q'
    rw [PiLp.single_eq_same]
    simpa [shiftedLegendreScalarSynthesis_single] using
      (normalizedIntervalL2OfContDiff_shiftedLegendreTest q.2).symm
  · rw [PiLp.single_eq_of_ne' 2 hq]
    simpa [hq, shiftedLegendreScalarSynthesis] using normalizedIntervalL2OfContDiff_zero.symm

/-- Every member of the literal finite Hilbert range has explicit
componentwise shifted-Legendre coefficients. -/
theorem shiftedLegendreL2HilbertSubspace_hasShiftedLegendreCoordinateSynthesis
    {r M : ℕ} {F : InitialAmplitudeL2HilbertField r}
    (hF : F ∈ shiftedLegendreL2HilbertSubspace r M) :
    HasShiftedLegendreCoordinateSynthesis (M := M) F := by
  refine Submodule.span_induction ?_ hasShiftedLegendreCoordinateSynthesis_zero
    (fun _ _ _ _ hG hH ↦ hG.add hH) (fun a _ _ hG ↦ hG.smul a) hF
  rintro _ ⟨q, rfl⟩
  exact shiftedLegendreHilbertGenerator_hasShiftedLegendreCoordinateSynthesis q

/-- The actual standardized finite compression has literal coefficient
syntheses in every output/response component. -/
theorem sourceShiftedLegendreL2HilbertEuclideanCompression_hasShiftedLegendreCoordinateSynthesis
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ)
    (xi : InitialAmplitudeEuclideanSpace n) :
    HasShiftedLegendreCoordinateSynthesis (M := M)
      ((sourceShiftedLegendreL2HilbertEuclideanCompression e M xi :
        shiftedLegendreL2HilbertSubspace r M) : InitialAmplitudeL2HilbertField r) :=
  shiftedLegendreL2HilbertSubspace_hasShiftedLegendreCoordinateSynthesis
    (sourceShiftedLegendreL2HilbertEuclideanCompression e M xi).property

/-- The selected coefficients bound the smooth-core `H^10` norm of every
component of a finite shifted-Legendre Hilbert field. -/
theorem HasShiftedLegendreCoordinateSynthesis.exists_h10_bound {r M : ℕ}
    {F : InitialAmplitudeL2HilbertField r}
    (hF : HasShiftedLegendreCoordinateSynthesis (M := M) F) :
    ∃ c : Option (Fin r) → Fin (M + 1) → ℝ,
      (∀ q, F q = normalizedIntervalL2OfContDiff (shiftedLegendreScalarSynthesis M (c q))
        (contDiff_shiftedLegendreScalarSynthesis M (c q))) ∧
      ∀ q, normalizedIntervalH10Norm (shiftedLegendreScalarSynthesis M (c q))
          (contDiff_shiftedLegendreScalarSynthesis M (c q)) ≤
        ∑ j, |c q j| * normalizedIntervalH10Norm (shiftedLegendreTest j)
          (contDiff_sourcePolynomialTest (realShiftedLegendrePolynomial j) 10) := by
  rcases hF with ⟨c, hF⟩
  refine ⟨c, hF, ?_⟩
  intro q
  exact normalizedIntervalH10Norm_shiftedLegendreScalarSynthesis_le M (c q)

end

end MMNNTrain
