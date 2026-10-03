import MMNNTrain.Initialization.Compression.Legendre.InitializationShiftedLegendreTests
import Mathlib.Algebra.Polynomial.Sequence

/-!
The algebraic degree-span fact behind the source's shifted-Legendre tests.

This records the part already available from Mathlib: the first `M + 1`
mapped shifted-Legendre polynomials span every real polynomial of degree at
most `M`.  Passing this identity to `L²` representatives still requires a
separate linear evaluation-to-`Lp` bridge.
-/

namespace MMNNTrain

noncomputable section

/-- Mapping Mathlib's integral shifted-Legendre polynomial to real
coefficients preserves its degree. -/
theorem degree_realShiftedLegendrePolynomial (m : ℕ) :
    (realShiftedLegendrePolynomial m).degree = m := by
  unfold realShiftedLegendrePolynomial
  rw [Polynomial.degree_map_eq_of_injective Int.cast_injective]
  simp

/-- The mapped shifted-Legendre polynomials form a polynomial sequence. -/
noncomputable def realShiftedLegendrePolynomialSequence : Polynomial.Sequence ℝ where
  elems' := realShiftedLegendrePolynomial
  degree_eq' := degree_realShiftedLegendrePolynomial

/-- The leading coefficient of every mapped shifted-Legendre polynomial is a
unit in `ℝ`. -/
theorem isUnit_leadingCoeff_realShiftedLegendrePolynomial (m : ℕ) :
    IsUnit (realShiftedLegendrePolynomial m).leadingCoeff := by
  rw [isUnit_iff_ne_zero, Polynomial.leadingCoeff_ne_zero]
  exact realShiftedLegendrePolynomialSequence.ne_zero m

/-- Every real polynomial of degree at most `M` is in the span of the first
`M + 1` mapped shifted-Legendre polynomials. -/
theorem mem_span_realShiftedLegendrePolynomial_of_mem_degreeLE
    {M : ℕ} {p : Polynomial ℝ} (hp : p ∈ Polynomial.degreeLE ℝ M) :
    p ∈ Submodule.span ℝ
      (Set.range fun j : Fin (M + 1) => realShiftedLegendrePolynomial j) := by
  let S := realShiftedLegendrePolynomialSequence
  have hcoeff : ∀ i ≤ M, IsUnit (S i).leadingCoeff := by
    intro i _
    exact isUnit_leadingCoeff_realShiftedLegendrePolynomial i
  have hspan : Submodule.span ℝ (S '' Set.Iic M) = Polynomial.degreeLE ℝ M :=
    S.span_degreeLE hcoeff
  have hset : S '' Set.Iic M =
      Set.range (fun j : Fin (M + 1) => realShiftedLegendrePolynomial j) := by
    ext q
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, Nat.lt_succ_iff.mpr hi⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, Nat.le_of_lt_succ i.isLt, rfl⟩
  have hmem : p ∈ Submodule.span ℝ (S '' Set.Iic M) := by
    rw [hspan]
    exact hp
  rw [hset] at hmem
  exact hmem

end

end MMNNTrain
