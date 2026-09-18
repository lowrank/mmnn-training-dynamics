import MMNNTrain.BoundedIntervalSobolev10Algebra
import MMNNTrain.InitializationDirectTaylorH10Field
import MMNNTrain.InitializationShiftedLegendreSmoothRepresentative

/-!
Coefficientwise smooth-core `H^10` control for finite shifted-Legendre
synthesis.  This is deterministic finite-dimensional algebra: it gives the
exact norm bound once coefficients have been selected, but does not estimate
those coefficients from the `L²` projection norm.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The scalar polynomial synthesized from the first `M + 1`
shifted-Legendre tests. -/
def shiftedLegendreScalarSynthesis (M : ℕ) (c : Fin (M + 1) → ℝ) : ℝ → ℝ :=
  fun x ↦ ∑ j, c j * shiftedLegendreTest j x

/-- A finite shifted-Legendre synthesis is globally `C^{10}`. -/
theorem contDiff_shiftedLegendreScalarSynthesis (M : ℕ) (c : Fin (M + 1) → ℝ) :
    ContDiff ℝ 10 (shiftedLegendreScalarSynthesis M c) := by
  unfold shiftedLegendreScalarSynthesis
  apply ContDiff.sum
  intro j _
  simpa only [smul_eq_mul] using
    (contDiff_sourcePolynomialTest (realShiftedLegendrePolynomial j) 10).const_smul (c j)

/-- The smooth-core `H^10` norm of a finite shifted-Legendre synthesis is
bounded by the coefficient `l¹` sum of the individual test `H^10` norms. -/
theorem normalizedIntervalH10Norm_shiftedLegendreScalarSynthesis_le
    (M : ℕ) (c : Fin (M + 1) → ℝ) :
    normalizedIntervalH10Norm (shiftedLegendreScalarSynthesis M c)
      (contDiff_shiftedLegendreScalarSynthesis M c) ≤
      ∑ j, |c j| * normalizedIntervalH10Norm (shiftedLegendreTest j)
        (contDiff_sourcePolynomialTest (realShiftedLegendrePolynomial j) 10) := by
  classical
  let F : Fin (M + 1) → ℝ → ℝ := fun j x ↦ c j * shiftedLegendreTest j x
  have hF : ∀ j, ContDiff ℝ 10 (F j) := by
    intro j
    simpa only [F, smul_eq_mul] using
      (contDiff_sourcePolynomialTest (realShiftedLegendrePolynomial j) 10).const_smul (c j)
  have hsum : ∀ s : Finset (Fin (M + 1)), ContDiff ℝ 10 (fun x ↦ ∑ j ∈ s, F j x) := by
    intro s
    apply ContDiff.sum
    intro j _
    exact hF j
  have hbound : ∀ s : Finset (Fin (M + 1)),
      normalizedIntervalH10Norm (fun x ↦ ∑ j ∈ s, F j x) (hsum s) ≤
        ∑ j ∈ s, |c j| * normalizedIntervalH10Norm (shiftedLegendreTest j)
          (contDiff_sourcePolynomialTest (realShiftedLegendrePolynomial j) 10) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        simpa [F] using normalizedIntervalH10Norm_zero
    | insert j s hjs ih =>
        rw [Finset.sum_insert hjs]
        calc
          normalizedIntervalH10Norm (F j + fun x ↦ ∑ k ∈ s, F k x)
              ((hF j).add (hsum s)) ≤
              normalizedIntervalH10Norm (F j) (hF j) +
                normalizedIntervalH10Norm (fun x ↦ ∑ k ∈ s, F k x) (hsum s) :=
            normalizedIntervalH10Norm_add_le _ _ (hF j) (hsum s)
          _ ≤ |c j| * normalizedIntervalH10Norm (shiftedLegendreTest j)
                (contDiff_sourcePolynomialTest (realShiftedLegendrePolynomial j) 10) +
              ∑ k ∈ s, |c k| * normalizedIntervalH10Norm (shiftedLegendreTest k)
                (contDiff_sourcePolynomialTest (realShiftedLegendrePolynomial k) 10) := by
            apply add_le_add
            · simpa only [F] using normalizedIntervalH10Norm_const_mul (c j)
                (shiftedLegendreTest j)
                (contDiff_sourcePolynomialTest (realShiftedLegendrePolynomial j) 10)
            · exact ih
          _ = ∑ k ∈ insert j s, |c k| * normalizedIntervalH10Norm (shiftedLegendreTest k)
                (contDiff_sourcePolynomialTest (realShiftedLegendrePolynomial k) 10) := by
            rw [Finset.sum_insert hjs]
  simpa [shiftedLegendreScalarSynthesis, F] using hbound Finset.univ

end

end MMNNTrain
