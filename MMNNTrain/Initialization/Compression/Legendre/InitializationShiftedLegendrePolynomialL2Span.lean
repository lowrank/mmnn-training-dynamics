import MMNNTrain.Initialization.Compression.Legendre.InitializationShiftedLegendrePolynomialSpan
import MMNNTrain.Initialization.Compression.Legendre.InitializationShiftedLegendreL2Projection

/-!
The linear bridge from the polynomial shifted-Legendre span to the existing
normalized-`L²` test span.

The interval affine evaluation of a degree-`≤ M` real polynomial is proved to
belong to the exact finite subspace used by the source compression.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- Affinely evaluate a real polynomial on the source interval. -/
def sourcePolynomialTest (p : Polynomial ℝ) (x : ℝ) : ℝ :=
  p.eval ((x + 1) / 2)

/-- Affine polynomial evaluation is continuous. -/
theorem continuous_sourcePolynomialTest (p : Polynomial ℝ) :
    Continuous (sourcePolynomialTest p) := by
  unfold sourcePolynomialTest
  exact p.continuous.comp (by fun_prop)

/-- Affine polynomial evaluation gives a normalized source `L²` field. -/
theorem sourcePolynomialTest_memLpTwo (p : Polynomial ℝ) :
    MemLp (sourcePolynomialTest p) 2 normalizedIntervalMeasure := by
  rw [memLp_two_iff_integrable_sq
    (continuous_sourcePolynomialTest p).aestronglyMeasurable]
  rw [normalizedIntervalMeasure]
  exact ((continuous_sourcePolynomialTest p).pow 2).integrableOn_Icc
    |>.smul_measure (by norm_num)

/-- The normalized `L²` representative of an affinely evaluated polynomial. -/
def sourcePolynomialTestL2 (p : Polynomial ℝ) :
    Lp ℝ 2 normalizedIntervalMeasure :=
  (sourcePolynomialTest_memLpTwo p).toLp (sourcePolynomialTest p)

/-- The `L²` polynomial representative agrees almost everywhere with its
pointwise affine evaluation. -/
theorem sourcePolynomialTestL2_coeFn_ae (p : Polynomial ℝ) :
    sourcePolynomialTestL2 p =ᵐ[normalizedIntervalMeasure] sourcePolynomialTest p :=
  (sourcePolynomialTest_memLpTwo p).coeFn_toLp

/-- Affine polynomial evaluation preserves addition. -/
theorem sourcePolynomialTest_add (p q : Polynomial ℝ) :
    sourcePolynomialTest (p + q) = sourcePolynomialTest p + sourcePolynomialTest q := by
  ext x
  simp [sourcePolynomialTest]

/-- Affine polynomial evaluation preserves scalar multiplication. -/
theorem sourcePolynomialTest_smul (a : ℝ) (p : Polynomial ℝ) :
    sourcePolynomialTest (a • p) = a • sourcePolynomialTest p := by
  ext x
  simp [sourcePolynomialTest]

/-- The polynomial-to-`L²` map sends zero to zero. -/
theorem sourcePolynomialTestL2_zero :
    sourcePolynomialTestL2 0 = 0 := by
  calc
    sourcePolynomialTestL2 0 = (MemLp.zero :
        MemLp (0 : ℝ → ℝ) 2 normalizedIntervalMeasure).toLp 0 := by
      apply MemLp.toLp_congr
      filter_upwards [] with x
      simp [sourcePolynomialTest]
    _ = 0 := MemLp.toLp_zero _

/-- The polynomial-to-`L²` map preserves addition. -/
theorem sourcePolynomialTestL2_add (p q : Polynomial ℝ) :
    sourcePolynomialTestL2 (p + q) =
      sourcePolynomialTestL2 p + sourcePolynomialTestL2 q := by
  calc
    sourcePolynomialTestL2 (p + q) =
        ((sourcePolynomialTest_memLpTwo p).add (sourcePolynomialTest_memLpTwo q)).toLp
          (sourcePolynomialTest p + sourcePolynomialTest q) := by
      apply MemLp.toLp_congr
      filter_upwards [] with x
      exact congr_fun (sourcePolynomialTest_add p q) x
    _ = sourcePolynomialTestL2 p + sourcePolynomialTestL2 q :=
      MemLp.toLp_add (sourcePolynomialTest_memLpTwo p)
        (sourcePolynomialTest_memLpTwo q)

/-- The polynomial-to-`L²` map preserves scalar multiplication. -/
theorem sourcePolynomialTestL2_smul (a : ℝ) (p : Polynomial ℝ) :
    sourcePolynomialTestL2 (a • p) = a • sourcePolynomialTestL2 p := by
  calc
    sourcePolynomialTestL2 (a • p) =
        ((sourcePolynomialTest_memLpTwo p).const_smul a).toLp
          (a • sourcePolynomialTest p) := by
      apply MemLp.toLp_congr
      filter_upwards [] with x
      exact congr_fun (sourcePolynomialTest_smul a p) x
    _ = a • sourcePolynomialTestL2 p :=
      MemLp.toLp_const_smul a (sourcePolynomialTest_memLpTwo p)

/-- The polynomial representation of the `j`-th shifted-Legendre test is
definitionally the existing `L²` test representative. -/
theorem sourcePolynomialTestL2_realShiftedLegendrePolynomial (j : ℕ) :
    sourcePolynomialTestL2 (realShiftedLegendrePolynomial j) =
      shiftedLegendreTestL2 j := by
  rfl

/-- Affine evaluation transfers the degree-`≤ M` polynomial span to the
finite shifted-Legendre `L²` test span. -/
theorem sourcePolynomialTestL2_mem_shiftedLegendreL2Subspace_of_mem_degreeLE
    {M : ℕ} {p : Polynomial ℝ} (hp : p ∈ Polynomial.degreeLE ℝ M) :
    sourcePolynomialTestL2 p ∈ shiftedLegendreL2Subspace M := by
  have hspan := mem_span_realShiftedLegendrePolynomial_of_mem_degreeLE hp
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hspan
  · rintro q ⟨j, rfl⟩
    rw [sourcePolynomialTestL2_realShiftedLegendrePolynomial]
    exact shiftedLegendreTestL2_mem_shiftedLegendreL2Subspace M j
  · rw [sourcePolynomialTestL2_zero]
    exact Submodule.zero_mem _
  · intro p q _ _ hp hq
    rw [sourcePolynomialTestL2_add]
    exact Submodule.add_mem _ hp hq
  · intro a p _ hp
    rw [sourcePolynomialTestL2_smul]
    exact Submodule.smul_mem _ a hp

end

end MMNNTrain
