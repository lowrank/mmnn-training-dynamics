import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexHiddenExtension
import MMNNTrain.Initialization.Compression.Taylor.InitializationHiddenTaylorFixedOrderTail

/-!
Finite-probability control of one centred complex hidden coordinate at one
fixed complex point.  The fixed block and point are deterministic; the bias is
removed exactly.  This is intentionally a pointwise statement, with no circle
supremum, net, or outer-feature claim.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal

noncomputable section

/-- One initialized complex hidden coordinate with its real hidden bias
removed. -/
def initializationCenteredComplexHiddenCoordinate {n r : ℕ}
    (fixed : FixedParameters n r) (i : Fin r) (ζ : ℂ)
    (z : InitializationCoordinate n r → ℝ) : ℂ :=
  complexHiddenCoordinate fixed (decodeInitialization z).2 i ζ -
    (decodeInitialization z).2.hiddenBias i

/-- The exact real-part variance proxy of the weighted hidden row at `ζ`. -/
def complexHiddenRealVarianceProxy {n r : ℕ} (fixed : FixedParameters n r)
    (ζ : ℂ) : ℝ≥0 :=
  hiddenWeightRowLinearVarianceProxy n
    (fun j => (complexInnerFeature fixed j ζ).re)

/-- The exact imaginary-part variance proxy of the weighted hidden row at
`ζ`. -/
def complexHiddenImagVarianceProxy {n r : ℕ} (fixed : FixedParameters n r)
    (ζ : ℂ) : ℝ≥0 :=
  hiddenWeightRowLinearVarianceProxy n
    (fun j => (complexInnerFeature fixed j ζ).im)

/-- Removing the bias leaves exactly the complex weighted hidden row. -/
theorem initializationCenteredComplexHiddenCoordinate_eq_sum
    {n r : ℕ} (fixed : FixedParameters n r) (i : Fin r) (ζ : ℂ)
    (z : InitializationCoordinate n r → ℝ) :
    initializationCenteredComplexHiddenCoordinate fixed i ζ z =
      ∑ j, (z (.hiddenWeight i j) : ℂ) * complexInnerFeature fixed j ζ := by
  simp [initializationCenteredComplexHiddenCoordinate, complexHiddenCoordinate]
  apply Finset.sum_congr rfl
  intro j _
  rw [decodeInitialization_hiddenWeight]

/-- Real part of the centred complex coordinate is a real weighted hidden
row, with the displayed deterministic coefficients. -/
theorem re_initializationCenteredComplexHiddenCoordinate
    {n r : ℕ} (fixed : FixedParameters n r) (i : Fin r) (ζ : ℂ)
    (z : InitializationCoordinate n r → ℝ) :
    (initializationCenteredComplexHiddenCoordinate fixed i ζ z).re =
      ∑ j, (complexInnerFeature fixed j ζ).re * z (.hiddenWeight i j) := by
  rw [initializationCenteredComplexHiddenCoordinate_eq_sum]
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Imaginary part of the centred complex coordinate is a real weighted
hidden row, with the displayed deterministic coefficients. -/
theorem im_initializationCenteredComplexHiddenCoordinate
    {n r : ℕ} (fixed : FixedParameters n r) (i : Fin r) (ζ : ℂ)
    (z : InitializationCoordinate n r → ℝ) :
    (initializationCenteredComplexHiddenCoordinate fixed i ζ z).im =
      ∑ j, (complexInnerFeature fixed j ζ).im * z (.hiddenWeight i j) := by
  rw [initializationCenteredComplexHiddenCoordinate_eq_sum]
  simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The real part at one fixed complex point has the row's exact
sub-Gaussian variance proxy. -/
theorem initialization_centeredComplexHiddenCoordinate_re_hasSubgaussianMGF
    {n r : ℕ} (fixed : FixedParameters n r) (i : Fin r) (ζ : ℂ) :
    HasSubgaussianMGF (fun z : InitializationCoordinate n r → ℝ =>
      (initializationCenteredComplexHiddenCoordinate fixed i ζ z).re)
      (complexHiddenRealVarianceProxy fixed ζ)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  rw [show (fun z : InitializationCoordinate n r → ℝ =>
      (initializationCenteredComplexHiddenCoordinate fixed i ζ z).re) =
      (fun z => ∑ j, (complexInnerFeature fixed j ζ).re *
        z (.hiddenWeight i j)) by
      funext z
      exact re_initializationCenteredComplexHiddenCoordinate fixed i ζ z]
  exact initialization_hiddenWeight_row_weighted_hasSubgaussianMGF n r i
    (fun j => (complexInnerFeature fixed j ζ).re)

/-- The imaginary part at one fixed complex point has the row's exact
sub-Gaussian variance proxy. -/
theorem initialization_centeredComplexHiddenCoordinate_im_hasSubgaussianMGF
    {n r : ℕ} (fixed : FixedParameters n r) (i : Fin r) (ζ : ℂ) :
    HasSubgaussianMGF (fun z : InitializationCoordinate n r → ℝ =>
      (initializationCenteredComplexHiddenCoordinate fixed i ζ z).im)
      (complexHiddenImagVarianceProxy fixed ζ)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  rw [show (fun z : InitializationCoordinate n r → ℝ =>
      (initializationCenteredComplexHiddenCoordinate fixed i ζ z).im) =
      (fun z => ∑ j, (complexInnerFeature fixed j ζ).im *
        z (.hiddenWeight i j)) by
      funext z
      exact im_initializationCenteredComplexHiddenCoordinate fixed i ζ z]
  exact initialization_hiddenWeight_row_weighted_hasSubgaussianMGF n r i
    (fun j => (complexInnerFeature fixed j ζ).im)

/-- A finite two-sided tail for the real part at a fixed complex point. -/
theorem initialization_centeredComplexHiddenCoordinate_re_absTail_measure_le
    {n r : ℕ} (fixed : FixedParameters n r) (i : Fin r) (ζ : ℂ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      {z | ε ≤ |(initializationCenteredComplexHiddenCoordinate fixed i ζ z).re|} ≤
      2 * Real.exp (-ε ^ 2 /
        (2 * (complexHiddenRealVarianceProxy fixed ζ : ℝ))) := by
  rw [show {z | ε ≤ |(initializationCenteredComplexHiddenCoordinate fixed i ζ z).re|} =
      {z | ε ≤ |∑ j, (complexInnerFeature fixed j ζ).re *
        z (.hiddenWeight i j)|} by
      ext z
      simp only [Set.mem_ofPred_eq]
      rw [re_initializationCenteredComplexHiddenCoordinate]]
  exact initialization_hiddenWeight_row_weighted_absTail_measure_le n r i
    (fun j => (complexInnerFeature fixed j ζ).re) hε

/-- A finite two-sided tail for the imaginary part at a fixed complex point. -/
theorem initialization_centeredComplexHiddenCoordinate_im_absTail_measure_le
    {n r : ℕ} (fixed : FixedParameters n r) (i : Fin r) (ζ : ℂ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      {z | ε ≤ |(initializationCenteredComplexHiddenCoordinate fixed i ζ z).im|} ≤
      2 * Real.exp (-ε ^ 2 /
        (2 * (complexHiddenImagVarianceProxy fixed ζ : ℝ))) := by
  rw [show {z | ε ≤ |(initializationCenteredComplexHiddenCoordinate fixed i ζ z).im|} =
      {z | ε ≤ |∑ j, (complexInnerFeature fixed j ζ).im *
        z (.hiddenWeight i j)|} by
      ext z
      simp only [Set.mem_ofPred_eq]
      rw [im_initializationCenteredComplexHiddenCoordinate]]
  exact initialization_hiddenWeight_row_weighted_absTail_measure_le n r i
    (fun j => (complexInnerFeature fixed j ζ).im) hε

/-- A finite pointwise complex-norm tail.  This is merely a union of the
real and imaginary row tails at threshold `ε / 2`; it does not control a
complex circle or a Taylor-coefficient family. -/
theorem initialization_centeredComplexHiddenCoordinate_norm_tail_measure_le
    {n r : ℕ} (fixed : FixedParameters n r) (i : Fin r) (ζ : ℂ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      {z | ε ≤ ‖initializationCenteredComplexHiddenCoordinate fixed i ζ z‖} ≤
      2 * Real.exp (-(ε / 2) ^ 2 /
        (2 * (complexHiddenRealVarianceProxy fixed ζ : ℝ))) +
      2 * Real.exp (-(ε / 2) ^ 2 /
        (2 * (complexHiddenImagVarianceProxy fixed ζ : ℝ))) := by
  let u : (InitializationCoordinate n r → ℝ) → ℝ := fun z =>
    (initializationCenteredComplexHiddenCoordinate fixed i ζ z).re
  let v : (InitializationCoordinate n r → ℝ) → ℝ := fun z =>
    (initializationCenteredComplexHiddenCoordinate fixed i ζ z).im
  have hsubset : {z | ε ≤ ‖initializationCenteredComplexHiddenCoordinate fixed i ζ z‖} ⊆
      {z | ε / 2 ≤ |u z|} ∪ {z | ε / 2 ≤ |v z|} := by
    intro z hz
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    by_contra h
    push Not at h
    have hnorm : ‖initializationCenteredComplexHiddenCoordinate fixed i ζ z‖ ≤
        |u z| + |v z| := by
      exact Complex.norm_le_abs_re_add_abs_im _
    have hlt : |u z| + |v z| < ε := by
      nlinarith [h.1, h.2]
    exact (not_lt_of_ge hz) (lt_of_le_of_lt hnorm hlt)
  calc
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        {z | ε ≤ ‖initializationCenteredComplexHiddenCoordinate fixed i ζ z‖} ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        ({z | ε / 2 ≤ |u z|} ∪ {z | ε / 2 ≤ |v z|}) :=
      measureReal_mono hsubset
    _ ≤ (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real {z | ε / 2 ≤ |u z|} +
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real {z | ε / 2 ≤ |v z|} :=
      measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-(ε / 2) ^ 2 /
          (2 * (complexHiddenRealVarianceProxy fixed ζ : ℝ))) +
        2 * Real.exp (-(ε / 2) ^ 2 /
          (2 * (complexHiddenImagVarianceProxy fixed ζ : ℝ))) := by
      gcongr
      · exact initialization_centeredComplexHiddenCoordinate_re_absTail_measure_le
          fixed i ζ (by positivity)
      · exact initialization_centeredComplexHiddenCoordinate_im_absTail_measure_le
          fixed i ζ (by positivity)

end

end MMNNTrain
