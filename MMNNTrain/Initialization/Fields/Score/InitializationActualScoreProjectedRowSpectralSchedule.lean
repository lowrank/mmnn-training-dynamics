import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedChordQuadraticRemainder
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightRowFiniteUnionTail
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightRowVarianceEnvelope
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryGaussianBudgetCalibration
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryEvent
import MMNNTrain.Initialization.EntryEvent.InitializationBasicEntryUniformChord
import MMNNTrain.Initialization.ProbabilityBounds.InitializationSignedQuadraticMatrixGaussianTail
import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenQuadraticCenteredSymmetricReduction
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic

/-!
# Projected-row spectral schedule for the exact compactified score

For a deterministic hidden-space projection, the literal quadratic coefficient
factors into a bounded kernel integral times one Gaussian outer-row projection.
The existing row-linear Gaussian tail therefore gives an `O(log(n/δ)/r)`
quadratic spectral budget, sharper than the coordinatewise full-entry cap.
This does not cover projections chosen adaptively from the outer-weight matrix.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

/-- The row-independent (with respect to hidden response index) kernel factor
in one literal compactified quadratic score coefficient. -/
def actualScoreCompactifiedKernelCoefficient {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (fixed : FixedParameters n r) (x y : ℝ)
    (k l : Fin n) : ℝ :=
  ∫ t, initialOuterFeatureFromEnvironment e k t *
      Real.cos (initialOuterPhaseFromEnvironment e l t) *
        innerKernelCompactifiedChord fixed x y t ∂normalizedIntervalMeasure

/-- The literal coefficient of one amplitude pair factors through the outer
weight in its response row.  The phase is allowed to depend on all outer
weights: only the separate cosine factor is bounded later. -/
theorem initialHiddenKickScoreQuadraticCoefficient_compactifiedChord_factor
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (fixed : FixedParameters n r)
    (x y : ℝ) (i : Fin r) (k l : Fin n) :
    initialHiddenKickScoreQuadraticCoefficient e
      (innerKernelCompactifiedChord fixed x y) i k l =
        initialOuterWeightFromEnvironment e l i *
          actualScoreCompactifiedKernelCoefficient e fixed x y k l := by
  unfold initialHiddenKickScoreQuadraticCoefficient actualScoreCompactifiedKernelCoefficient
    initialHiddenResponseFeature
  calc
    (∫ t, initialOuterFeatureFromEnvironment e k t *
        (Real.cos (initialOuterPhaseFromEnvironment e l t) *
          initialOuterWeightFromEnvironment e l i) *
          innerKernelCompactifiedChord fixed x y t ∂normalizedIntervalMeasure) =
      ∫ t, initialOuterWeightFromEnvironment e l i *
        (initialOuterFeatureFromEnvironment e k t *
          Real.cos (initialOuterPhaseFromEnvironment e l t) *
          innerKernelCompactifiedChord fixed x y t) ∂normalizedIntervalMeasure := by
      congr 1
      funext t
      ring
    _ = initialOuterWeightFromEnvironment e l i *
        ∫ t, initialOuterFeatureFromEnvironment e k t *
          Real.cos (initialOuterPhaseFromEnvironment e l t) *
          innerKernelCompactifiedChord fixed x y t ∂normalizedIntervalMeasure :=
      integral_const_mul _ _

/-- Under the compact fixed-block frequency support, every kernel factor has
absolute value at most one. -/
theorem abs_actualScoreCompactifiedKernelCoefficient_le_one
    {n r : ℕ} (hn : 0 < n) (e : NonAmplitudeEnvironment n r)
    (fixed : FixedParameters n r) (x y : ℝ)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1) (k l : Fin n) :
    |actualScoreCompactifiedKernelCoefficient e fixed x y k l| ≤ 1 := by
  unfold actualScoreCompactifiedKernelCoefficient
  apply abs_integral_normalizedIntervalMeasure_le_of_abs_le
  intro t
  simp only [abs_mul]
  have hsin : |initialOuterFeatureFromEnvironment e k t| ≤ 1 := by
    unfold initialOuterFeatureFromEnvironment
    exact Real.abs_sin_le_one _
  have hcos : |Real.cos (initialOuterPhaseFromEnvironment e l t)| ≤ 1 :=
    Real.abs_cos_le_one _
  have hkernel : |innerKernelCompactifiedChord fixed x y t| ≤ 1 :=
    abs_innerKernelCompactifiedChord_le_one fixed hn hfrequency x y t
  have hfirst : |initialOuterFeatureFromEnvironment e k t| *
      |Real.cos (initialOuterPhaseFromEnvironment e l t)| ≤ 1 :=
    (mul_le_mul hsin hcos (abs_nonneg _) (by norm_num)).trans (by norm_num)
  calc
    |initialOuterFeatureFromEnvironment e k t| *
        |Real.cos (initialOuterPhaseFromEnvironment e l t)| *
        |innerKernelCompactifiedChord fixed x y t| ≤ 1 * (1 * 1) := by
      calc
        _ ≤ 1 * |innerKernelCompactifiedChord fixed x y t| :=
          mul_le_mul_of_nonneg_right hfirst (abs_nonneg _)
        _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left hkernel (by norm_num)
        _ = 1 * (1 * 1) := by ring
    _ = 1 := by norm_num

/-- The literal projected quadratic coefficient matrix in the compactified
amplitude polynomial. -/
def actualScoreProjectedQuadraticCoefficientMatrix {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (fixed : FixedParameters n r) (x y : ℝ)
    (w : Fin r → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun k l ↦ ∑ i, w i * initialHiddenKickScoreQuadraticCoefficient e
    (innerKernelCompactifiedChord fixed x y) i k l

/-- The weighted projection of initialized outer row `l`. -/
def actualScoreProjectedOuterRow (n r : ℕ) (w : Fin r → ℝ)
    (z : InitializationCoordinate n r → ℝ) (l : Fin n) : ℝ :=
  ∑ i, w i * z (.outerWeight l i)

/-- The projected coefficient matrix factors exactly as a bounded kernel
coefficient times its outer-row projection. -/
theorem actualScoreProjectedQuadraticCoefficientMatrix_eq_kernel_mul_outerRow
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ)
    (fixed : FixedParameters n r) (x y : ℝ) (w : Fin r → ℝ) (k l : Fin n) :
    actualScoreProjectedQuadraticCoefficientMatrix
        (nonAmplitudeEnvironmentTuple n r z) fixed x y w k l =
      actualScoreCompactifiedKernelCoefficient
          (nonAmplitudeEnvironmentTuple n r z) fixed x y k l *
        actualScoreProjectedOuterRow n r w z l := by
  unfold actualScoreProjectedQuadraticCoefficientMatrix actualScoreProjectedOuterRow
  rw [show (∑ i, w i * initialHiddenKickScoreQuadraticCoefficient
      (nonAmplitudeEnvironmentTuple n r z)
      (innerKernelCompactifiedChord fixed x y) i k l) =
      ∑ i, (w i * initialOuterWeightFromEnvironment
          (nonAmplitudeEnvironmentTuple n r z) l i) *
        actualScoreCompactifiedKernelCoefficient
          (nonAmplitudeEnvironmentTuple n r z) fixed x y k l by
    apply Finset.sum_congr rfl
    intro i _
    rw [initialHiddenKickScoreQuadraticCoefficient_compactifiedChord_factor]
    ring]
  rw [← Finset.sum_mul]
  calc
    (∑ i, w i * initialOuterWeightFromEnvironment
        (nonAmplitudeEnvironmentTuple n r z) l i) *
        actualScoreCompactifiedKernelCoefficient
          (nonAmplitudeEnvironmentTuple n r z) fixed x y k l =
      (∑ i, w i * z (.outerWeight l i)) *
        actualScoreCompactifiedKernelCoefficient
          (nonAmplitudeEnvironmentTuple n r z) fixed x y k l := by
        congr 1
    _ = actualScoreCompactifiedKernelCoefficient
          (nonAmplitudeEnvironmentTuple n r z) fixed x y k l *
        ∑ i, w i * z (.outerWeight l i) := by ring

/-- The deterministic row event controlling every projected outer-row
coefficient. -/
def actualScoreProjectedOuterRowsGoodEvent {n r : ℕ}
    (w : Fin r → ℝ) (T : ℝ) : Set (InitializationCoordinate n r → ℝ) :=
  (outerWeightRowsWeightedAbsTailEvent n r w T)ᶜ

theorem actualScoreProjectedOuterRowsGoodEvent_bound
    {n r : ℕ} (w : Fin r → ℝ) {T : ℝ}
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ actualScoreProjectedOuterRowsGoodEvent w T) :
    ∀ l, |actualScoreProjectedOuterRow n r w z l| ≤ T := by
  intro l
  have hnot : ¬ T ≤ |actualScoreProjectedOuterRow n r w z l| := by
    intro hlarge
    have hmem : z ∈ outerWeightRowsWeightedAbsTailEvent n r w T := by
      apply Set.mem_iUnion.mpr ⟨l, ?_⟩
      change T ≤ |∑ i, w i * z (.outerWeight l i)|
      simpa only [actualScoreProjectedOuterRow] using hlarge
    exact hz hmem
  exact le_of_not_ge hnot

/-- On the row event and compact frequency support, the projected literal
coefficient matrix has all entries bounded by the selected row threshold. -/
theorem abs_actualScoreProjectedQuadraticCoefficientMatrix_le_of_row_event
    {n r : ℕ} (hn : 0 < n) (z : InitializationCoordinate n r → ℝ)
    (fixed : FixedParameters n r) (x y : ℝ) (w : Fin r → ℝ) {T : ℝ}
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (hz : z ∈ actualScoreProjectedOuterRowsGoodEvent w T) (k l : Fin n) :
    |actualScoreProjectedQuadraticCoefficientMatrix
        (nonAmplitudeEnvironmentTuple n r z) fixed x y w k l| ≤ T := by
  rw [actualScoreProjectedQuadraticCoefficientMatrix_eq_kernel_mul_outerRow]
  rw [abs_mul]
  calc
    |actualScoreCompactifiedKernelCoefficient
        (nonAmplitudeEnvironmentTuple n r z) fixed x y k l| *
        |actualScoreProjectedOuterRow n r w z l| ≤ 1 * T :=
      mul_le_mul
        (abs_actualScoreCompactifiedKernelCoefficient_le_one hn _ fixed x y hfrequency k l)
        (actualScoreProjectedOuterRowsGoodEvent_bound w z hz l)
        (abs_nonneg _)
        (by norm_num)
    _ = T := by ring

/-- The symmetric coefficient matrix associated with the projected score. -/
def actualScoreProjectedSymmetricMatrix {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (fixed : FixedParameters n r) (x y : ℝ)
    (w : Fin r → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  sourceInitialHiddenQuadraticSymmetricPart
    (actualScoreProjectedQuadraticCoefficientMatrix e fixed x y w)

/-- The standardized Hermitian amplitude matrix for the projected score. -/
def actualScoreProjectedHermitianMatrix {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (fixed : FixedParameters n r) (x y : ℝ)
    (w : Fin r → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (Real.sqrt (n : ℝ))⁻¹ ^ 2 • actualScoreProjectedSymmetricMatrix e fixed x y w

theorem actualScoreProjectedHermitianMatrix_isHermitian
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (fixed : FixedParameters n r)
    (x y : ℝ) (w : Fin r → ℝ) :
    (actualScoreProjectedHermitianMatrix e fixed x y w).IsHermitian := by
  unfold actualScoreProjectedHermitianMatrix actualScoreProjectedSymmetricMatrix
  exact Matrix.IsHermitian.smul
    (sourceInitialHiddenQuadraticSymmetricPart_isHermitian _)
    (isSelfAdjoint_iff.mpr rfl)

/-- On the projected-row good event, the standardized literal Hermitian
matrix has entries at most `T/n`. -/
theorem abs_actualScoreProjectedHermitianMatrix_le_of_row_event
    {n r : ℕ} (hn : 0 < n) (z : InitializationCoordinate n r → ℝ)
    (fixed : FixedParameters n r) (x y : ℝ) (w : Fin r → ℝ) {T : ℝ}
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (hz : z ∈ actualScoreProjectedOuterRowsGoodEvent w T) (k l : Fin n) :
    |actualScoreProjectedHermitianMatrix
        (nonAmplitudeEnvironmentTuple n r z) fixed x y w k l| ≤ T / (n : ℝ) := by
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast hn
  have hscale : (Real.sqrt (n : ℝ))⁻¹ ^ 2 = (n : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt hnReal.le]
  unfold actualScoreProjectedHermitianMatrix actualScoreProjectedSymmetricMatrix
  rw [hscale]
  change |(n : ℝ)⁻¹ * ((1 / 2 : ℝ) *
      (actualScoreProjectedQuadraticCoefficientMatrix
        (nonAmplitudeEnvironmentTuple n r z) fixed x y w k l +
       actualScoreProjectedQuadraticCoefficientMatrix
        (nonAmplitudeEnvironmentTuple n r z) fixed x y w l k))| ≤ _
  rw [abs_mul, abs_of_pos (inv_pos.mpr hnReal), abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (1 / 2 : ℝ))]
  have hkl := abs_actualScoreProjectedQuadraticCoefficientMatrix_le_of_row_event
    hn z fixed x y w hfrequency hz k l
  have hlk := abs_actualScoreProjectedQuadraticCoefficientMatrix_le_of_row_event
    hn z fixed x y w hfrequency hz l k
  have hsum :
      |actualScoreProjectedQuadraticCoefficientMatrix
          (nonAmplitudeEnvironmentTuple n r z) fixed x y w k l +
       actualScoreProjectedQuadraticCoefficientMatrix
          (nonAmplitudeEnvironmentTuple n r z) fixed x y w l k| ≤ T + T :=
    (abs_add_le _ _).trans (add_le_add hkl hlk)
  calc
    (n : ℝ)⁻¹ * ((1 / 2 : ℝ) *
        |actualScoreProjectedQuadraticCoefficientMatrix
          (nonAmplitudeEnvironmentTuple n r z) fixed x y w k l +
         actualScoreProjectedQuadraticCoefficientMatrix
          (nonAmplitudeEnvironmentTuple n r z) fixed x y w l k|) ≤
      (n : ℝ)⁻¹ * ((1 / 2 : ℝ) * (T + T)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsum (by norm_num))
          (inv_nonneg.mpr hnReal.le)
    _ = T / (n : ℝ) := by rw [div_eq_mul_inv]; ring

/-- For a symmetric matrix, the signed eigenvalue square sum is the entrywise
Frobenius square sum. -/
theorem actualScoreSignedEigenvalue_sq_sum_eq_entry_sq_sum
    {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.IsHermitian) :
    ∑ k, hQ.eigenvalues k ^ 2 = ∑ k, ∑ l, Q k l ^ 2 := by
  let U : Matrix (Fin n) (Fin n) ℝ := hQ.eigenvectorUnitary
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal hQ.eigenvalues
  have hspec : Q = U * D * star U := by
    simpa [U, D, Unitary.conjStarAlgAut_apply] using hQ.spectral_theorem
  have hunit : star U * U = 1 := by
    simpa only [U] using Unitary.coe_star_mul_self hQ.eigenvectorUnitary
  have htraceDiagonal : Matrix.trace (D * D) = ∑ k, hQ.eigenvalues k ^ 2 := by
    calc
      Matrix.trace (D * D) = Matrix.trace (Matrix.diagonal
          (fun k ↦ hQ.eigenvalues k * hQ.eigenvalues k)) := by
        change Matrix.trace (Matrix.diagonal hQ.eigenvalues *
          Matrix.diagonal hQ.eigenvalues) = _
        rw [Matrix.diagonal_mul_diagonal]
      _ = ∑ k, hQ.eigenvalues k ^ 2 := by
        rw [Matrix.trace_diagonal]
        apply Finset.sum_congr rfl
        intro k _
        ring
  have htraceSpectral : Matrix.trace (Q * Q) = ∑ k, hQ.eigenvalues k ^ 2 := by
    calc
      Matrix.trace (Q * Q) = Matrix.trace ((U * D * star U) * (U * D * star U)) := by
        rw [hspec]
      _ = Matrix.trace (U * (D * D) * star U) := by
        congr 1
        calc
          (U * D * star U) * (U * D * star U) = U * D * (star U * U) * D * star U := by
            noncomm_ring
          _ = U * (D * D) * star U := by rw [hunit]; noncomm_ring
      _ = Matrix.trace (D * D) := by
        rw [Matrix.trace_mul_cycle U (D * D) (star U), hunit, Matrix.one_mul]
      _ = _ := htraceDiagonal
  have htraceEntries : Matrix.trace (Q * Q) = ∑ k, ∑ l, Q k l ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    have hsym : Q l k = Q k l := by simpa using hQ.apply k l
    rw [hsym]
    ring
  exact htraceSpectral.symm.trans htraceEntries

/-- An entrywise `T/n` bound gives squared signed-eigenvalue mass at most
`T²`, uniformly in ambient amplitude dimension. -/
theorem actualScoreSignedEigenvalue_sq_sum_le_of_entry_bound
    {n : ℕ} (hn : n ≠ 0) (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.IsHermitian)
    {T : ℝ} (hT : 0 ≤ T) (hentry : ∀ k l, |Q k l| ≤ T / (n : ℝ)) :
    ∑ k, hQ.eigenvalues k ^ 2 ≤ T ^ 2 := by
  rw [actualScoreSignedEigenvalue_sq_sum_eq_entry_sq_sum Q hQ]
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hsum : ∑ k : Fin n, ∑ l : Fin n, Q k l ^ 2 ≤
      ∑ _k : Fin n, ∑ _l : Fin n, (T / (n : ℝ)) ^ 2 := by
    apply Finset.sum_le_sum
    intro k _
    apply Finset.sum_le_sum
    intro l _
    rw [← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) (div_nonneg hT hnpos.le)).mpr (hentry k l)
  calc
    ∑ k : Fin n, ∑ l : Fin n, Q k l ^ 2 ≤
        ∑ _k : Fin n, ∑ _l : Fin n, (T / (n : ℝ)) ^ 2 := hsum
    _ = T ^ 2 := by
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      field_simp

/-- The actual compactified-score projected matrix has the sharper signed
spectral budget `T²` on the projected-row event. -/
theorem actualScoreProjectedHermitianMatrix_signedEigenvalue_sq_sum_le_of_row_event
    {n r : ℕ} (hn : 0 < n) (z : InitializationCoordinate n r → ℝ)
    (fixed : FixedParameters n r) (x y : ℝ) (w : Fin r → ℝ) {T : ℝ}
    (hT : 0 ≤ T) (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (hz : z ∈ actualScoreProjectedOuterRowsGoodEvent w T) :
    ∑ k, (actualScoreProjectedHermitianMatrix_isHermitian
        (nonAmplitudeEnvironmentTuple n r z) fixed x y w).eigenvalues k ^ 2 ≤ T ^ 2 := by
  let Q := actualScoreProjectedHermitianMatrix
    (nonAmplitudeEnvironmentTuple n r z) fixed x y w
  let hQ := actualScoreProjectedHermitianMatrix_isHermitian
    (nonAmplitudeEnvironmentTuple n r z) fixed x y w
  have hentry : ∀ k l, |Q k l| ≤ T / (n : ℝ) := by
    intro k l
    simpa only [Q] using
      abs_actualScoreProjectedHermitianMatrix_le_of_row_event
        hn z fixed x y w hfrequency hz k l
  have hbudget := actualScoreSignedEigenvalue_sq_sum_le_of_entry_bound
    (Nat.ne_of_gt hn) Q hQ hT hentry
  simpa only [Q, hQ] using hbudget

/-- Full entry supplies the compact frequency support needed by the actual
compactified score; the sharper outer-row event supplies its projected
coefficient control. -/
theorem actualScoreProjectedHermitianMatrix_signedEigenvalue_sq_sum_le_of_fullEntry_and_row_event
    {n r : ℕ} (hn : 0 < n) (B A W H : ℝ)
    (z : InitializationCoordinate n r → ℝ)
    (hentry : z ∈ fullEntryEvent n r B A W H)
    (w : Fin r → ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hrow : z ∈ actualScoreProjectedOuterRowsGoodEvent w T) (x y : ℝ) :
    ∑ k, (actualScoreProjectedHermitianMatrix_isHermitian
        (nonAmplitudeEnvironmentTuple n r z) (decodeInitialization z).1 x y w).eigenvalues k ^ 2 ≤
      T ^ 2 := by
  have hfrequency : ∀ j, |(decodeInitialization z).1.innerFrequency j| ≤ 1 := by
    apply decodeInitialization_innerFrequency_abs_le_one_of_mem_allInnerFrequencyUnitEvent z
    exact basicEntryUniformSupportEvent_mem_allInnerFrequencyUnitEvent B A W z
      (fullEntryEvent_mem_basicEntryUniformSupportEvent B A W H z hentry)
  exact actualScoreProjectedHermitianMatrix_signedEigenvalue_sq_sum_le_of_row_event
    hn z (decodeInitialization z).1 x y w hT hfrequency hrow

/-- The radius for the maximum of `n` fixed-direction outer-row projections.
For a unit `w`, each projection has variance exactly `1/(3r)`. -/
noncomputable def actualScoreProjectedRowGaussianThreshold
    (n r : ℕ) (δ : ℝ) : ℝ :=
  Real.sqrt (2 * (1 / (3 * (r : ℝ))) * Real.log (2 * (n : ℝ) / δ))

theorem actualScoreProjectedRowGaussianThreshold_sq
    {n r : ℕ} {δ : ℝ} (hn : n ≠ 0) (hr : r ≠ 0)
    (hδ : 0 < δ) (hbudget : δ ≤ 2 * (n : ℝ)) :
    actualScoreProjectedRowGaussianThreshold n r δ ^ 2 =
      (2 / (3 * (r : ℝ))) * Real.log (2 * (n : ℝ) / δ) := by
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hrReal : 0 < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
  have hratio : 1 ≤ 2 * (n : ℝ) / δ := by
    apply (le_div_iff₀ hδ).mpr
    simpa using hbudget
  have hlog : 0 ≤ Real.log (2 * (n : ℝ) / δ) := Real.log_nonneg hratio
  unfold actualScoreProjectedRowGaussianThreshold
  rw [Real.sq_sqrt (mul_nonneg (by positivity) hlog)]
  field_simp [ne_of_gt hrReal]

/-- On the shared fixed-direction schedule, the actual projected score matrix
has signed-eigenvalue square sum at most
`(2/(3r)) log(2n/δ)`, a factor `r` sharper than coordinatewise full entry. -/
theorem actualScoreProjectedHermitianMatrix_signedEigenvalue_sq_sum_le_of_scheduled_row_event
    {n r : ℕ} (hn : 0 < n) (hr : r ≠ 0) (B A W H : ℝ)
    (z : InitializationCoordinate n r → ℝ)
    (hentry : z ∈ fullEntryEvent n r B A W H)
    (w : Fin r → ℝ) {δ : ℝ}
    (hδ : 0 < δ) (hbudget : δ ≤ 2 * (n : ℝ)) (x y : ℝ)
    (hrow : z ∈ actualScoreProjectedOuterRowsGoodEvent w
      (actualScoreProjectedRowGaussianThreshold n r δ)) :
    ∑ k, (actualScoreProjectedHermitianMatrix_isHermitian
        (nonAmplitudeEnvironmentTuple n r z) (decodeInitialization z).1 x y w).eigenvalues k ^ 2 ≤
      (2 / (3 * (r : ℝ))) * Real.log (2 * (n : ℝ) / δ) := by
  have hthreshold : 0 ≤ actualScoreProjectedRowGaussianThreshold n r δ :=
    Real.sqrt_nonneg _
  calc
    ∑ k, (actualScoreProjectedHermitianMatrix_isHermitian
        (nonAmplitudeEnvironmentTuple n r z) (decodeInitialization z).1 x y w).eigenvalues k ^ 2 ≤
      actualScoreProjectedRowGaussianThreshold n r δ ^ 2 :=
      actualScoreProjectedHermitianMatrix_signedEigenvalue_sq_sum_le_of_fullEntry_and_row_event
        hn B A W H z hentry w hthreshold hrow x y
    _ = (2 / (3 * (r : ℝ))) * Real.log (2 * (n : ℝ) / δ) :=
      actualScoreProjectedRowGaussianThreshold_sq (Nat.ne_of_gt hn) hr hδ hbudget

/-- The fixed unit-direction projected-row event has failure probability at
most `δ`, using the standard Gaussian row tail and a union over output rows. -/
theorem actualScoreProjectedOuterRowsGoodEvent_measure_compl_le
    {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (w : Fin r → ℝ)
    (hw : ∑ i, w i ^ 2 = 1) {δ : ℝ} (hδ : 0 < δ)
    (hbudget : δ ≤ 2 * (n : ℝ)) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        (actualScoreProjectedOuterRowsGoodEvent w
          (actualScoreProjectedRowGaussianThreshold n r δ))ᶜ ≤ δ := by
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hrReal : 0 < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
  have hproxy : (outerWeightLinearVarianceProxy r w : ℝ) = 1 / (3 * (r : ℝ)) := by
    rw [coe_outerWeightLinearVarianceProxy, outerWeightVariance_coe, hw]
    ring
  have hvariance : 0 < (1 / (3 * (r : ℝ)) : ℝ) := by positivity
  have hcount : 0 < (n : ℝ) := hnReal
  have hquantile :
      2 * Real.exp (-(actualScoreProjectedRowGaussianThreshold n r δ) ^ 2 /
          (2 * (outerWeightLinearVarianceProxy r w : ℝ))) = δ / (n : ℝ) := by
    rw [hproxy]
    simpa only [actualScoreProjectedRowGaussianThreshold] using
      gaussian_tail_at_shared_quantile hvariance hcount hδ hbudget
  simp only [actualScoreProjectedOuterRowsGoodEvent, compl_compl]
  calc
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        (outerWeightRowsWeightedAbsTailEvent n r w
          (actualScoreProjectedRowGaussianThreshold n r δ)) ≤
      ∑ _k : Fin n, 2 * Real.exp
        (-(actualScoreProjectedRowGaussianThreshold n r δ) ^ 2 /
          (2 * (outerWeightLinearVarianceProxy r w : ℝ))) := by
      apply initialization_outerWeight_rows_weighted_absTail_measure_le
      exact Real.sqrt_nonneg _
    _ = δ := by
      simp_rw [hquantile]
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      field_simp

end

#print axioms initialHiddenKickScoreQuadraticCoefficient_compactifiedChord_factor
#print axioms actualScoreProjectedHermitianMatrix_signedEigenvalue_sq_sum_le_of_row_event
#print axioms actualScoreProjectedHermitianMatrix_signedEigenvalue_sq_sum_le_of_scheduled_row_event
#print axioms actualScoreProjectedOuterRowsGoodEvent_measure_compl_le

end MMNNTrain
