import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorFiberGaussianChordKernel
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryFactorialHiddenUniformTail
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryHiddenChordEnergy
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberGaussianChordReference

/-!
Deterministic comparison of the literal frozen-Taylor Gaussian chord kernel
with the actual initialized hidden-chord kernel.

On the factorial-Cauchy good event, the hidden Taylor remainder controls every
coordinate.  This file carries that coordinatewise fact through chord energy
and the exponential covariance kernel.  It deliberately does not prove the
remaining uniform comparison of the actual kernel with its reference average.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- The source-uniform hidden Taylor remainder supplied by the factorial
Cauchy event. -/
def initializationFrozenHiddenTaylorUniformRemainder (n M : ℕ) (H : ℝ) : ℝ :=
  2 * (((n : ℝ) + 1) * H) * (1 / 2 : ℝ) ^ (M + 1)

/-- The source-uniform kernel error induced by the factorial Taylor remainder
and the full-entry hidden-coordinate chord envelope. -/
def initializationFrozenHiddenTaylorGaussianChordUniformError
    (n r M : ℕ) (H : ℝ) : ℝ :=
  (outerWeightVariance r : ℝ) / 2 * (r : ℝ) *
    (2 * initializationFrozenHiddenTaylorUniformRemainder n M H) *
      (2 * initializationFrozenHiddenTaylorUniformRemainder n M H +
        4 * (n : ℝ) * H)

theorem abs_sum_sq_sub_le_of_abs_sub_le_and_abs_le
    {r : ℕ} (u v : Fin r → ℝ) {delta C : ℝ}
    (hdelta : 0 ≤ delta) (hC : 0 ≤ C)
    (herror : ∀ i, |u i - v i| ≤ delta)
    (hbound : ∀ i, |v i| ≤ C) :
    |(∑ i, (u i) ^ 2) - ∑ i, (v i) ^ 2| ≤
      (r : ℝ) * delta * (delta + 2 * C) := by
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ i : Fin r, ((u i) ^ 2 - (v i) ^ 2)| ≤
        ∑ i : Fin r, (|(u i) ^ 2 - (v i) ^ 2|) :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin r, delta * (delta + 2 * C) := by
      apply Finset.sum_le_sum
      intro i _
      rw [sq_sub_sq, abs_mul]
      have hsum : |u i + v i| ≤ delta + 2 * C := by
        calc
          |u i + v i| = |(u i - v i) + v i + v i| := by
            congr 1
            ring
          _ ≤ |(u i - v i) + v i| + |v i| := abs_add_le _ _
          _ ≤ (|u i - v i| + |v i|) + |v i| := by
            exact add_le_add_left (abs_add_le (u i - v i) (v i)) _
          _ ≤ (delta + C) + |v i| := by
            exact add_le_add_left (add_le_add (herror i) (hbound i)) _
          _ ≤ (delta + C) + C := by
            exact add_le_add_right (hbound i) (delta + C)
          _ = delta + 2 * C := by ring
      calc
        |u i + v i| * |u i - v i| ≤ (delta + 2 * C) * delta := by
          exact mul_le_mul hsum (herror i) (abs_nonneg _) (by positivity)
        _ = delta * (delta + 2 * C) := by ring
    _ = (r : ℝ) * delta * (delta + 2 * C) := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
      ring

theorem abs_exp_neg_sub_exp_neg_le_two_abs
    (a b : ℝ) (hb : 0 ≤ b) (hclose : |a - b| ≤ 1) :
    |Real.exp (-a) - Real.exp (-b)| ≤ 2 * |a - b| := by
  have hfactor :
      Real.exp (-a) - Real.exp (-b) =
        Real.exp (-b) * (Real.exp (b - a) - 1) := by
    calc
      Real.exp (-a) - Real.exp (-b) =
          Real.exp ((-b) + (b - a)) - Real.exp (-b) := by
        congr 2 <;> ring
      _ = Real.exp (-b) * Real.exp (b - a) - Real.exp (-b) := by
        rw [Real.exp_add]
      _ = Real.exp (-b) * (Real.exp (b - a) - 1) := by ring
  have hfactor_le_one : Real.exp (-b) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith
  have hlocal : |Real.exp (b - a) - 1| ≤ 2 * |b - a| := by
    apply Real.abs_exp_sub_one_le
    simpa only [abs_sub_comm] using hclose
  rw [hfactor, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
  calc
    Real.exp (-b) * |Real.exp (b - a) - 1| ≤ 1 * (2 * |b - a|) := by
      exact mul_le_mul hfactor_le_one hlocal (abs_nonneg _) (by positivity)
    _ = 2 * |a - b| := by
      rw [abs_sub_comm]
      ring

/-- A quadratic-energy error controls the corresponding half-Gaussian kernel
in the unit regime. The two chord-kernel comparisons use the same estimate. -/
theorem abs_half_exp_neg_quadratic_sub_le
    {r : ℕ} (sigma : ℝ) (u v : Fin r → ℝ) {E : ℝ}
    (hsigma : 0 ≤ sigma) (henergy : |(∑ i, (u i) ^ 2) - ∑ i, (v i) ^ 2| ≤ E)
    (hsmall : sigma / 2 * E ≤ 1) :
    |Real.exp (-(sigma * (∑ i, (u i) ^ 2) / 2)) / 2 -
      Real.exp (-(sigma * (∑ i, (v i) ^ 2) / 2)) / 2| ≤ sigma / 2 * E := by
  have hsigma_half : 0 ≤ sigma / 2 := by positivity
  have hscaled :
      |sigma * (∑ i, (u i) ^ 2) / 2 - sigma * (∑ i, (v i) ^ 2) / 2| ≤
        sigma / 2 * E := by
    calc
      |sigma * (∑ i, (u i) ^ 2) / 2 - sigma * (∑ i, (v i) ^ 2) / 2| =
          |(sigma / 2) * ((∑ i, (u i) ^ 2) - ∑ i, (v i) ^ 2)| := by
        congr 1
        ring
      _ = sigma / 2 * |(∑ i, (u i) ^ 2) - ∑ i, (v i) ^ 2| := by
        rw [abs_mul, abs_of_nonneg hsigma_half]
      _ ≤ sigma / 2 * E := mul_le_mul_of_nonneg_left henergy hsigma_half
  have hactual_nonneg : 0 ≤ sigma * (∑ i, (v i) ^ 2) / 2 := by
    exact div_nonneg (mul_nonneg hsigma (Finset.sum_nonneg fun i _ ↦ sq_nonneg _))
      (by norm_num)
  have hlocal := abs_exp_neg_sub_exp_neg_le_two_abs
    (sigma * (∑ i, (u i) ^ 2) / 2)
    (sigma * (∑ i, (v i) ^ 2) / 2)
    hactual_nonneg (hscaled.trans hsmall)
  calc
    |Real.exp (-(sigma * (∑ i, (u i) ^ 2) / 2)) / 2 -
        Real.exp (-(sigma * (∑ i, (v i) ^ 2) / 2)) / 2| =
        |Real.exp (-(sigma * (∑ i, (u i) ^ 2) / 2)) -
          Real.exp (-(sigma * (∑ i, (v i) ^ 2) / 2))| / 2 := by
      rw [← sub_div, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    _ ≤ (2 * |sigma * (∑ i, (u i) ^ 2) / 2 -
        sigma * (∑ i, (v i) ^ 2) / 2|) / 2 := by
      exact div_le_div_of_nonneg_right hlocal (by norm_num)
    _ = |sigma * (∑ i, (u i) ^ 2) / 2 -
        sigma * (∑ i, (v i) ^ 2) / 2| := by ring
    _ ≤ sigma / 2 * E := hscaled

/-- On the factorial-Cauchy good event, the canonical fibre Taylor
polynomial at a source-rescaled point is close to the literal hidden
coordinate by the displayed uniform remainder. -/
theorem abs_outerFeatureMatrixFiberFrozenHiddenTaylorPolynomial_sub_hiddenCoordinate_le_of_mem
    {n r : ℕ} (B A W H : ℝ) {z : InitializationCoordinate n r → ℝ}
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hz : z ∈ initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H)
    (i : Fin r) (M : ℕ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    |outerFeatureMatrixFiberFrozenHiddenTaylorPolynomial M
        (outerFeatureMatrixEnvironmentTuple n r z) i ((x + 1) / 2) -
      hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x| ≤
      initializationFrozenHiddenTaylorUniformRemainder n M H := by
  rw [outerFeatureMatrixFiberFrozenHiddenTaylorPolynomial_apply_eq_candidate]
  have htail :=
    initializationFullEntryFactorialCauchyHiddenGoodEvent_hiddenCoordinate_abs_sub_sourceTaylorPolynomial_le_uniform
      B A W H hcenter hz i M hx
  rw [abs_sub_comm]
  convert htail using 1
  · ring
  · unfold initializationFrozenHiddenTaylorUniformRemainder
    ring

/-- The full entry event gives the coordinatewise hidden chord envelope used
by the frozen-to-actual kernel comparison. -/
theorem fullEntryEvent_abs_decoded_hiddenCoordinate_sub_le
    {n r : ℕ} (B A W H : ℝ) (hH : 0 ≤ H)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (i : Fin r) (x y : ℝ) :
    |hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x -
      hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i y| ≤
      (n : ℝ) * H * |x - y| := by
  have hfrequency : ∀ j, |(decodeInitialization z).1.innerFrequency j| ≤ 1 := by
    apply decodeInitialization_innerFrequency_abs_le_one_of_mem_allInnerFrequencyUnitEvent z
    exact basicEntryUniformSupportEvent_mem_allInnerFrequencyUnitEvent B A W z
      (fullEntryEvent_mem_basicEntryUniformSupportEvent B A W H z hz)
  have hweight (j : Fin n) : |(decodeInitialization z).2.hiddenWeight i j| ≤ H := by
    exact le_of_lt ((fullEntryEvent_decoded_remainingTrainable_bounds B A W H z hz).2.2 i j)
  calc
    |hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x -
        hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i y| ≤
        |x - y| * ∑ j, |(decodeInitialization z).2.hiddenWeight i j| :=
      abs_hiddenCoordinate_sub_le_weighted_sum_of_abs_innerFrequency_le_one
        (decodeInitialization z).1 (decodeInitialization z).2 i x y hfrequency
    _ ≤ |x - y| * ∑ _j : Fin n, H := by
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun j _ ↦ hweight j) (abs_nonneg _)
    _ = (n : ℝ) * H * |x - y| := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
      ring

/-- Taylor approximation controls each frozen hidden-coordinate chord on the
whole source interval. -/
theorem abs_outerFeatureMatrixFiberFrozenHiddenTaylorChord_sub_hiddenCoordinateChord_le_of_mem
    {n r : ℕ} (B A W H : ℝ) {z : InitializationCoordinate n r → ℝ}
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hz : z ∈ initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H)
    (i : Fin r) (M : ℕ) {x y : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1) :
    |(outerFeatureMatrixFiberFrozenHiddenTaylorPolynomial M
          (outerFeatureMatrixEnvironmentTuple n r z) i ((x + 1) / 2) -
        outerFeatureMatrixFiberFrozenHiddenTaylorPolynomial M
          (outerFeatureMatrixEnvironmentTuple n r z) i ((y + 1) / 2)) -
      (hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x -
        hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i y)| ≤
      2 * initializationFrozenHiddenTaylorUniformRemainder n M H := by
  have hxerror :=
    abs_outerFeatureMatrixFiberFrozenHiddenTaylorPolynomial_sub_hiddenCoordinate_le_of_mem
      B A W H hcenter hz i M hx
  have hyerror :=
    abs_outerFeatureMatrixFiberFrozenHiddenTaylorPolynomial_sub_hiddenCoordinate_le_of_mem
      B A W H hcenter hz i M hy
  calc
    |(outerFeatureMatrixFiberFrozenHiddenTaylorPolynomial M
          (outerFeatureMatrixEnvironmentTuple n r z) i ((x + 1) / 2) -
        outerFeatureMatrixFiberFrozenHiddenTaylorPolynomial M
          (outerFeatureMatrixEnvironmentTuple n r z) i ((y + 1) / 2)) -
      (hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x -
        hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i y)| =
        |(outerFeatureMatrixFiberFrozenHiddenTaylorPolynomial M
            (outerFeatureMatrixEnvironmentTuple n r z) i ((x + 1) / 2) -
          hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x) -
          (outerFeatureMatrixFiberFrozenHiddenTaylorPolynomial M
            (outerFeatureMatrixEnvironmentTuple n r z) i ((y + 1) / 2) -
          hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i y)| := by
        congr 1
        ring
    _ ≤ |outerFeatureMatrixFiberFrozenHiddenTaylorPolynomial M
          (outerFeatureMatrixEnvironmentTuple n r z) i ((x + 1) / 2) -
        hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x| +
        |outerFeatureMatrixFiberFrozenHiddenTaylorPolynomial M
          (outerFeatureMatrixEnvironmentTuple n r z) i ((y + 1) / 2) -
        hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i y| :=
      by simpa only [sub_zero, zero_sub, abs_neg] using
        (abs_sub_le
          (outerFeatureMatrixFiberFrozenHiddenTaylorPolynomial M
            (outerFeatureMatrixEnvironmentTuple n r z) i ((x + 1) / 2) -
            hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x)
          0
          (outerFeatureMatrixFiberFrozenHiddenTaylorPolynomial M
            (outerFeatureMatrixEnvironmentTuple n r z) i ((y + 1) / 2) -
            hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i y))
    _ ≤ initializationFrozenHiddenTaylorUniformRemainder n M H +
        initializationFrozenHiddenTaylorUniformRemainder n M H :=
      add_le_add hxerror hyerror
    _ = 2 * initializationFrozenHiddenTaylorUniformRemainder n M H := by ring

/-- On the factorial-Cauchy good event, the frozen and literal hidden chord
energies differ by the coordinatewise Taylor error times the full-entry chord
envelope. -/
theorem abs_frozenHiddenTaylorChordEnergy_sub_hiddenChordEnergy_le_of_mem
    {n r : ℕ} (B A W H : ℝ) {z : InitializationCoordinate n r → ℝ}
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hz : z ∈ initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H)
    (M : ℕ) {x y : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1) :
    |(∑ i,
        (outerFeatureMatrixFiberFrozenHiddenTaylorPolynomial M
            (outerFeatureMatrixEnvironmentTuple n r z) i ((x + 1) / 2) -
          outerFeatureMatrixFiberFrozenHiddenTaylorPolynomial M
            (outerFeatureMatrixEnvironmentTuple n r z) i ((y + 1) / 2)) ^ 2) -
      ∑ i,
        (hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x -
          hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i y) ^ 2| ≤
      (r : ℝ) * (2 * initializationFrozenHiddenTaylorUniformRemainder n M H) *
        (2 * initializationFrozenHiddenTaylorUniformRemainder n M H +
          2 * ((n : ℝ) * H * |x - y|)) := by
  have hH : 0 ≤ H := by
    have hn : 0 < (n : ℝ) + 1 := by positivity
    nlinarith
  have hdelta : 0 ≤ 2 * initializationFrozenHiddenTaylorUniformRemainder n M H := by
    unfold initializationFrozenHiddenTaylorUniformRemainder
    positivity
  have hbound : 0 ≤ (n : ℝ) * H * |x - y| := by positivity
  apply abs_sum_sq_sub_le_of_abs_sub_le_and_abs_le
    (fun i ↦ outerFeatureMatrixFiberFrozenHiddenTaylorPolynomial M
      (outerFeatureMatrixEnvironmentTuple n r z) i ((x + 1) / 2) -
      outerFeatureMatrixFiberFrozenHiddenTaylorPolynomial M
        (outerFeatureMatrixEnvironmentTuple n r z) i ((y + 1) / 2))
    (fun i ↦ hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x -
      hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i y)
    hdelta hbound
  · intro i
    exact
      abs_outerFeatureMatrixFiberFrozenHiddenTaylorChord_sub_hiddenCoordinateChord_le_of_mem
        B A W H hcenter hz i M hx hy
  · intro i
    exact fullEntryEvent_abs_decoded_hiddenCoordinate_sub_le B A W H hH z hz.1 i x y

/-- A pointwise factorial Taylor kernel comparison.  Its smallness premise is
explicit because the local exponential estimate is used only in its unit
regime. -/
theorem abs_frozenHiddenTaylorGaussianChordKernel_sub_hiddenGaussianChordKernel_le_of_mem
    {n r : ℕ} (B A W H : ℝ) {z : InitializationCoordinate n r → ℝ}
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hz : z ∈ initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H)
    (M : ℕ) {x y : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1)
    (hsmall : (outerWeightVariance r : ℝ) / 2 * (r : ℝ) *
      (2 * initializationFrozenHiddenTaylorUniformRemainder n M H) *
        (2 * initializationFrozenHiddenTaylorUniformRemainder n M H +
          2 * ((n : ℝ) * H * |x - y|)) ≤ 1) :
    |outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M
        (outerFeatureMatrixEnvironmentTuple n r z) x y -
      outerFeatureMatrixFiberGaussianChordKernel
        (outerFeatureMatrixEnvironmentTuple n r z) x y| ≤
      (outerWeightVariance r : ℝ) / 2 * (r : ℝ) *
        (2 * initializationFrozenHiddenTaylorUniformRemainder n M H) *
          (2 * initializationFrozenHiddenTaylorUniformRemainder n M H +
            2 * ((n : ℝ) * H * |x - y|)) := by
  let P : Fin r → ℝ := fun i ↦
    outerFeatureMatrixFiberFrozenHiddenTaylorPolynomial M
      (outerFeatureMatrixEnvironmentTuple n r z) i ((x + 1) / 2) -
      outerFeatureMatrixFiberFrozenHiddenTaylorPolynomial M
        (outerFeatureMatrixEnvironmentTuple n r z) i ((y + 1) / 2)
  let Q : Fin r → ℝ :=
    outerFeatureMatrixFiberHiddenCoordinateChord
      (outerFeatureMatrixEnvironmentTuple n r z) x y
  let G : ℝ := (r : ℝ) * (2 * initializationFrozenHiddenTaylorUniformRemainder n M H) *
    (2 * initializationFrozenHiddenTaylorUniformRemainder n M H +
      2 * ((n : ℝ) * H * |x - y|))
  let sigma : ℝ := outerWeightVariance r
  have henergy : |(∑ i, (P i) ^ 2) - ∑ i, (Q i) ^ 2| ≤ G := by
    dsimp only [P, Q, G]
    rw [outerFeatureMatrixFiberHiddenCoordinateChord_apply_environment]
    exact abs_frozenHiddenTaylorChordEnergy_sub_hiddenChordEnergy_le_of_mem
      B A W H hcenter hz M hx hy
  have hsigma : 0 ≤ sigma / 2 := by
    dsimp only [sigma]
    positivity
  have hscaled :
      |sigma * (∑ i, (P i) ^ 2) / 2 - sigma * (∑ i, (Q i) ^ 2) / 2| ≤
        sigma / 2 * G := by
    calc
      |sigma * (∑ i, (P i) ^ 2) / 2 - sigma * (∑ i, (Q i) ^ 2) / 2| =
          |(sigma / 2) * ((∑ i, (P i) ^ 2) - ∑ i, (Q i) ^ 2)| := by
        congr 1
        ring
      _ = sigma / 2 * |(∑ i, (P i) ^ 2) - ∑ i, (Q i) ^ 2| := by
        rw [abs_mul, abs_of_nonneg hsigma]
      _ ≤ sigma / 2 * G := mul_le_mul_of_nonneg_left henergy hsigma
  have hactual_nonneg : 0 ≤ sigma * (∑ i, (Q i) ^ 2) / 2 := by
    apply div_nonneg
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    · norm_num
  have hlocal :
      |Real.exp (-(sigma * (∑ i, (P i) ^ 2) / 2)) -
        Real.exp (-(sigma * (∑ i, (Q i) ^ 2) / 2))| ≤
        2 * |sigma * (∑ i, (P i) ^ 2) / 2 - sigma * (∑ i, (Q i) ^ 2) / 2| := by
    apply abs_exp_neg_sub_exp_neg_le_two_abs
    · exact hactual_nonneg
    · exact hscaled.trans (by
        simpa only [sigma, G, mul_assoc] using hsmall)
  have hkernel :
      |Real.exp (-(sigma * (∑ i, (P i) ^ 2) / 2)) / 2 -
        Real.exp (-(sigma * (∑ i, (Q i) ^ 2) / 2)) / 2| ≤ sigma / 2 * G := by
    calc
      |Real.exp (-(sigma * (∑ i, (P i) ^ 2) / 2)) / 2 -
          Real.exp (-(sigma * (∑ i, (Q i) ^ 2) / 2)) / 2| =
          |Real.exp (-(sigma * (∑ i, (P i) ^ 2) / 2)) -
            Real.exp (-(sigma * (∑ i, (Q i) ^ 2) / 2))| / 2 := by
        rw [← sub_div, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ (2 * |sigma * (∑ i, (P i) ^ 2) / 2 -
          sigma * (∑ i, (Q i) ^ 2) / 2|) / 2 := by
        exact div_le_div_of_nonneg_right hlocal (by norm_num)
      _ = |sigma * (∑ i, (P i) ^ 2) / 2 -
          sigma * (∑ i, (Q i) ^ 2) / 2| := by ring
      _ ≤ sigma / 2 * G := hscaled
  convert hkernel using 1
  · congr 1
    unfold outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel
      outerFeatureMatrixFiberGaussianChordKernel
    simp only [P, Q, sigma]
    congr 1 <;> congr 1 <;> congr 1 <;> congr 1
    · rw [← Finset.sum_div]
      ring
    · rw [← Finset.sum_div]
      ring
  · ring

/-- The factorial Taylor remainder gives a uniform frozen-to-literal kernel
comparison on the source square. -/
theorem abs_frozenHiddenTaylorGaussianChordKernel_sub_hiddenGaussianChordKernel_le_uniform_of_mem
    {n r : ℕ} (B A W H : ℝ) {z : InitializationCoordinate n r → ℝ}
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hz : z ∈ initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H)
    (M : ℕ)
    (hsmall : initializationFrozenHiddenTaylorGaussianChordUniformError n r M H ≤ 1) :
    ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
      |outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M
          (outerFeatureMatrixEnvironmentTuple n r z) x y -
        outerFeatureMatrixFiberGaussianChordKernel
          (outerFeatureMatrixEnvironmentTuple n r z) x y| ≤
        initializationFrozenHiddenTaylorGaussianChordUniformError n r M H := by
  intro x hx y hy
  have hH : 0 ≤ H := by
    have hn : 0 < (n : ℝ) + 1 := by positivity
    nlinarith
  have hxy : |x - y| ≤ 2 := by
    rw [abs_le]
    constructor
    · linarith [hx.1, hy.2]
    · linarith [hx.2, hy.1]
  have hpoint_small : (outerWeightVariance r : ℝ) / 2 * (r : ℝ) *
      (2 * initializationFrozenHiddenTaylorUniformRemainder n M H) *
        (2 * initializationFrozenHiddenTaylorUniformRemainder n M H +
          2 * ((n : ℝ) * H * |x - y|)) ≤ 1 := by
    calc
      (outerWeightVariance r : ℝ) / 2 * (r : ℝ) *
          (2 * initializationFrozenHiddenTaylorUniformRemainder n M H) *
            (2 * initializationFrozenHiddenTaylorUniformRemainder n M H +
              2 * ((n : ℝ) * H * |x - y|)) ≤
          initializationFrozenHiddenTaylorGaussianChordUniformError n r M H := by
        unfold initializationFrozenHiddenTaylorGaussianChordUniformError
        have hnh : 0 ≤ (n : ℝ) * H := mul_nonneg (by positivity) hH
        have hprod : (n : ℝ) * H * |x - y| ≤ (n : ℝ) * H * 2 :=
          mul_le_mul_of_nonneg_left hxy hnh
        have hinside :
            2 * initializationFrozenHiddenTaylorUniformRemainder n M H +
                2 * ((n : ℝ) * H * |x - y|) ≤
              2 * initializationFrozenHiddenTaylorUniformRemainder n M H +
                4 * (n : ℝ) * H := by
          nlinarith
        have hcoef : 0 ≤ (outerWeightVariance r : ℝ) / 2 * (r : ℝ) *
            (2 * initializationFrozenHiddenTaylorUniformRemainder n M H) := by
          rw [outerWeightVariance_coe]
          have hr : 0 ≤ (r : ℝ) := by positivity
          have hrem : 0 ≤ initializationFrozenHiddenTaylorUniformRemainder n M H := by
            unfold initializationFrozenHiddenTaylorUniformRemainder
            positivity
          positivity
        convert mul_le_mul_of_nonneg_left hinside hcoef using 1 <;> ring
      _ ≤ 1 := hsmall
  calc
    |outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M
          (outerFeatureMatrixEnvironmentTuple n r z) x y -
        outerFeatureMatrixFiberGaussianChordKernel
          (outerFeatureMatrixEnvironmentTuple n r z) x y| ≤
        (outerWeightVariance r : ℝ) / 2 * (r : ℝ) *
          (2 * initializationFrozenHiddenTaylorUniformRemainder n M H) *
            (2 * initializationFrozenHiddenTaylorUniformRemainder n M H +
              2 * ((n : ℝ) * H * |x - y|)) :=
      abs_frozenHiddenTaylorGaussianChordKernel_sub_hiddenGaussianChordKernel_le_of_mem
        B A W H hcenter hz M hx hy hpoint_small
    _ ≤ initializationFrozenHiddenTaylorGaussianChordUniformError n r M H := by
      unfold initializationFrozenHiddenTaylorGaussianChordUniformError
      have hnh : 0 ≤ (n : ℝ) * H := mul_nonneg (by positivity) hH
      have hprod : (n : ℝ) * H * |x - y| ≤ (n : ℝ) * H * 2 :=
        mul_le_mul_of_nonneg_left hxy hnh
      have hinside :
          2 * initializationFrozenHiddenTaylorUniformRemainder n M H +
              2 * ((n : ℝ) * H * |x - y|) ≤
            2 * initializationFrozenHiddenTaylorUniformRemainder n M H +
              4 * (n : ℝ) * H := by
        nlinarith
      have hcoef : 0 ≤ (outerWeightVariance r : ℝ) / 2 * (r : ℝ) *
          (2 * initializationFrozenHiddenTaylorUniformRemainder n M H) := by
        rw [outerWeightVariance_coe]
        have hr : 0 ≤ (r : ℝ) := by positivity
        have hrem : 0 ≤ initializationFrozenHiddenTaylorUniformRemainder n M H := by
          unfold initializationFrozenHiddenTaylorUniformRemainder
          positivity
        positivity
      convert mul_le_mul_of_nonneg_left hinside hcoef using 1 <;> ring

/-- Combining the factorial frozen-to-literal comparison with any available
literal-to-reference kernel comparison yields the exact uniform hypothesis of
the five-test reference bridge. -/
theorem abs_frozenHiddenTaylorGaussianChordKernel_sub_reference_le_uniform_of_mem
    {n r : ℕ} (B A W H : ℝ) {z : InitializationCoordinate n r → ℝ}
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hz : z ∈ initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H)
    (M : ℕ) {epsilon : ℝ}
    (hsmall : initializationFrozenHiddenTaylorGaussianChordUniformError n r M H ≤ 1)
    (hreference : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
      |outerFeatureMatrixFiberGaussianChordKernel
          (outerFeatureMatrixEnvironmentTuple n r z) x y -
        initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y| ≤ epsilon) :
    ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
      |outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M
          (outerFeatureMatrixEnvironmentTuple n r z) x y -
        initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y| ≤
        initializationFrozenHiddenTaylorGaussianChordUniformError n r M H + epsilon := by
  intro x hx y hy
  calc
    |outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M
          (outerFeatureMatrixEnvironmentTuple n r z) x y -
        initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y| ≤
        |outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M
            (outerFeatureMatrixEnvironmentTuple n r z) x y -
          outerFeatureMatrixFiberGaussianChordKernel
            (outerFeatureMatrixEnvironmentTuple n r z) x y| +
          |outerFeatureMatrixFiberGaussianChordKernel
            (outerFeatureMatrixEnvironmentTuple n r z) x y -
          initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y| :=
      by
        exact abs_sub_le
          (outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M
            (outerFeatureMatrixEnvironmentTuple n r z) x y)
          (outerFeatureMatrixFiberGaussianChordKernel
            (outerFeatureMatrixEnvironmentTuple n r z) x y)
          (initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y)
    _ ≤ initializationFrozenHiddenTaylorGaussianChordUniformError n r M H + epsilon := by
      exact add_le_add
        (abs_frozenHiddenTaylorGaussianChordKernel_sub_hiddenGaussianChordKernel_le_uniform_of_mem
          B A W H hcenter hz M hsmall x hx y hy)
        (hreference x hx y hy)

end

end MMNNTrain
