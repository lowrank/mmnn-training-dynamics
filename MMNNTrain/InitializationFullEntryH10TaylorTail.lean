import MMNNTrain.InitializationEntryTaylorTail
import MMNNTrain.InitializationOuterH10TaylorEnvelope

/-!
Coefficient-uniform smooth-core `H^10` Taylor bounds on the full entry event.

This is the direct bounded-interval Taylor layer only.  It replaces the
initialized coefficients in the concrete outer and response column envelopes
by the existing full-entry thresholds.  It neither identifies a Taylor
polynomial with a Legendre projection nor supplies an analytic convergence
rate.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The full-entry deterministic smooth-core Taylor envelope for one outer
source column. -/
def entryOuterFeatureH10TaylorTailEnvelope (n r : ℕ) (W H : ℝ) (M : ℕ) : ℝ :=
  √(∑ m : Fin 11,
    sourceTaylorH10DerivativeEnvelope M
      (entryOuterFeatureDerivativeEnvelope n r W H (M + 1)) m ^ 2)

/-- The full-entry deterministic smooth-core Taylor envelope for one
outer-weight cosine response column. -/
def entryOuterWeightCosineFeatureH10TaylorTailEnvelope (n r : ℕ)
    (W H : ℝ) (M : ℕ) : ℝ :=
  √(∑ m : Fin 11,
    sourceTaylorH10DerivativeEnvelope M
      (W * entryOuterFeatureDerivativeEnvelope n r W H (M + 1)) m ^ 2)

private theorem sourceTaylorH10DerivativeEnvelope_mono
    (M : ℕ) {C D : ℝ} (hCD : C ≤ D) (m : Fin 11) :
    sourceTaylorH10DerivativeEnvelope M C m ≤
      sourceTaylorH10DerivativeEnvelope M D m := by
  unfold sourceTaylorH10DerivativeEnvelope
  calc
    (1 / 2 : ℝ) ^ m.1 * C / (M - m.1).factorial =
        (1 / 2 : ℝ) ^ m.1 * (C / (M - m.1).factorial) := by ring
    _ ≤ (1 / 2 : ℝ) ^ m.1 * (D / (M - m.1).factorial) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hCD (by positivity)) (by positivity)
    _ = (1 / 2 : ℝ) ^ m.1 * D / (M - m.1).factorial := by ring

private theorem sourceTaylorH10DerivativeEnvelope_nonneg
    (M : ℕ) {C : ℝ} (hC : 0 ≤ C) (m : Fin 11) :
    0 ≤ sourceTaylorH10DerivativeEnvelope M C m := by
  unfold sourceTaylorH10DerivativeEnvelope
  positivity

private theorem fullEntryEvent_outerFeatureDerivativeEnvelope_le
    {n r : ℕ} (B A W H : ℝ) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (k : Fin n) (m : ℕ) :
    outerFeatureDerivativeEnvelope (decodeInitialization z).1
        (decodeInitialization z).2 k m ≤
      entryOuterFeatureDerivativeEnvelope n r W H m := by
  have hfixed := fullEntryEvent_decoded_fixed_mem_compactUniformFixedBlock
    B A W H z hz
  have hfrequency : ∀ j, |(decodeInitialization z).1.innerFrequency j| ≤ 1 := by
    intro j
    exact abs_le.mpr (hfixed.1 j)
  have houter := fullEntryEvent_decoded_outerWeight_bounds B A W H z hz
  have hhidden : ∀ i j, |(decodeInitialization z).2.hiddenWeight i j| ≤ H := by
    intro i j
    exact le_of_lt ((fullEntryEvent_decoded_remainingTrainable_bounds B A W H z hz).2.2 i j)
  exact outerFeatureDerivativeEnvelope_le_entryOuterFeatureDerivativeEnvelope
    (decodeInitialization z).1 (decodeInitialization z).2 hW hH hfrequency houter hhidden k m

/-- On full entry, every actual outer source column has a threshold-only
smooth-core direct-Taylor bound. -/
theorem fullEntryEvent_normalizedIntervalH10Norm_sub_outerFeature_sourceTaylorPolynomial_le
    {n r : ℕ} (B A W H : ℝ) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (k : Fin n) (M : ℕ) (hM : 10 ≤ M) :
    normalizedIntervalH10Norm
      (outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k -
        sourcePolynomialTest (sourceTaylorPolynomial
          (outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k) M))
      ((contDiff_of_contDiff_sourceTaylorRescaled
        (outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k) 10
        ((contDiff_sourceTaylorRescaled_outerFeature (M + 1)
          (decodeInitialization z).1 (decodeInitialization z).2 k).of_le
          (by exact_mod_cast hM.trans (Nat.le_succ _)))).sub
        (contDiff_sourcePolynomialTest (sourceTaylorPolynomial
          (outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k) M) 10)) ≤
      entryOuterFeatureH10TaylorTailEnvelope n r W H M := by
  calc
    normalizedIntervalH10Norm
        (outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k -
          sourcePolynomialTest (sourceTaylorPolynomial
            (outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k) M))
        ((contDiff_of_contDiff_sourceTaylorRescaled
          (outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k) 10
          ((contDiff_sourceTaylorRescaled_outerFeature (M + 1)
            (decodeInitialization z).1 (decodeInitialization z).2 k).of_le
            (by exact_mod_cast hM.trans (Nat.le_succ _)))).sub
          (contDiff_sourcePolynomialTest (sourceTaylorPolynomial
            (outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k) M) 10)) ≤
        √(∑ m : Fin 11,
          sourceTaylorH10DerivativeEnvelope M
            (outerFeatureDerivativeEnvelope (decodeInitialization z).1
              (decodeInitialization z).2 k (M + 1)) m ^ 2) :=
      normalizedIntervalH10Norm_sub_outerFeature_sourceTaylorPolynomial_le
        (decodeInitialization z).1 (decodeInitialization z).2 k M hM
    _ ≤ entryOuterFeatureH10TaylorTailEnvelope n r W H M := by
      unfold entryOuterFeatureH10TaylorTailEnvelope
      apply Real.sqrt_le_sqrt
      apply Finset.sum_le_sum
      intro m _
      exact (sq_le_sq₀
        (sourceTaylorH10DerivativeEnvelope_nonneg M
          (outerFeatureDerivativeEnvelope_nonneg (decodeInitialization z).1
            (decodeInitialization z).2 k (M + 1)) m)
        (sourceTaylorH10DerivativeEnvelope_nonneg M
          (entryOuterFeatureDerivativeEnvelope_nonneg n r hW hH (M + 1)) m)).mpr
        (sourceTaylorH10DerivativeEnvelope_mono M
          (fullEntryEvent_outerFeatureDerivativeEnvelope_le B A W H hW hH z hz k (M + 1)) m)

/-- On full entry, every actual outer-weight cosine response column has a
threshold-only smooth-core direct-Taylor bound. -/
theorem fullEntryEvent_normalizedIntervalH10Norm_sub_outerWeightCosineFeature_sourceTaylorPolynomial_le
    {n r : ℕ} (B A W H : ℝ) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (k : Fin n) (i : Fin r) (M : ℕ) (hM : 10 ≤ M) :
    normalizedIntervalH10Norm
      (outerWeightCosineFeature (decodeInitialization z).1 (decodeInitialization z).2 k i -
        sourcePolynomialTest (sourceTaylorPolynomial
          (outerWeightCosineFeature (decodeInitialization z).1
            (decodeInitialization z).2 k i) M))
      ((contDiff_of_contDiff_sourceTaylorRescaled
        (outerWeightCosineFeature (decodeInitialization z).1 (decodeInitialization z).2 k i) 10
        ((contDiff_sourceTaylorRescaled_outerWeightCosineFeature (M + 1)
          (decodeInitialization z).1 (decodeInitialization z).2 k i).of_le
          (by exact_mod_cast hM.trans (Nat.le_succ _)))).sub
        (contDiff_sourcePolynomialTest (sourceTaylorPolynomial
          (outerWeightCosineFeature (decodeInitialization z).1
            (decodeInitialization z).2 k i) M) 10)) ≤
      entryOuterWeightCosineFeatureH10TaylorTailEnvelope n r W H M := by
  have hresponse :
      outerWeightCosineDerivativeEnvelope (decodeInitialization z).1
          (decodeInitialization z).2 k i (M + 1) ≤
        W * entryOuterFeatureDerivativeEnvelope n r W H (M + 1) := by
    unfold outerWeightCosineDerivativeEnvelope
    calc
      |(decodeInitialization z).1.outerWeight k i| *
          outerFeatureDerivativeEnvelope (decodeInitialization z).1
            (decodeInitialization z).2 k (M + 1) ≤
          W * outerFeatureDerivativeEnvelope (decodeInitialization z).1
            (decodeInitialization z).2 k (M + 1) :=
        mul_le_mul_of_nonneg_right
          (fullEntryEvent_decoded_outerWeight_bounds B A W H z hz k i)
          (outerFeatureDerivativeEnvelope_nonneg (decodeInitialization z).1
            (decodeInitialization z).2 k (M + 1))
      _ ≤ W * entryOuterFeatureDerivativeEnvelope n r W H (M + 1) :=
        mul_le_mul_of_nonneg_left
          (fullEntryEvent_outerFeatureDerivativeEnvelope_le B A W H hW hH z hz k (M + 1)) hW
  calc
    normalizedIntervalH10Norm
        (outerWeightCosineFeature (decodeInitialization z).1 (decodeInitialization z).2 k i -
          sourcePolynomialTest (sourceTaylorPolynomial
            (outerWeightCosineFeature (decodeInitialization z).1
              (decodeInitialization z).2 k i) M))
        ((contDiff_of_contDiff_sourceTaylorRescaled
          (outerWeightCosineFeature (decodeInitialization z).1 (decodeInitialization z).2 k i) 10
          ((contDiff_sourceTaylorRescaled_outerWeightCosineFeature (M + 1)
            (decodeInitialization z).1 (decodeInitialization z).2 k i).of_le
            (by exact_mod_cast hM.trans (Nat.le_succ _)))).sub
          (contDiff_sourcePolynomialTest (sourceTaylorPolynomial
            (outerWeightCosineFeature (decodeInitialization z).1
              (decodeInitialization z).2 k i) M) 10)) ≤
        √(∑ m : Fin 11,
          sourceTaylorH10DerivativeEnvelope M
            (outerWeightCosineDerivativeEnvelope (decodeInitialization z).1
              (decodeInitialization z).2 k i (M + 1)) m ^ 2) :=
      normalizedIntervalH10Norm_sub_outerWeightCosineFeature_sourceTaylorPolynomial_le
        (decodeInitialization z).1 (decodeInitialization z).2 k i M hM
    _ ≤ entryOuterWeightCosineFeatureH10TaylorTailEnvelope n r W H M := by
      unfold entryOuterWeightCosineFeatureH10TaylorTailEnvelope
      apply Real.sqrt_le_sqrt
      apply Finset.sum_le_sum
      intro m _
      exact (sq_le_sq₀
        (sourceTaylorH10DerivativeEnvelope_nonneg M
          (outerWeightCosineDerivativeEnvelope_nonneg (decodeInitialization z).1
            (decodeInitialization z).2 k i (M + 1)) m)
        (sourceTaylorH10DerivativeEnvelope_nonneg M
          (mul_nonneg hW
            (entryOuterFeatureDerivativeEnvelope_nonneg n r hW hH (M + 1))) m)).mpr
        (sourceTaylorH10DerivativeEnvelope_mono M hresponse m)

end

end MMNNTrain
