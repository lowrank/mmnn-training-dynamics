import MMNNTrain.Initialization.ProbabilityBounds.InitializationOuterH10TaylorEnvelope
import MMNNTrain.Initialization.Compression.Taylor.InitializationDirectTaylorCompression
import MMNNTrain.Initialization.Covariance.InitializationSourceGramMeasurability

/-!
Finite smooth-core `H^10` assembly for the direct source Taylor candidate.

This module records only the deterministic column geometry.  It neither
identifies the Taylor candidate with a Legendre projection nor asserts an
analytic-rate or probability estimate.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- Scaling a smooth function scales its finite bounded-interval `H^10` jet. -/
theorem normalizedIntervalH10JetOfContDiff_const_mul
    (c : ℝ) (f : ℝ → ℝ) (hf : ContDiff ℝ 10 f) :
    normalizedIntervalH10JetOfContDiff (fun x => c * f x)
      (contDiff_const.mul hf) =
      c • normalizedIntervalH10JetOfContDiff f hf := by
  apply PiLp.ext
  intro m
  change normalizedIntervalIteratedDerivL2 (fun x => c * f x)
      (contDiff_const.mul hf) m =
    c • normalizedIntervalIteratedDerivL2 f hf m
  apply Lp.ext
  unfold normalizedIntervalIteratedDerivL2
  filter_upwards [
    (normalizedInterval_iteratedDeriv_memLpTwo (fun x => c * f x)
      (contDiff_const.mul hf) m).coeFn_toLp,
    (normalizedInterval_iteratedDeriv_memLpTwo f hf m).coeFn_toLp,
    Lp.coeFn_smul c
      ((normalizedInterval_iteratedDeriv_memLpTwo f hf m).toLp
        (iteratedDeriv m f))] with x hleft hright hsmul
  rw [hleft]
  have hmf : ContDiffAt ℝ m.1 f x :=
    (hf.of_le (by exact_mod_cast (Nat.le_of_lt_succ m.2))).contDiffAt
  calc
    iteratedDeriv m.1 (fun x => c * f x) x =
        c * iteratedDeriv m.1 f x :=
      iteratedDeriv_const_mul c hmf
    _ = c * ((↑((normalizedInterval_iteratedDeriv_memLpTwo f hf m).toLp
        (iteratedDeriv m f)) : ℝ → ℝ) x) := by rw [hright]
    _ = ((c • (↑((normalizedInterval_iteratedDeriv_memLpTwo f hf m).toLp
        (iteratedDeriv m f)) : ℝ → ℝ)) x) := by
      simp only [Pi.smul_apply, smul_eq_mul]
    _ = ((↑(c • (normalizedInterval_iteratedDeriv_memLpTwo f hf m).toLp
        (iteratedDeriv m f)) : ℝ → ℝ) x) := hsmul.symm

/-- Scaling a smooth function scales the smooth-core bounded-interval
`H^10` norm by the absolute value of the scalar. -/
theorem normalizedIntervalH10Norm_const_mul
    (c : ℝ) (f : ℝ → ℝ) (hf : ContDiff ℝ 10 f) :
    normalizedIntervalH10Norm (fun x => c * f x) (contDiff_const.mul hf) =
      |c| * normalizedIntervalH10Norm f hf := by
  unfold normalizedIntervalH10Norm
  rw [normalizedIntervalH10JetOfContDiff_const_mul, norm_smul, Real.norm_eq_abs]

/-- The direct degree-`M` Taylor remainder of one actual output or response
source column.  `none` denotes the output component. -/
def initialAmplitudeDirectTaylorRemainderFunction {n r : ℕ}
    (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (q : Option (Fin r)) (k : Fin n) (M : ℕ) : ℝ → ℝ :=
  match q with
  | none => outerFeature fixed trainable k -
      sourcePolynomialTest (sourceTaylorPolynomial (outerFeature fixed trainable k) M)
  | some i => outerWeightCosineFeature fixed trainable k i -
      sourcePolynomialTest
        (sourceTaylorPolynomial (outerWeightCosineFeature fixed trainable k i) M)

/-- The concrete smoothness witness needed for the bounded-interval `H^10`
jet of one direct Taylor remainder. -/
theorem initialAmplitudeDirectTaylorRemainderContDiff {n r : ℕ}
    (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (q : Option (Fin r)) (k : Fin n) (M : ℕ) (hM : 10 ≤ M) :
    ContDiff ℝ 10
      (initialAmplitudeDirectTaylorRemainderFunction fixed trainable q k M) := by
  cases q with
  | none =>
      exact (contDiff_of_contDiff_sourceTaylorRescaled (outerFeature fixed trainable k) 10
        ((contDiff_sourceTaylorRescaled_outerFeature (M + 1) fixed trainable k).of_le
          (by exact_mod_cast hM.trans (Nat.le_succ _)))).sub
        (contDiff_sourcePolynomialTest
          (sourceTaylorPolynomial (outerFeature fixed trainable k) M) 10)
  | some i =>
      exact (contDiff_of_contDiff_sourceTaylorRescaled
        (outerWeightCosineFeature fixed trainable k i) 10
        ((contDiff_sourceTaylorRescaled_outerWeightCosineFeature (M + 1)
          fixed trainable k i).of_le
          (by exact_mod_cast hM.trans (Nat.le_succ _)))).sub
        (contDiff_sourcePolynomialTest
          (sourceTaylorPolynomial (outerWeightCosineFeature fixed trainable k i) M) 10)

/-- The smooth-core `H^10` jet of one direct Taylor source-column remainder. -/
def initialAmplitudeDirectTaylorRemainderH10Jet {n r : ℕ}
    (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (q : Option (Fin r)) (k : Fin n) (M : ℕ) (hM : 10 ≤ M) :
    NormalizedIntervalH10Jet :=
  normalizedIntervalH10JetOfContDiff
    (initialAmplitudeDirectTaylorRemainderFunction fixed trainable q k M)
    (initialAmplitudeDirectTaylorRemainderContDiff fixed trainable q k M hM)

/-- The explicit scalar `H^10` envelope for one actual direct-Taylor source
column. -/
def initialAmplitudeDirectTaylorRemainderH10Envelope {n r : ℕ}
    (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (q : Option (Fin r)) (k : Fin n) (M : ℕ) : ℝ :=
  match q with
  | none => √(∑ m : Fin 11,
      sourceTaylorH10DerivativeEnvelope M
        (outerFeatureDerivativeEnvelope fixed trainable k (M + 1)) m ^ 2)
  | some i => √(∑ m : Fin 11,
      sourceTaylorH10DerivativeEnvelope M
        (outerWeightCosineDerivativeEnvelope fixed trainable k i (M + 1)) m ^ 2)

/-- Each actual output/response direct-Taylor source-column jet is bounded by
its explicit smooth-core envelope. -/
theorem norm_initialAmplitudeDirectTaylorRemainderH10Jet_le {n r : ℕ}
    (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (q : Option (Fin r)) (k : Fin n) (M : ℕ) (hM : 10 ≤ M) :
    ‖initialAmplitudeDirectTaylorRemainderH10Jet fixed trainable q k M hM‖ ≤
      initialAmplitudeDirectTaylorRemainderH10Envelope fixed trainable q k M := by
  cases q with
  | none =>
      exact normalizedIntervalH10Norm_sub_outerFeature_sourceTaylorPolynomial_le
        fixed trainable k M hM
  | some i =>
      exact normalizedIntervalH10Norm_sub_outerWeightCosineFeature_sourceTaylorPolynomial_le
        fixed trainable k i M hM

private theorem initialAmplitudeDirectTaylorRemainderH10Envelope_nonneg {n r : ℕ}
    (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (q : Option (Fin r)) (k : Fin n) (M : ℕ) :
    0 ≤ initialAmplitudeDirectTaylorRemainderH10Envelope fixed trainable q k M := by
  cases q <;> exact Real.sqrt_nonneg _

/-- The finite Hilbert--Schmidt quantity of the complete direct-Taylor
output/response column family before standardized source scaling. -/
def initialAmplitudeDirectTaylorRemainderH10JetHSNorm {n r : ℕ}
    (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (M : ℕ) (hM : 10 ≤ M) : ℝ :=
  √(∑ qk : Option (Fin r) × Fin n,
    ‖initialAmplitudeDirectTaylorRemainderH10Jet fixed trainable qk.1 qk.2 M hM‖ ^ 2)

/-- The finite sum of explicit output/response column envelopes which bounds
the preceding Hilbert--Schmidt quantity. -/
def initialAmplitudeDirectTaylorRemainderH10EnvelopeHSNorm {n r : ℕ}
    (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (M : ℕ) : ℝ :=
  √(∑ qk : Option (Fin r) × Fin n,
    initialAmplitudeDirectTaylorRemainderH10Envelope fixed trainable qk.1 qk.2 M ^ 2)

/-- The deterministic Hilbert--Schmidt assembly of all direct-Taylor source
columns.  No stochastic event, projection identity, or analytic rate enters
this finite sum. -/
theorem initialAmplitudeDirectTaylorRemainderH10JetHSNorm_le {n r : ℕ}
    (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (M : ℕ) (hM : 10 ≤ M) :
    initialAmplitudeDirectTaylorRemainderH10JetHSNorm fixed trainable M hM ≤
      initialAmplitudeDirectTaylorRemainderH10EnvelopeHSNorm fixed trainable M := by
  unfold initialAmplitudeDirectTaylorRemainderH10JetHSNorm
    initialAmplitudeDirectTaylorRemainderH10EnvelopeHSNorm
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro qk _
  exact (sq_le_sq₀ (norm_nonneg _)
    (initialAmplitudeDirectTaylorRemainderH10Envelope_nonneg
      fixed trainable qk.1 qk.2 M)).mpr
    (norm_initialAmplitudeDirectTaylorRemainderH10Jet_le
      fixed trainable qk.1 qk.2 M hM)

/-- The same direct-Taylor remainder in the standardized source coordinates:
each column carries the manuscript's `n⁻¹ᐟ²` factor. -/
def sourceInitialAmplitudeDirectTaylorRemainderFunction {n r : ℕ}
    (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (q : Option (Fin r)) (k : Fin n) (M : ℕ) : ℝ → ℝ :=
  fun x => (Real.sqrt (n : ℝ))⁻¹ *
    initialAmplitudeDirectTaylorRemainderFunction fixed trainable q k M x

/-- The standardized source-coordinate Taylor remainder is smooth on the
bounded-interval `H^10` core. -/
theorem sourceInitialAmplitudeDirectTaylorRemainderContDiff {n r : ℕ}
    (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (q : Option (Fin r)) (k : Fin n) (M : ℕ) (hM : 10 ≤ M) :
    ContDiff ℝ 10
      (sourceInitialAmplitudeDirectTaylorRemainderFunction fixed trainable q k M) :=
  contDiff_const.mul
    (initialAmplitudeDirectTaylorRemainderContDiff fixed trainable q k M hM)

/-- The smooth-core jet of one standardized source-coordinate direct-Taylor
remainder. -/
def sourceInitialAmplitudeDirectTaylorRemainderH10Jet {n r : ℕ}
    (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (q : Option (Fin r)) (k : Fin n) (M : ℕ) (hM : 10 ≤ M) :
    NormalizedIntervalH10Jet :=
  normalizedIntervalH10JetOfContDiff
    (sourceInitialAmplitudeDirectTaylorRemainderFunction fixed trainable q k M)
    (sourceInitialAmplitudeDirectTaylorRemainderContDiff fixed trainable q k M hM)

/-- The correctly standardized envelope for one source-coordinate column. -/
def sourceInitialAmplitudeDirectTaylorRemainderH10Envelope {n r : ℕ}
    (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (q : Option (Fin r)) (k : Fin n) (M : ℕ) : ℝ :=
  |(Real.sqrt (n : ℝ))⁻¹| *
    initialAmplitudeDirectTaylorRemainderH10Envelope fixed trainable q k M

/-- Every standardized source-coordinate column obeys its direct-Taylor
`H^10` envelope, retaining the exact `n⁻¹ᐟ²` normalization. -/
theorem norm_sourceInitialAmplitudeDirectTaylorRemainderH10Jet_le {n r : ℕ}
    (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (q : Option (Fin r)) (k : Fin n) (M : ℕ) (hM : 10 ≤ M) :
    ‖sourceInitialAmplitudeDirectTaylorRemainderH10Jet fixed trainable q k M hM‖ ≤
      sourceInitialAmplitudeDirectTaylorRemainderH10Envelope fixed trainable q k M := by
  change normalizedIntervalH10Norm
      (fun x => (Real.sqrt (n : ℝ))⁻¹ *
        initialAmplitudeDirectTaylorRemainderFunction fixed trainable q k M x)
      (sourceInitialAmplitudeDirectTaylorRemainderContDiff
        fixed trainable q k M hM) ≤ _
  rw [normalizedIntervalH10Norm_const_mul
    (Real.sqrt (n : ℝ))⁻¹
    (initialAmplitudeDirectTaylorRemainderFunction fixed trainable q k M)
    (initialAmplitudeDirectTaylorRemainderContDiff fixed trainable q k M hM)]
  exact mul_le_mul_of_nonneg_left
    (norm_initialAmplitudeDirectTaylorRemainderH10Jet_le fixed trainable q k M hM)
    (abs_nonneg _)

/-- The finite Hilbert--Schmidt quantity of all standardized direct-Taylor
source-coordinate remainder jets. -/
def sourceInitialAmplitudeDirectTaylorRemainderH10JetHSNorm {n r : ℕ}
    (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (M : ℕ) (hM : 10 ≤ M) : ℝ :=
  √(∑ qk : Option (Fin r) × Fin n,
    ‖sourceInitialAmplitudeDirectTaylorRemainderH10Jet
      fixed trainable qk.1 qk.2 M hM‖ ^ 2)

/-- The explicit standardized finite-column envelope sum. -/
def sourceInitialAmplitudeDirectTaylorRemainderH10EnvelopeHSNorm {n r : ℕ}
    (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (M : ℕ) : ℝ :=
  √(∑ qk : Option (Fin r) × Fin n,
    sourceInitialAmplitudeDirectTaylorRemainderH10Envelope
      fixed trainable qk.1 qk.2 M ^ 2)

/-- Deterministic standardized source-column Hilbert--Schmidt assembly. -/
theorem sourceInitialAmplitudeDirectTaylorRemainderH10JetHSNorm_le {n r : ℕ}
    (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (M : ℕ) (hM : 10 ≤ M) :
    sourceInitialAmplitudeDirectTaylorRemainderH10JetHSNorm fixed trainable M hM ≤
      sourceInitialAmplitudeDirectTaylorRemainderH10EnvelopeHSNorm fixed trainable M := by
  unfold sourceInitialAmplitudeDirectTaylorRemainderH10JetHSNorm
    sourceInitialAmplitudeDirectTaylorRemainderH10EnvelopeHSNorm
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro qk _
  have henv : 0 ≤ sourceInitialAmplitudeDirectTaylorRemainderH10Envelope
      fixed trainable qk.1 qk.2 M := by
    unfold sourceInitialAmplitudeDirectTaylorRemainderH10Envelope
    exact mul_nonneg (abs_nonneg _)
      (initialAmplitudeDirectTaylorRemainderH10Envelope_nonneg
        fixed trainable qk.1 qk.2 M)
  exact (sq_le_sq₀ (norm_nonneg _) henv).mpr
    (norm_sourceInitialAmplitudeDirectTaylorRemainderH10Jet_le
      fixed trainable qk.1 qk.2 M hM)

end

end MMNNTrain
