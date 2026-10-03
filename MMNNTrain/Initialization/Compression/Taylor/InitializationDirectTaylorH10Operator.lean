import MMNNTrain.Initialization.Compression.Taylor.InitializationDirectTaylorRemainderL2Bridge
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationAmplitudeEuclideanDomain

/-!
The direct-Taylor finite-rank operator in the smooth-core `H^10` geometry.

The original spectral split was built from the `L²` Legendre projection and
therefore needs an inverse polynomial inequality to recover pointwise
regularity.  This file prepares the economical alternative: perform the
finite singular split for the direct Taylor operator in its native `H^10`
jet Hilbert space.  The direct remainder already has a quantitative
Hilbert--Schmidt bound in this same geometry.

Only the operator identities are proved here.  The measurable spectral cutoff
and its conditional Gaussian tail must still be rebuilt for this `H^10`
operator before it can replace the current `L²` split in the first-kick
argument.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The output/hidden-response smooth-core jet field, with the same finite
Hilbert direct-sum geometry as the existing source `L²` field. -/
abbrev InitialAmplitudeH10JetHilbertField (r : ℕ) :=
  PiLp 2 (fun _ : Option (Fin r) => NormalizedIntervalH10Jet)

/-- The standardized direct Taylor polynomial in one source component and
one amplitude column. -/
def sourceInitialAmplitudeDirectTaylorColumnFunction {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (q : Option (Fin r)) (k : Fin n) (M : ℕ) :
    ℝ → ℝ :=
  fun x => (Real.sqrt (n : ℝ))⁻¹ *
    sourcePolynomialTest (initialAmplitudeDirectTaylorColumnPolynomial e q k M) x

/-- A standardized direct Taylor column is smooth through the ten derivative
orders used by the auxiliary Sobolev norm. -/
theorem sourceInitialAmplitudeDirectTaylorColumnContDiff {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (q : Option (Fin r)) (k : Fin n) (M : ℕ) :
    ContDiff ℝ 10 (sourceInitialAmplitudeDirectTaylorColumnFunction e q k M) :=
  contDiff_const.mul
    (contDiff_sourcePolynomialTest (initialAmplitudeDirectTaylorColumnPolynomial e q k M) 10)

/-- The smooth-core jet of one standardized direct Taylor source column. -/
def sourceInitialAmplitudeDirectTaylorColumnH10Jet {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (q : Option (Fin r)) (k : Fin n) (M : ℕ) :
    NormalizedIntervalH10Jet :=
  normalizedIntervalH10JetOfContDiff
    (sourceInitialAmplitudeDirectTaylorColumnFunction e q k M)
    (sourceInitialAmplitudeDirectTaylorColumnContDiff e q k M)

/-- Assemble one direct Taylor column across output and response components. -/
def sourceInitialAmplitudeDirectTaylorH10JetFieldColumn {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (k : Fin n) :
    InitialAmplitudeH10JetHilbertField r :=
  WithLp.toLp 2 (fun q => sourceInitialAmplitudeDirectTaylorColumnH10Jet e q k M)

/-- The direct Taylor source operator with codomain the finite smooth-core
jet field.  Its finite-rank factorization will later supply the high/low
Gaussian split directly in `H^10`. -/
def sourceInitialAmplitudeDirectTaylorH10JetLinearMap {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    (Fin n → ℝ) →ₗ[ℝ] InitialAmplitudeH10JetHilbertField r where
  toFun ξ := ∑ k, ξ k • sourceInitialAmplitudeDirectTaylorH10JetFieldColumn e M k
  map_add' ξ ζ := by
    apply PiLp.ext
    intro q
    change (∑ k, (ξ + ζ) k • sourceInitialAmplitudeDirectTaylorH10JetFieldColumn e M k) q =
      ((∑ k, ξ k • sourceInitialAmplitudeDirectTaylorH10JetFieldColumn e M k) +
        ∑ k, ζ k • sourceInitialAmplitudeDirectTaylorH10JetFieldColumn e M k) q
    simp only [Pi.add_apply, PiLp.add_apply, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c ξ := by
    apply PiLp.ext
    intro q
    change (∑ k, (c • ξ) k • sourceInitialAmplitudeDirectTaylorH10JetFieldColumn e M k) q =
      (c • ∑ k, ξ k • sourceInitialAmplitudeDirectTaylorH10JetFieldColumn e M k) q
    simp only [Pi.smul_apply, smul_eq_mul, smul_smul, Finset.smul_sum]

/-- The direct Taylor operator is the literal finite sum of its standardized
smooth source columns. -/
theorem sourceInitialAmplitudeDirectTaylorH10JetLinearMap_apply {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (ξ : Fin n → ℝ) :
    sourceInitialAmplitudeDirectTaylorH10JetLinearMap e M ξ =
      ∑ k, ξ k • sourceInitialAmplitudeDirectTaylorH10JetFieldColumn e M k :=
  rfl

/-- The zeroth jet coordinate of a direct Taylor column is exactly the
existing standardized normalized-`L²` Taylor polynomial representative. -/
theorem sourceInitialAmplitudeDirectTaylorColumnH10Jet_apply_zero {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (q : Option (Fin r)) (k : Fin n) (M : ℕ) :
    sourceInitialAmplitudeDirectTaylorColumnH10Jet e q k M 0 =
      (Real.sqrt (n : ℝ))⁻¹ •
        sourcePolynomialTestL2 (initialAmplitudeDirectTaylorColumnPolynomial e q k M) := by
  apply Lp.ext
  unfold sourceInitialAmplitudeDirectTaylorColumnH10Jet
    normalizedIntervalH10JetOfContDiff normalizedIntervalIteratedDerivL2
  filter_upwards [
    (normalizedInterval_iteratedDeriv_memLpTwo
      (sourceInitialAmplitudeDirectTaylorColumnFunction e q k M)
      (sourceInitialAmplitudeDirectTaylorColumnContDiff e q k M) 0).coeFn_toLp,
    sourcePolynomialTestL2_coeFn_ae (initialAmplitudeDirectTaylorColumnPolynomial e q k M),
    Lp.coeFn_smul (Real.sqrt (n : ℝ))⁻¹
      (sourcePolynomialTestL2 (initialAmplitudeDirectTaylorColumnPolynomial e q k M))] with
      x hjet hpoly hsmul
  rw [hjet, hsmul]
  simp only [Pi.smul_apply]
  rw [hpoly]
  change (Real.sqrt (n : ℝ))⁻¹ *
    sourcePolynomialTest (initialAmplitudeDirectTaylorColumnPolynomial e q k M) x = _
  rfl

/-- The standardized smooth-core remainder jet of one source column, named
with the frozen environment first so it can be assembled into a linear map. -/
def sourceInitialAmplitudeDirectTaylorRemainderH10JetColumn {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (q : Option (Fin r)) (k : Fin n)
    (M : ℕ) (hM : 10 ≤ M) : NormalizedIntervalH10Jet :=
  sourceInitialAmplitudeDirectTaylorRemainderH10Jet
    (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
    (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 q k M hM

/-- Assemble one direct Taylor remainder column across all source components. -/
def sourceInitialAmplitudeDirectTaylorRemainderH10JetFieldColumn {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (hM : 10 ≤ M) (k : Fin n) :
    InitialAmplitudeH10JetHilbertField r :=
  WithLp.toLp 2 (fun q =>
    sourceInitialAmplitudeDirectTaylorRemainderH10JetColumn e q k M hM)

/-- The actual-minus-direct-Taylor error as a linear map into the smooth-core
jet field. -/
def sourceInitialAmplitudeDirectTaylorRemainderH10JetLinearMap {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (hM : 10 ≤ M) :
    (Fin n → ℝ) →ₗ[ℝ] InitialAmplitudeH10JetHilbertField r where
  toFun ξ := ∑ k, ξ k • sourceInitialAmplitudeDirectTaylorRemainderH10JetFieldColumn e M hM k
  map_add' ξ ζ := by
    apply PiLp.ext
    intro q
    change (∑ k, (ξ + ζ) k •
      sourceInitialAmplitudeDirectTaylorRemainderH10JetFieldColumn e M hM k) q =
      ((∑ k, ξ k • sourceInitialAmplitudeDirectTaylorRemainderH10JetFieldColumn e M hM k) +
        ∑ k, ζ k • sourceInitialAmplitudeDirectTaylorRemainderH10JetFieldColumn e M hM k) q
    simp only [Pi.add_apply, PiLp.add_apply, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c ξ := by
    apply PiLp.ext
    intro q
    change (∑ k, (c • ξ) k •
      sourceInitialAmplitudeDirectTaylorRemainderH10JetFieldColumn e M hM k) q =
      (c • ∑ k, ξ k • sourceInitialAmplitudeDirectTaylorRemainderH10JetFieldColumn e M hM k) q
    simp only [Pi.smul_apply, smul_eq_mul, smul_smul, Finset.smul_sum]

/-- The smooth-core direct-Taylor remainder operator is the exact finite sum
of the standardized remainder columns. -/
theorem sourceInitialAmplitudeDirectTaylorRemainderH10JetLinearMap_apply {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (hM : 10 ≤ M) (ξ : Fin n → ℝ) :
    sourceInitialAmplitudeDirectTaylorRemainderH10JetLinearMap e M hM ξ =
      ∑ k, ξ k • sourceInitialAmplitudeDirectTaylorRemainderH10JetFieldColumn e M hM k :=
  rfl

/-- The zeroth jet coordinate of a standardized remainder column is the
literal standardized `L²` remainder column. -/
theorem sourceInitialAmplitudeDirectTaylorRemainderH10JetColumn_apply_zero {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (q : Option (Fin r)) (k : Fin n)
    (M : ℕ) (hM : 10 ≤ M) :
    sourceInitialAmplitudeDirectTaylorRemainderH10JetColumn e q k M hM 0 =
      (Real.sqrt (n : ℝ))⁻¹ • initialAmplitudeDirectTaylorRemainderL2 e q k M := by
  apply Lp.ext
  unfold sourceInitialAmplitudeDirectTaylorRemainderH10JetColumn
    sourceInitialAmplitudeDirectTaylorRemainderH10Jet
    normalizedIntervalH10JetOfContDiff normalizedIntervalIteratedDerivL2
  filter_upwards [
    (normalizedInterval_iteratedDeriv_memLpTwo
      (sourceInitialAmplitudeDirectTaylorRemainderFunction
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 q k M)
      (sourceInitialAmplitudeDirectTaylorRemainderContDiff
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 q k M hM) 0).coeFn_toLp,
    initialAmplitudeDirectTaylorRemainderL2_coeFn_ae e q k M,
    Lp.coeFn_smul (Real.sqrt (n : ℝ))⁻¹ (initialAmplitudeDirectTaylorRemainderL2 e q k M)] with
      x hjet hrem hsmul
  rw [hjet, hsmul]
  simp only [Pi.smul_apply]
  rw [hrem]
  change (Real.sqrt (n : ℝ))⁻¹ *
    initialAmplitudeDirectTaylorRemainderFunction
      (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
      (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 q k M x = _
  rfl

/-- The source direct-Taylor remainder's Hilbert--Schmidt quantity can be
read as the squared norms of the actual `H^10` operator columns. -/
def sourceInitialAmplitudeDirectTaylorRemainderH10JetOperatorHSNorm {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (hM : 10 ≤ M) : ℝ :=
  √(∑ k, ‖sourceInitialAmplitudeDirectTaylorRemainderH10JetFieldColumn e M hM k‖ ^ 2)

/-- One assembled remainder field column has squared norm equal to the sum
of its output and response jet-coordinate squared norms. -/
theorem sq_norm_sourceInitialAmplitudeDirectTaylorRemainderH10JetFieldColumn {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (hM : 10 ≤ M) (k : Fin n) :
    ‖sourceInitialAmplitudeDirectTaylorRemainderH10JetFieldColumn e M hM k‖ ^ 2 =
      ∑ q, ‖sourceInitialAmplitudeDirectTaylorRemainderH10JetColumn e q k M hM‖ ^ 2 := by
  unfold sourceInitialAmplitudeDirectTaylorRemainderH10JetFieldColumn
  simp only [PiLp.norm_sq_eq_of_L2]

/-- The existing direct-Taylor remainder Hilbert--Schmidt tail is exactly
the Hilbert--Schmidt norm of the newly assembled `H^10` operator. -/
theorem sourceInitialAmplitudeDirectTaylorRemainderH10JetOperatorHSNorm_eq {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (hM : 10 ≤ M) :
    sourceInitialAmplitudeDirectTaylorRemainderH10JetOperatorHSNorm e M hM =
      sourceInitialAmplitudeDirectTaylorRemainderH10JetHSNorm
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 M hM := by
  unfold sourceInitialAmplitudeDirectTaylorRemainderH10JetOperatorHSNorm
    sourceInitialAmplitudeDirectTaylorRemainderH10JetHSNorm
  congr 1
  calc
    (∑ k, ‖sourceInitialAmplitudeDirectTaylorRemainderH10JetFieldColumn e M hM k‖ ^ 2) =
        ∑ k, ∑ q,
          ‖sourceInitialAmplitudeDirectTaylorRemainderH10JetColumn e q k M hM‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro k _
      exact sq_norm_sourceInitialAmplitudeDirectTaylorRemainderH10JetFieldColumn e M hM k
    _ = ∑ q, ∑ k,
        ‖sourceInitialAmplitudeDirectTaylorRemainderH10JetColumn e q k M hM‖ ^ 2 :=
      Finset.sum_comm
    _ = ∑ qk : Option (Fin r) × Fin n,
        ‖sourceInitialAmplitudeDirectTaylorRemainderH10JetColumn e qk.1 qk.2 M hM‖ ^ 2 := by
      simp only [Fintype.sum_prod_type]

/-- At derivative order zero, the newly assembled `H^10` remainder operator
is exactly the literal source-minus-direct-Taylor `L²` field operator. -/
theorem sourceInitialAmplitudeDirectTaylorRemainderH10JetLinearMap_apply_zero {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (hM : 10 ≤ M) (ξ : Fin n → ℝ)
    (q : Option (Fin r)) :
    (sourceInitialAmplitudeDirectTaylorRemainderH10JetLinearMap e M hM ξ q) 0 =
      (sourceInitialAmplitudeL2HilbertContinuousLinearMap e ξ -
        (sourceInitialAmplitudeDirectTaylorL2HilbertCompression e M ξ :
          InitialAmplitudeL2HilbertField r)) q := by
  rw [sourceInitialAmplitudeDirectTaylorRemainderH10JetLinearMap_apply,
    sourceInitialAmplitudeL2Hilbert_sub_directTaylorCompression_apply e M ξ q]
  have hsum :
      ((WithLp.ofLp (∑ k,
        ξ k • sourceInitialAmplitudeDirectTaylorRemainderH10JetFieldColumn e M hM k)) q).ofLp 0 =
      (∑ k, ξ k • sourceInitialAmplitudeDirectTaylorRemainderH10JetColumn e q k M hM) 0 := by
    simp [sourceInitialAmplitudeDirectTaylorRemainderH10JetFieldColumn]
  rw [hsum]
  have hsumJet :
      WithLp.ofLp (∑ k,
        ξ k • sourceInitialAmplitudeDirectTaylorRemainderH10JetColumn e q k M hM) 0 =
      ∑ k, ξ k •
        WithLp.ofLp (sourceInitialAmplitudeDirectTaylorRemainderH10JetColumn e q k M hM) 0 := by
    simp
  rw [hsumJet]
  apply Finset.sum_congr rfl
  intro k _
  rw [sourceInitialAmplitudeDirectTaylorRemainderH10JetColumn_apply_zero]
  simp only [smul_smul, mul_comm]

end

end MMNNTrain
