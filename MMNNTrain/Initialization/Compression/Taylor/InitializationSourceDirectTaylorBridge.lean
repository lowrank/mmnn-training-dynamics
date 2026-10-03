import MMNNTrain.Initialization.Compression.Taylor.InitializationDirectTaylorH10Field

/-!
Exact `L²` identification of the source direct-Taylor candidate.

The direct Taylor compression is a finite-rank map into the polynomial
subspace.  This file records its exact error before any projection, Sobolev,
probability, or rate estimate: each source-coordinate error is the finite
linear combination of the actual direct-Taylor remainder columns.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The actual `L²` source column in one output or hidden-response component.
For hidden components this retains the environment-first representative used
by the source map. -/
def initialAmplitudeDirectTaylorColumnL2 {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (q : Option (Fin r)) (k : Fin n) :
    Lp ℝ 2 normalizedIntervalMeasure :=
  match q with
  | none => outerFeatureL2
      (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
      (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 k
  | some i => initialHiddenResponseFeatureL2 e k i

/-- The degree-`M` direct Taylor polynomial attached to one actual source
column. -/
def initialAmplitudeDirectTaylorColumnPolynomial {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (q : Option (Fin r)) (k : Fin n)
    (M : ℕ) : Polynomial ℝ :=
  match q with
  | none => sourceTaylorPolynomial
      (outerFeature (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 k) M
  | some i => sourceTaylorPolynomial
      (outerWeightCosineFeature
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 k i) M

/-- The concrete `L²` direct-Taylor remainder of one source column. -/
def initialAmplitudeDirectTaylorRemainderL2 {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (q : Option (Fin r)) (k : Fin n)
    (M : ℕ) : Lp ℝ 2 normalizedIntervalMeasure :=
  initialAmplitudeDirectTaylorColumnL2 e q k -
    sourcePolynomialTestL2 (initialAmplitudeDirectTaylorColumnPolynomial e q k M)

/-- The environment-first hidden-response representative is almost everywhere
the actual cosine--outer-weight source column of its canonical lift. -/
private theorem initialHiddenResponseFeatureL2_coeFn_ae_outerWeightCosineFeature
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (k : Fin n) (i : Fin r) :
    initialHiddenResponseFeatureL2 e k i =ᵐ[normalizedIntervalMeasure]
      outerWeightCosineFeature
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 k i := by
  filter_upwards [initialHiddenResponseFeatureL2_coeFn_ae e k i] with x hx
  rw [hx]
  unfold initialHiddenResponseFeature
  unfold outerWeightCosineFeature
  rw [← initialOuterPhaseFromEnvironment_nonAmplitudeEnvironmentTuple
      (nonAmplitudeEnvironmentLift n r e) k x,
    nonAmplitudeEnvironmentTuple_nonAmplitudeEnvironmentLift,
    ← initialOuterWeightFromEnvironment_nonAmplitudeEnvironmentTuple
      (nonAmplitudeEnvironmentLift n r e) k i,
    nonAmplitudeEnvironmentTuple_nonAmplitudeEnvironmentLift]

/-- The concrete `L²` column remainder is almost everywhere the corresponding
pointwise direct-Taylor remainder function. -/
theorem initialAmplitudeDirectTaylorRemainderL2_coeFn_ae {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (q : Option (Fin r)) (k : Fin n)
    (M : ℕ) :
    initialAmplitudeDirectTaylorRemainderL2 e q k M =ᵐ[normalizedIntervalMeasure]
      initialAmplitudeDirectTaylorRemainderFunction
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 q k M := by
  cases q with
  | none =>
      change (↑(initialAmplitudeDirectTaylorColumnL2 e none k -
        sourcePolynomialTestL2
          (initialAmplitudeDirectTaylorColumnPolynomial e none k M)) : ℝ → ℝ) =ᵐ[
          normalizedIntervalMeasure] _
      filter_upwards [
        Lp.coeFn_sub
          (initialAmplitudeDirectTaylorColumnL2 e none k)
          (sourcePolynomialTestL2
            (initialAmplitudeDirectTaylorColumnPolynomial e none k M)),
        outerFeatureL2_coeFn_ae
          (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
          (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 k,
        sourcePolynomialTestL2_coeFn_ae
          (initialAmplitudeDirectTaylorColumnPolynomial e none k M)] with x hsub hcolumn hpoly
      rw [hsub]
      change (↑(outerFeatureL2
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 k) : ℝ → ℝ) x -
          (↑(sourcePolynomialTestL2
            (initialAmplitudeDirectTaylorColumnPolynomial e none k M)) : ℝ → ℝ) x = _
      rw [hcolumn, hpoly]
      rfl
  | some i =>
      change (↑(initialAmplitudeDirectTaylorColumnL2 e (some i) k -
        sourcePolynomialTestL2
          (initialAmplitudeDirectTaylorColumnPolynomial e (some i) k M)) : ℝ → ℝ) =ᵐ[
          normalizedIntervalMeasure] _
      filter_upwards [
        Lp.coeFn_sub
          (initialAmplitudeDirectTaylorColumnL2 e (some i) k)
          (sourcePolynomialTestL2
            (initialAmplitudeDirectTaylorColumnPolynomial e (some i) k M)),
        initialHiddenResponseFeatureL2_coeFn_ae_outerWeightCosineFeature e k i,
        sourcePolynomialTestL2_coeFn_ae
          (initialAmplitudeDirectTaylorColumnPolynomial e (some i) k M)] with x hsub hcolumn hpoly
      rw [hsub]
      change (↑(initialHiddenResponseFeatureL2 e k i) : ℝ → ℝ) x -
          (↑(sourcePolynomialTestL2
            (initialAmplitudeDirectTaylorColumnPolynomial e (some i) k M)) : ℝ → ℝ) x = _
      rw [hcolumn, hpoly]
      rfl

/-- The source Hilbert field is the finite assembly of its actual source
columns. -/
theorem initialAmplitudeL2HilbertLinearMap_apply_eq_sum_directTaylorColumns
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (a : Fin n → ℝ)
    (q : Option (Fin r)) :
    initialAmplitudeL2HilbertLinearMap e a q =
      ∑ k, a k • initialAmplitudeDirectTaylorColumnL2 e q k := by
  cases q with
  | none => rfl
  | some i => rfl

/-- The polynomial used by the direct compression is the finite assembly of
the corresponding direct-Taylor column polynomials. -/
theorem initialAmplitudeTaylorPolynomialLinearMap_apply_eq_sum_directTaylorColumns
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ)
    (q : Option (Fin r)) (a : Fin n → ℝ) :
    initialAmplitudeTaylorPolynomialLinearMap e M q a =
      ∑ k, a k • initialAmplitudeDirectTaylorColumnPolynomial e q k M := by
  cases q with
  | none => rfl
  | some i => rfl

private theorem sourcePolynomialTestL2_sum_smul {ι : Type*}
    (s : Finset ι) (a : ι → ℝ) (p : ι → Polynomial ℝ) :
    sourcePolynomialTestL2 (∑ i ∈ s, a i • p i) =
      ∑ i ∈ s, a i • sourcePolynomialTestL2 (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sourcePolynomialTestL2_zero]
  | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, sourcePolynomialTestL2_add,
        sourcePolynomialTestL2_smul, ih]

private theorem sum_shiftedLegendreHilbertSingleLinearMap_apply
    {r : ℕ} (f : Option (Fin r) → Lp ℝ 2 normalizedIntervalMeasure)
    (q : Option (Fin r)) :
    (∑ q', shiftedLegendreHilbertSingleLinearMap q' (f q')) q = f q := by
  change (PiLp.projₗ (𝕜 := ℝ)
    (β := fun _ : Option (Fin r) => Lp ℝ 2 normalizedIntervalMeasure) 2 q)
      (∑ q', shiftedLegendreHilbertSingleLinearMap q' (f q')) = f q
  rw [map_sum, Finset.sum_eq_single q]
  · rw [shiftedLegendreHilbertSingleLinearMap_apply]
    change PiLp.single
      (β := fun _ : Option (Fin r) => Lp ℝ 2 normalizedIntervalMeasure) 2 q (f q) q = f q
    rw [PiLp.single_eq_same]
  · intro q' _ hq'
    rw [shiftedLegendreHilbertSingleLinearMap_apply]
    change PiLp.single
      (β := fun _ : Option (Fin r) => Lp ℝ 2 normalizedIntervalMeasure) 2 q' (f q') q = 0
    rw [PiLp.single_eq_of_ne 2 (Ne.symm hq')]
  · simp

/-- Coordinatewise, the source operator minus its direct Taylor compression
is exactly the standardized finite combination of concrete remainder columns.
This is an identity only: it makes no projection, Sobolev, or tail claim. -/
theorem sourceInitialAmplitudeL2Hilbert_sub_directTaylorCompression_apply
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) (ξ : Fin n → ℝ)
    (q : Option (Fin r)) :
    (sourceInitialAmplitudeL2HilbertContinuousLinearMap e ξ -
      (sourceInitialAmplitudeDirectTaylorL2HilbertCompression e M ξ :
        InitialAmplitudeL2HilbertField r)) q =
      ∑ k, ((Real.sqrt (n : ℝ))⁻¹ * ξ k) •
        initialAmplitudeDirectTaylorRemainderL2 e q k M := by
  rw [sourceInitialAmplitudeL2HilbertContinuousLinearMap_apply,
    sourceInitialAmplitudeDirectTaylorL2HilbertCompression_apply,
    initialAmplitudeDirectTaylorL2HilbertCompression_coe_apply,
    initialAmplitudeDirectTaylorL2HilbertCompressionAmbient_apply]
  change initialAmplitudeL2HilbertLinearMap e ((Real.sqrt (n : ℝ))⁻¹ • ξ) q -
    (∑ q', shiftedLegendreHilbertSingleLinearMap q'
      (sourcePolynomialTestL2
        (initialAmplitudeTaylorPolynomialLinearMap e M q'
          ((Real.sqrt (n : ℝ))⁻¹ • ξ)))) q = _
  rw [initialAmplitudeL2HilbertLinearMap_apply_eq_sum_directTaylorColumns,
    sum_shiftedLegendreHilbertSingleLinearMap_apply]
  rw [initialAmplitudeTaylorPolynomialLinearMap_apply_eq_sum_directTaylorColumns,
    sourcePolynomialTestL2_sum_smul]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  change ((Real.sqrt (n : ℝ))⁻¹ * ξ k) •
      initialAmplitudeDirectTaylorColumnL2 e q k -
    ((Real.sqrt (n : ℝ))⁻¹ * ξ k) • sourcePolynomialTestL2
      (initialAmplitudeDirectTaylorColumnPolynomial e q k M) = _
  rw [← smul_sub]
  rfl

/-- The preceding coordinate identities assemble to the full source-field
action identity. -/
theorem sourceInitialAmplitudeL2Hilbert_sub_directTaylorCompression_eq_sum
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) (ξ : Fin n → ℝ) :
    sourceInitialAmplitudeL2HilbertContinuousLinearMap e ξ -
      (sourceInitialAmplitudeDirectTaylorL2HilbertCompression e M ξ :
        InitialAmplitudeL2HilbertField r) =
      ∑ q, shiftedLegendreHilbertSingleLinearMap q
        (∑ k, ((Real.sqrt (n : ℝ))⁻¹ * ξ k) •
          initialAmplitudeDirectTaylorRemainderL2 e q k M) := by
  apply PiLp.ext
  intro q
  rw [sum_shiftedLegendreHilbertSingleLinearMap_apply]
  exact sourceInitialAmplitudeL2Hilbert_sub_directTaylorCompression_apply e M ξ q

end

end MMNNTrain
