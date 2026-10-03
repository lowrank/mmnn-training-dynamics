import MMNNTrain.Initialization.Compression.Taylor.InitializationDirectTaylorH10ActualComplementHilbertSchmidt
import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedScoreComplementL2Bound

/-!
The zeroth-jet bridge from the native direct-Taylor `H^10` field to the
literal source `L²` field.

The direct-plus-remainder `H^10` operator was introduced to obtain a
rank-effective analytic tail.  Its zeroth jet must nevertheless be exactly
the source field used by the compactified-score postcompositions.  This file
records that identity and the resulting deterministic pairing bound.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

private theorem sourcePolynomialTestL2_finset_sum_smul {ι : Type*}
    (s : Finset ι) (a : ι → ℝ) (p : ι → Polynomial ℝ) :
    sourcePolynomialTestL2 (∑ i ∈ s, a i • p i) =
      ∑ i ∈ s, a i • sourcePolynomialTestL2 (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sourcePolynomialTestL2_zero]
  | insert i s his ih =>
      rw [Finset.sum_insert his, Finset.sum_insert his, sourcePolynomialTestL2_add,
        sourcePolynomialTestL2_smul, ih]

private theorem sum_shiftedLegendreH10L2_components_apply
    {r : ℕ} (f : Option (Fin r) → Lp ℝ 2 normalizedIntervalMeasure)
    (q : Option (Fin r)) :
    (∑ q', shiftedLegendreHilbertSingleLinearMap q' (f q')) q = f q := by
  change (PiLp.projₗ (𝕜 := ℝ)
    (β := fun _ : Option (Fin r) ↦ Lp ℝ 2 normalizedIntervalMeasure) 2 q)
      (∑ q', shiftedLegendreHilbertSingleLinearMap q' (f q')) = f q
  rw [map_sum, Finset.sum_eq_single q]
  · rw [shiftedLegendreHilbertSingleLinearMap_apply]
    change PiLp.single
      (β := fun _ : Option (Fin r) ↦ Lp ℝ 2 normalizedIntervalMeasure) 2 q (f q) q = f q
    rw [PiLp.single_eq_same]
  · intro q' _ hq'
    rw [shiftedLegendreHilbertSingleLinearMap_apply]
    change PiLp.single
      (β := fun _ : Option (Fin r) ↦ Lp ℝ 2 normalizedIntervalMeasure) 2 q' (f q') q = 0
    rw [PiLp.single_eq_of_ne 2 (Ne.symm hq')]
  · simp

/-- Extract the order-zero `L²` source field from a finite `H^10` jet field. -/
def initialAmplitudeH10JetZeroField {r : ℕ} (f : InitialAmplitudeH10JetHilbertField r) :
    InitialAmplitudeL2HilbertField r :=
  WithLp.toLp 2 (fun q ↦ f q 0)

/-- Order-zero extraction from the finite Hilbert jet is contractive. -/
theorem norm_initialAmplitudeH10JetZeroField_le {r : ℕ}
    (f : InitialAmplitudeH10JetHilbertField r) :
    ‖initialAmplitudeH10JetZeroField f‖ ≤ ‖f‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2 (fun _ : Option (Fin r) ↦ NormalizedIntervalL2)
      (initialAmplitudeH10JetZeroField f),
    PiLp.norm_sq_eq_of_L2 (fun _ : Option (Fin r) ↦ NormalizedIntervalH10Jet) f]
  change (∑ q : Option (Fin r), ‖f q 0‖ ^ 2) ≤ ∑ q, ‖f q‖ ^ 2
  apply Finset.sum_le_sum
  intro q _
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (PiLp.norm_apply_le (f q) 0)

/-- The direct polynomial `H^10` source operator has, at jet order zero,
exactly the existing direct-Taylor source `L²` compression. -/
theorem sourceInitialAmplitudeDirectTaylorH10JetLinearMap_apply_zero
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) (xi : Fin n → ℝ)
    (q : Option (Fin r)) :
    (sourceInitialAmplitudeDirectTaylorH10JetLinearMap e M xi q) 0 =
      (sourceInitialAmplitudeDirectTaylorL2HilbertCompression e M xi :
        InitialAmplitudeL2HilbertField r) q := by
  rw [sourceInitialAmplitudeDirectTaylorH10JetLinearMap_apply]
  change (∑ k, xi k • sourceInitialAmplitudeDirectTaylorH10JetFieldColumn e M k) q 0 = _
  simp only [sourceInitialAmplitudeDirectTaylorH10JetFieldColumn, PiLp.toLp_apply]
  rw [sourceInitialAmplitudeDirectTaylorL2HilbertCompression_apply,
    initialAmplitudeDirectTaylorL2HilbertCompression_coe_apply,
    initialAmplitudeDirectTaylorL2HilbertCompressionAmbient_apply,
    sum_shiftedLegendreH10L2_components_apply,
    initialAmplitudeTaylorPolynomialLinearMap_apply_eq_sum_directTaylorColumns,
    sourcePolynomialTestL2_finset_sum_smul]
  rw [WithLp.ofLp_sum]
  rw [Finset.sum_apply]
  rw [WithLp.ofLp_sum]
  rw [Finset.sum_apply]
  simp only [PiLp.smul_apply, Pi.smul_apply, PiLp.toLp_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [sourceInitialAmplitudeDirectTaylorColumnH10Jet_apply_zero]
  rw [smul_smul]
  rw [smul_eq_mul, mul_comm]

/-- At zeroth jet order, the full direct-plus-remainder `H^10` operator is
the literal Euclidean source `L²` field. -/
theorem sourceInitialAmplitudeDirectTaylorFullH10JetEuclidean_apply_zero
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) (hM : 10 ≤ M)
    (xi : InitialAmplitudeEuclideanSpace n) (q : Option (Fin r)) :
    (sourceInitialAmplitudeDirectTaylorFullH10JetEuclideanContinuousLinearMap e M hM xi q) 0 =
      (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e xi) q := by
  let rawXi : Fin n → ℝ := EuclideanSpace.equiv (Fin n) ℝ xi
  change ((sourceInitialAmplitudeDirectTaylorH10JetLinearMap e M rawXi) q 0 +
      (sourceInitialAmplitudeDirectTaylorRemainderH10JetLinearMap e M hM rawXi) q 0) =
      (sourceInitialAmplitudeL2HilbertContinuousLinearMap e rawXi) q
  rw [sourceInitialAmplitudeDirectTaylorH10JetLinearMap_apply_zero,
    sourceInitialAmplitudeDirectTaylorRemainderH10JetLinearMap_apply_zero]
  rw [WithLp.ofLp_sub]
  simp only [PiLp.add_apply, Pi.add_apply, PiLp.neg_apply, Pi.neg_apply,
    Pi.smul_apply, smul_eq_mul, one_mul, neg_one_mul, sub_eq_add_neg]
  abel

/-- The literal Euclidean source `L²` field is the zeroth projection of the
full direct-plus-remainder native `H^10` field. -/
theorem sourceInitialAmplitudeL2HilbertEuclidean_eq_fullH10JetZeroField
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) (hM : 10 ≤ M)
    (xi : InitialAmplitudeEuclideanSpace n) :
    sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e xi =
      initialAmplitudeH10JetZeroField
        (sourceInitialAmplitudeDirectTaylorFullH10JetEuclideanContinuousLinearMap e M hM xi) := by
  apply PiLp.ext
  intro q
  change (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e xi) q =
    (sourceInitialAmplitudeDirectTaylorFullH10JetEuclideanContinuousLinearMap e M hM xi q) 0
  exact (sourceInitialAmplitudeDirectTaylorFullH10JetEuclidean_apply_zero e M hM xi q).symm

/-- The rank-effective full `H^10` field controls the literal joint source
`L²` norm without any width-dependent loss. -/
theorem norm_sourceInitialAmplitudeL2HilbertEuclidean_le_fullH10
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) (hM : 10 ≤ M)
    (xi : InitialAmplitudeEuclideanSpace n) :
    ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e xi‖ ≤
      ‖sourceInitialAmplitudeDirectTaylorFullH10JetEuclideanContinuousLinearMap e M hM xi‖ := by
  rw [sourceInitialAmplitudeL2HilbertEuclidean_eq_fullH10JetZeroField e M hM xi]
  exact norm_initialAmplitudeH10JetZeroField_le _

/-- Every scalar `L²` postcomposition of the literal source is controlled by
the norm of the corresponding full direct-Taylor `H^10` field. -/
theorem abs_sourceAmplitudeHiddenResponseSectionPostcompose_fullH10_le
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) (hM : 10 ≤ M)
    (xi : InitialAmplitudeEuclideanSpace n) (i : Fin r)
    (v : Lp ℝ 2 normalizedIntervalMeasure) :
    |sourceAmplitudeHiddenResponseSectionPostcompose i v
      (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e xi)| ≤
      ‖v‖ *
        ‖sourceInitialAmplitudeDirectTaylorFullH10JetEuclideanContinuousLinearMap e M hM xi‖ := by
  rw [sourceAmplitudeHiddenResponseSectionPostcompose_apply,
    ← sourceInitialAmplitudeDirectTaylorFullH10JetEuclidean_apply_zero e M hM xi (some i)]
  calc
    |inner ℝ v
        ((sourceInitialAmplitudeDirectTaylorFullH10JetEuclideanContinuousLinearMap e M hM xi
          (some i)) 0)| ≤
        ‖v‖ * ‖(sourceInitialAmplitudeDirectTaylorFullH10JetEuclideanContinuousLinearMap e M hM xi
          (some i)) 0‖ :=
      abs_real_inner_le_norm _ _
    _ ≤ ‖v‖ * ‖sourceInitialAmplitudeDirectTaylorFullH10JetEuclideanContinuousLinearMap e M hM xi
        (some i)‖ :=
      mul_le_mul_of_nonneg_left
        (PiLp.norm_apply_le
          (sourceInitialAmplitudeDirectTaylorFullH10JetEuclideanContinuousLinearMap e M hM xi
            (some i)) 0)
        (norm_nonneg _)
    _ ≤ ‖v‖ *
        ‖sourceInitialAmplitudeDirectTaylorFullH10JetEuclideanContinuousLinearMap e M hM xi‖ :=
      mul_le_mul_of_nonneg_left
        (PiLp.norm_apply_le
          (sourceInitialAmplitudeDirectTaylorFullH10JetEuclideanContinuousLinearMap e M hM xi)
          (some i))
        (norm_nonneg _)

/-- The compactified source-linear response is controlled directly by the
same full `H^10` field as the native strict-complement tail. -/
theorem abs_sourceAmplitudeHiddenResponseSectionPostcompose_compactified_fullH10_le
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) (hM : 10 ≤ M)
    (target : ℝ → ℝ) (fixed : FixedParameters n r) (x y : ℝ)
    (htarget : Continuous target) (hn : 0 < n) (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (i : Fin r) (xi : InitialAmplitudeEuclideanSpace n) (D : ℝ)
    (hD : ‖initialResidualOffsetL2 e target htarget‖ ≤ D) :
    |sourceAmplitudeHiddenResponseSectionPostcompose i
      (initialHiddenKickResidualWeightedCompactifiedChordSectionL2 e target fixed x y htarget)
      (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e xi)| ≤
      D * ‖sourceInitialAmplitudeDirectTaylorFullH10JetEuclideanContinuousLinearMap e M hM xi‖ := by
  have hsection :
      ‖initialHiddenKickResidualWeightedCompactifiedChordSectionL2 e target fixed x y htarget‖ ≤
        D :=
    (norm_initialHiddenKickResidualWeightedCompactifiedChordSectionL2_le_offset
      e target fixed x y htarget hn hfrequency).trans hD
  calc
    |sourceAmplitudeHiddenResponseSectionPostcompose i
        (initialHiddenKickResidualWeightedCompactifiedChordSectionL2 e target fixed x y htarget)
        (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e xi)| ≤
        ‖initialHiddenKickResidualWeightedCompactifiedChordSectionL2 e target fixed x y htarget‖ *
          ‖sourceInitialAmplitudeDirectTaylorFullH10JetEuclideanContinuousLinearMap e M hM xi‖ :=
      abs_sourceAmplitudeHiddenResponseSectionPostcompose_fullH10_le e M hM xi i _
    _ ≤ D * ‖sourceInitialAmplitudeDirectTaylorFullH10JetEuclideanContinuousLinearMap e M hM xi‖ :=
      mul_le_mul_of_nonneg_right hsection (norm_nonneg _)

/-- The exact compactified score difference is bounded by the native full
`H^10` complement field and its explicit finite quadratic remainder. -/
theorem abs_initialHiddenKickCompactifiedChordScore_add_sub_le_of_fullH10_and_l1
    {n r : ℕ} (hn : 0 < n) (e : NonAmplitudeEnvironment n r) (M : ℕ) (hM : 10 ≤ M)
    (target : ℝ → ℝ) (fixed : FixedParameters n r) (x y : ℝ)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1) (i : Fin r)
    (aHigh aComplement : Fin n → ℝ) (D E : ℝ) (htarget : Continuous target)
    (hD : ‖initialResidualOffsetL2 e target htarget‖ ≤ D)
    (hE : ‖sourceInitialAmplitudeDirectTaylorFullH10JetEuclideanContinuousLinearMap e M hM
      ((EuclideanSpace.equiv (Fin n) ℝ).symm (Real.sqrt (n : ℝ) • aComplement))‖ ≤ E) :
    |initialHiddenKickCompactifiedChordScore e target (aHigh + aComplement) fixed x y i -
        initialHiddenKickCompactifiedChordScore e target aHigh fixed x y i| ≤
      D * E +
        (∑ k, |aHigh k|) * ∑ l, |aComplement l| *
          |initialOuterWeightFromEnvironment e l i| +
        (∑ k, |aComplement k|) * ∑ l, |aHigh l| *
          |initialOuterWeightFromEnvironment e l i| +
        (∑ k, |aComplement k|) * ∑ l, |aComplement l| *
          |initialOuterWeightFromEnvironment e l i| := by
  rw [initialHiddenKickCompactifiedChordScore_add_sub_eq_sourceLinear_add_remainderDifference
    (Nat.ne_of_gt hn) e target fixed x y i aHigh aComplement htarget]
  have hD0 : 0 ≤ D := (norm_nonneg _).trans hD
  have hlinear0 := abs_sourceAmplitudeHiddenResponseSectionPostcompose_compactified_fullH10_le
    e M hM target fixed x y htarget hn hfrequency i
    ((EuclideanSpace.equiv (Fin n) ℝ).symm (Real.sqrt (n : ℝ) • aComplement)) D hD
  have hlinear :
      |sourceAmplitudeHiddenResponseSectionPostcompose i
        (initialHiddenKickResidualWeightedCompactifiedChordSectionL2 e target fixed x y htarget)
        (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
          ((EuclideanSpace.equiv (Fin n) ℝ).symm (Real.sqrt (n : ℝ) • aComplement)))| ≤
        D * E :=
    hlinear0.trans (mul_le_mul_of_nonneg_left hE hD0)
  have hquadratic := abs_initialHiddenKickCompactifiedChordQuadraticRemainder_add_sub_le
    hn e fixed x y hfrequency i aHigh aComplement
  calc
    |sourceAmplitudeHiddenResponseSectionPostcompose i
        (initialHiddenKickResidualWeightedCompactifiedChordSectionL2 e target fixed x y htarget)
        (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
          ((EuclideanSpace.equiv (Fin n) ℝ).symm (Real.sqrt (n : ℝ) • aComplement))) +
        (initialHiddenKickCompactifiedChordQuadraticRemainder e fixed x y i
          (aHigh + aComplement) -
          initialHiddenKickCompactifiedChordQuadraticRemainder e fixed x y i aHigh)| ≤
        |sourceAmplitudeHiddenResponseSectionPostcompose i
          (initialHiddenKickResidualWeightedCompactifiedChordSectionL2 e target fixed x y htarget)
          (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
            ((EuclideanSpace.equiv (Fin n) ℝ).symm (Real.sqrt (n : ℝ) • aComplement)))| +
          |initialHiddenKickCompactifiedChordQuadraticRemainder e fixed x y i
            (aHigh + aComplement) -
            initialHiddenKickCompactifiedChordQuadraticRemainder e fixed x y i aHigh| :=
      abs_add_le _ _
    _ ≤ _ := by
      simpa only [add_assoc] using add_le_add hlinear hquadratic

end

end MMNNTrain
