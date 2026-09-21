import MMNNTrain.InitializationReferenceCosineMixedWitness
import MMNNTrain.InitializationReferenceCosineAnchorColumnWitness
import MMNNTrain.AdaptiveCompactEnergyBand

/-!
The mixed reference-cosine witness embedded at every width `5 + m` and rank
`1 + s`.

Only the first five outer rows and first hidden coordinate are active.  This
preserves the literal mixed witness while making the finite-width/rank padding
explicit.  A uniform probability estimate for these padded witnesses remains
a separate problem.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- Extend the mixed five-row sample by zero outer rows and zero additional
hidden coordinates. -/
def mixedReferenceCosineFiveWidthWitnessSample (m s : ℕ) (epsilon : ℝ) :
    InitializationCoordinate (5 + m) (1 + s) → ℝ
  | .innerFrequency _ => epsilon
  | .innerPhase _ => mixedReferenceCosineFiveInnerPhase epsilon
  | .outerWeight k i =>
      Fin.addCases
        (fun l ↦ Fin.addCases (fun _ ↦ mixedReferenceCosineFiveOuterFrequency l) (fun _ ↦ 0) i)
        (fun _ ↦ 0) k
  | .outerBias k => Fin.addCases mixedReferenceCosineFiveOuterPhase (fun _ ↦ 0) k
  | .outputBias => 0
  | .outputAmplitude _ => 0
  | .hiddenBias i => Fin.addCases (fun _ ↦ -1 - epsilon⁻¹) (fun _ ↦ 0) i
  | .hiddenWeight i j =>
      Fin.addCases
        (fun _ ↦ Fin.addCases
          (fun l ↦ Fin.cases (Real.sqrt 2 * epsilon⁻¹) (fun _ ↦ 0) l)
          (fun _ ↦ 0) j)
        (fun _ ↦ 0) i

/-- The five active outer rows of the padded witness, represented as the
finite anchor block that later conditional arguments must expose. -/
def mixedReferenceCosineFiveWidthAnchorSet (m : ℕ) : Finset (Fin (5 + m)) :=
  Finset.univ.image (Fin.castAdd m)

/-- The active block contains exactly the five embedded width-five rows. -/
theorem Fin.castAdd_mem_mixedReferenceCosineFiveWidthAnchorSet (m : ℕ) (k : Fin 5) :
    Fin.castAdd m k ∈ mixedReferenceCosineFiveWidthAnchorSet m := by
  exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩

/-- The active anchor block has cardinality five at every padded width. -/
theorem card_mixedReferenceCosineFiveWidthAnchorSet (m : ℕ) :
    (mixedReferenceCosineFiveWidthAnchorSet m).card = 5 := by
  unfold mixedReferenceCosineFiveWidthAnchorSet
  rw [Finset.card_image_of_injective _ (Fin.castAdd_injective 5 m),
    Finset.card_univ, Fintype.card_fin]

/-- Canonical reindexing of the active anchor block by `Fin 5`. -/
noncomputable def mixedReferenceCosineFiveWidthAnchorEquiv (m : ℕ) :
    Fin 5 ≃ mixedReferenceCosineFiveWidthAnchorSet m :=
  Equiv.ofBijective
    (fun k ↦ ⟨Fin.castAdd m k, Fin.castAdd_mem_mixedReferenceCosineFiveWidthAnchorSet m k⟩)
    (by
      constructor
      · intro i j hij
        exact Fin.castAdd_injective 5 m (congrArg Subtype.val hij)
      · rintro ⟨k, hk⟩
        rcases Finset.mem_image.mp hk with ⟨i, _, rfl⟩
        exact ⟨i, rfl⟩)

/-- The canonical anchor reindexing forgets to the expected embedded row. -/
@[simp] theorem mixedReferenceCosineFiveWidthAnchorEquiv_apply
    (m : ℕ) (k : Fin 5) :
    ((mixedReferenceCosineFiveWidthAnchorEquiv m k :
      mixedReferenceCosineFiveWidthAnchorSet m) : Fin (5 + m)) = Fin.castAdd m k :=
  rfl

/-- The common non-outer-feature environment at the padded mixed witness. -/
def mixedReferenceCosineFiveWidthWitnessEnvironment (m s : ℕ) (epsilon : ℝ) :
    (Finset.univ \ initializationOuterFeatureCoordinates (5 + m) (1 + s) :
      Finset (InitializationCoordinate (5 + m) (1 + s))) → ℝ :=
  outerFeatureMatrixEnvironmentTuple (5 + m) (1 + s)
    (mixedReferenceCosineFiveWidthWitnessSample m s epsilon)

/-- The five exposed outer rows at the padded mixed witness. -/
def mixedReferenceCosineFiveWidthWitnessAnchorRows (m s : ℕ) (epsilon : ℝ) :
    mixedReferenceCosineFiveWidthAnchorSet m → ℝ × (Fin (1 + s) → ℝ) :=
  initializationOuterFeatureAnchorRows (5 + m) (1 + s)
    (mixedReferenceCosineFiveWidthAnchorSet m)
    (mixedReferenceCosineFiveWidthWitnessSample m s epsilon)

/-- The literal normalization scalar for the selected five padded rows. -/
def mixedReferenceCosineFiveWidthRawCoefficientScalar (m : ℕ) (epsilon : ℝ) : ℝ :=
  Real.sqrt (1 / 3 : ℝ) * (Real.sqrt ((5 + m : ℕ) : ℝ))⁻¹ *
    (Real.sqrt ((5 + m : ℕ) : ℝ))⁻¹ *
      (Real.cos (mixedReferenceCosineFiveInnerPhase epsilon) * Real.sin epsilon)

/-- The active hidden coordinate of the padded sample is the original mixed
centered hidden curve. -/
theorem initialHiddenCoordinate_mixedReferenceCosineFiveWidthWitnessSample
    (m s : ℕ) (epsilon : ℝ) (x : ℝ) :
    initialHiddenCoordinateFromEnvironment
        (nonAmplitudeEnvironmentTuple (5 + m) (1 + s)
          (mixedReferenceCosineFiveWidthWitnessSample m s epsilon)) (Fin.castAdd s 0) x =
      mixedReferenceCosineFiveCenteredHiddenCurve epsilon x := by
  rw [initialHiddenCoordinateFromEnvironment_nonAmplitudeEnvironmentTuple]
  unfold hiddenCoordinate innerFeature mixedReferenceCosineFiveCenteredHiddenCurve
    mixedReferenceCosineFiveInnerFeature
  simp [decodeInitialization, mixedReferenceCosineFiveWidthWitnessSample,
    Fin.sum_univ_succ, Fin.sum_univ_add]
  ring

/-- The degree-one source Taylor polynomial of the active padded hidden
coordinate remains the source identity. -/
theorem sourcePolynomialTest_mixedReferenceCosineFiveWidthWitnessSample_active_one
    {epsilon : ℝ} (hepsilon : epsilon ≠ 0) (m s : ℕ) :
    sourcePolynomialTest
      (sourceTaylorPolynomial
        (hiddenCoordinate
          (decodeInitialization (mixedReferenceCosineFiveWidthWitnessSample m s epsilon)).1
          (decodeInitialization (mixedReferenceCosineFiveWidthWitnessSample m s epsilon)).2
          (Fin.castAdd s 0)) 1) = fun x ↦ x := by
  have hhidden : hiddenCoordinate
      (decodeInitialization (mixedReferenceCosineFiveWidthWitnessSample m s epsilon)).1
      (decodeInitialization (mixedReferenceCosineFiveWidthWitnessSample m s epsilon)).2
      (Fin.castAdd s 0) = mixedReferenceCosineFiveCenteredHiddenCurve epsilon := by
    funext x
    rw [← initialHiddenCoordinateFromEnvironment_nonAmplitudeEnvironmentTuple]
    exact initialHiddenCoordinate_mixedReferenceCosineFiveWidthWitnessSample m s epsilon x
  rw [hhidden]
  funext x
  exact sourcePolynomialTest_sourceTaylorPolynomial_mixedReferenceCosineFiveCenteredHiddenCurve_one
    hepsilon

/-- The selected five padded outer rows have the same affine degree-one
Taylor phases as the width-five witness. -/
theorem outerPhaseHiddenTaylorCandidate_mixedReferenceCosineFiveWidthWitnessSample_one
    {epsilon : ℝ} (hepsilon : epsilon ≠ 0) (m s : ℕ) (k : Fin 5) (x : ℝ) :
    outerPhaseHiddenTaylorCandidate
        (decodeInitialization (mixedReferenceCosineFiveWidthWitnessSample m s epsilon)).1
        (decodeInitialization (mixedReferenceCosineFiveWidthWitnessSample m s epsilon)).2
        (Fin.castAdd m k) 1 x =
      mixedReferenceCosineFiveOuterPhase k + mixedReferenceCosineFiveOuterFrequency k * x := by
  have hsource :=
    sourcePolynomialTest_mixedReferenceCosineFiveWidthWitnessSample_active_one hepsilon m s
  unfold outerPhaseHiddenTaylorCandidate
  simp only [Fin.sum_univ_succ, Fin.sum_univ_add, hsource]
  simp [decodeInitialization, mixedReferenceCosineFiveWidthWitnessSample]

/-- The active frozen sine rows of the padded sample are precisely the mixed
Fourier sine modes. -/
theorem outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature_mixedReferenceCosineFiveWidthWitness
    {epsilon : ℝ} (hepsilon : epsilon ≠ 0) (m s : ℕ) (k : Fin 5) (x : ℝ) :
    outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature (5 + m) (1 + s) 1
        (outerWeightMatrixEnvironmentTuple (5 + m) (1 + s)
          (mixedReferenceCosineFiveWidthWitnessSample m s epsilon))
        (initializationOuterWeightMatrix (5 + m) (1 + s)
          (mixedReferenceCosineFiveWidthWitnessSample m s epsilon)) (Fin.castAdd m k) x =
      mixedReferenceCosineFiveIdealSineMode k x := by
  rw [outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature_apply,
    outerPhaseHiddenTaylorCandidate_mixedReferenceCosineFiveWidthWitnessSample_one
      hepsilon m s k]
  exact mixedReferenceCosineFiveIdealSineMode_eq_outerPhaseLimit k x

/-- The active frozen cosine rows of the padded sample are precisely the
mixed Fourier cosine modes. -/
theorem outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature_mixedReferenceCosineFiveWidthWitness
    {epsilon : ℝ} (hepsilon : epsilon ≠ 0) (m s : ℕ) (k : Fin 5) (x : ℝ) :
    outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature (5 + m) (1 + s) 1
        (outerWeightMatrixEnvironmentTuple (5 + m) (1 + s)
          (mixedReferenceCosineFiveWidthWitnessSample m s epsilon))
        (initializationOuterWeightMatrix (5 + m) (1 + s)
          (mixedReferenceCosineFiveWidthWitnessSample m s epsilon)) (Fin.castAdd m k) x =
      mixedReferenceCosineFiveIdealCosineMode k x := by
  rw [outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature_apply,
    outerPhaseHiddenTaylorCandidate_mixedReferenceCosineFiveWidthWitnessSample_one
      hepsilon m s k]
  exact mixedReferenceCosineFiveIdealCosineMode_eq_outerPhaseLimit k x

/-- Every padded outer row has zero frozen sine feature. -/
theorem outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature_mixedReferenceCosineFiveWidthWitness_extra
    (m s : ℕ) (epsilon : ℝ) (k : Fin m) (x : ℝ) :
    outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature (5 + m) (1 + s) 1
        (outerWeightMatrixEnvironmentTuple (5 + m) (1 + s)
          (mixedReferenceCosineFiveWidthWitnessSample m s epsilon))
        (initializationOuterWeightMatrix (5 + m) (1 + s)
          (mixedReferenceCosineFiveWidthWitnessSample m s epsilon)) (Fin.natAdd 5 k) x = 0 := by
  rw [outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature_apply]
  unfold outerPhaseHiddenTaylorCandidate
  simp [decodeInitialization, mixedReferenceCosineFiveWidthWitnessSample,
    Fin.sum_univ_succ, Fin.sum_univ_add]

/-- The padded sample has the same rank-one inner kernel, apart from its
literal width normalization in the constant term. -/
theorem innerKernel_mixedReferenceCosineFiveWidthWitnessSample
    (m s : ℕ) (epsilon x y : ℝ) :
    innerKernel
        (decodeInitialization (mixedReferenceCosineFiveWidthWitnessSample m s epsilon)).1 x y =
      (1 / ((5 + m : ℕ) : ℝ)) +
        mixedReferenceCosineFiveInnerFeature epsilon x *
          mixedReferenceCosineFiveInnerFeature epsilon y := by
  unfold innerKernel innerKernelNumerator innerFeature
    mixedReferenceCosineFiveInnerFeature
  simp [decodeInitialization, mixedReferenceCosineFiveWidthWitnessSample,
    Fin.sum_univ_add]
  have hn : ((5 + m : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hn]

/-- The off-diagonal compactified chord remains the same scalar sine feature
after width and rank padding. -/
theorem innerKernelCompactifiedChord_mixedReferenceCosineFiveWidthWitnessSample
    (m s : ℕ) (epsilon z : ℝ) :
    innerKernelCompactifiedChord
        (decodeInitialization (mixedReferenceCosineFiveWidthWitnessSample m s epsilon)).1 1 (-1) z =
      Real.cos (mixedReferenceCosineFiveInnerPhase epsilon) * Real.sin epsilon *
        mixedReferenceCosineFiveInnerFeature epsilon z := by
  rw [innerKernelCompactifiedChord_eq_quotient _ (by norm_num),
    innerKernel_mixedReferenceCosineFiveWidthWitnessSample,
    innerKernel_mixedReferenceCosineFiveWidthWitnessSample]
  unfold mixedReferenceCosineFiveInnerFeature
  have hsin :
      Real.sin (epsilon * 1 + mixedReferenceCosineFiveInnerPhase epsilon) -
          Real.sin (epsilon * (-1) + mixedReferenceCosineFiveInnerPhase epsilon) =
        2 * Real.sin epsilon * Real.cos (mixedReferenceCosineFiveInnerPhase epsilon) := by
    rw [Real.sin_sub_sin]
    congr 2 <;> unfold mixedReferenceCosineFiveInnerPhase <;> ring
  calc
    ((1 / ((5 + m : ℕ) : ℝ)) +
        Real.sin (epsilon * 1 + mixedReferenceCosineFiveInnerPhase epsilon) *
          Real.sin (epsilon * z + mixedReferenceCosineFiveInnerPhase epsilon) -
      ((1 / ((5 + m : ℕ) : ℝ)) +
        Real.sin (epsilon * (-1) + mixedReferenceCosineFiveInnerPhase epsilon) *
          Real.sin (epsilon * z + mixedReferenceCosineFiveInnerPhase epsilon))) /
        (1 - (-1)) =
      (Real.sin (epsilon * 1 + mixedReferenceCosineFiveInnerPhase epsilon) -
        Real.sin (epsilon * (-1) + mixedReferenceCosineFiveInnerPhase epsilon)) *
          Real.sin (epsilon * z + mixedReferenceCosineFiveInnerPhase epsilon) / 2 := by
        ring
    _ = Real.cos (mixedReferenceCosineFiveInnerPhase epsilon) * Real.sin epsilon *
        Real.sin (epsilon * z + mixedReferenceCosineFiveInnerPhase epsilon) := by
      rw [hsin]
      ring

/-- The complete non-amplitude environment of the padded sample selects the
same explicit compactified chord section. -/
theorem nonAmplitudeEnvironmentCompactifiedChordSection_mixedReferenceCosineFiveWidthWitnessSample
    (m s : ℕ) (epsilon z : ℝ) :
    nonAmplitudeEnvironmentCompactifiedChordSection (5 + m) (1 + s) 1 (-1)
        (nonAmplitudeEnvironmentTuple (5 + m) (1 + s)
          (mixedReferenceCosineFiveWidthWitnessSample m s epsilon)) z =
      Real.cos (mixedReferenceCosineFiveInnerPhase epsilon) * Real.sin epsilon *
        mixedReferenceCosineFiveInnerFeature epsilon z := by
  unfold nonAmplitudeEnvironmentCompactifiedChordSection
  rw [← outerWeightMatrixEnvironmentCompactifiedChordSection_eq_nonAmplitudeEnvironmentLift
      (x := 1) (y := -1) (mixedReferenceCosineFiveWidthWitnessSample m s epsilon),
    outerWeightMatrixEnvironmentCompactifiedChordSection_apply]
  exact innerKernelCompactifiedChord_mixedReferenceCosineFiveWidthWitnessSample m s epsilon z

/-- Each selected-by-selected coefficient of the padded minor is the bounded
mixed coefficient matrix times its literal width normalization. -/
theorem
    frozenHiddenTaylorConditionalReferenceCosineCompactifiedCoefficient_mixedReferenceCosineFiveWidthWitness
    {epsilon : ℝ} (hepsilon : epsilon ≠ 0) (m s : ℕ) (i k : Fin 5) :
    frozenHiddenTaylorConditionalReferenceCosineCompactifiedCoefficient
        (n := 5 + m) (r := 1 + s) (M := 1) 1 (-1)
        (nonAmplitudeEnvironmentTuple (5 + m) (1 + s)
          (mixedReferenceCosineFiveWidthWitnessSample m s epsilon))
        (Fin.castAdd m i) (Fin.castAdd m k) =
      mixedReferenceCosineFiveWidthRawCoefficientScalar m epsilon *
        mixedReferenceCosineFiveInnerCoefficientMatrix epsilon i k := by
  unfold frozenHiddenTaylorConditionalReferenceCosineCompactifiedCoefficient
  simp_rw [outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature_apply_eq_nonAmplitudeEnvironmentLift
      (mixedReferenceCosineFiveWidthWitnessSample m s epsilon) 1 (Fin.castAdd m i),
    outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature_mixedReferenceCosineFiveWidthWitness
      hepsilon m s i,
    outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature_apply_eq_nonAmplitudeEnvironmentLift
      (mixedReferenceCosineFiveWidthWitnessSample m s epsilon) 1 (Fin.castAdd m k),
    outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature_mixedReferenceCosineFiveWidthWitness
      hepsilon m s k,
    nonAmplitudeEnvironmentCompactifiedChordSection_mixedReferenceCosineFiveWidthWitnessSample
      m s epsilon]
  rw [show (fun t ↦ mixedReferenceCosineFiveIdealCosineMode i t *
      mixedReferenceCosineFiveIdealSineMode k t *
        ((Real.cos (mixedReferenceCosineFiveInnerPhase epsilon) * Real.sin epsilon) *
          mixedReferenceCosineFiveInnerFeature epsilon t)) =
      fun t ↦ (Real.cos (mixedReferenceCosineFiveInnerPhase epsilon) * Real.sin epsilon) *
        (mixedReferenceCosineFiveIdealCosineMode i t *
          mixedReferenceCosineFiveIdealSineMode k t *
            mixedReferenceCosineFiveInnerFeature epsilon t) by
      funext t
      ring,
    integral_const_mul]
  unfold mixedReferenceCosineFiveWidthRawCoefficientScalar
    mixedReferenceCosineFiveInnerCoefficientMatrix
  ring

/-- Every column added after the active five has zero selected reference-cosine
coefficient. -/
theorem
    frozenHiddenTaylorConditionalReferenceCosineCompactifiedCoefficient_mixedReferenceCosineFiveWidthWitness_extra
    {epsilon : ℝ} (hepsilon : epsilon ≠ 0) (m s : ℕ) (i : Fin 5) (k : Fin m) :
    frozenHiddenTaylorConditionalReferenceCosineCompactifiedCoefficient
        (n := 5 + m) (r := 1 + s) (M := 1) 1 (-1)
        (nonAmplitudeEnvironmentTuple (5 + m) (1 + s)
          (mixedReferenceCosineFiveWidthWitnessSample m s epsilon))
        (Fin.castAdd m i) (Fin.natAdd 5 k) = 0 := by
  unfold frozenHiddenTaylorConditionalReferenceCosineCompactifiedCoefficient
  simp_rw [outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature_apply_eq_nonAmplitudeEnvironmentLift
      (mixedReferenceCosineFiveWidthWitnessSample m s epsilon) 1 (Fin.castAdd m i),
    outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature_mixedReferenceCosineFiveWidthWitness
      hepsilon m s i,
    outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature_apply_eq_nonAmplitudeEnvironmentLift
      (mixedReferenceCosineFiveWidthWitnessSample m s epsilon) 1 (Fin.natAdd 5 k),
    outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature_mixedReferenceCosineFiveWidthWitness_extra
      m s epsilon k]
  simp

/-- The first five columns of the literal padded selected minor. -/
theorem frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix_mixedReferenceCosineFiveWidthWitness_castAdd
    {epsilon : ℝ} (hepsilon : epsilon ≠ 0) (m s : ℕ) (i k : Fin 5) :
    frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix
        (n := 5 + m) (r := 1 + s) (M := 1)
        (nonAmplitudeEnvironmentTuple (5 + m) (1 + s)
          (mixedReferenceCosineFiveWidthWitnessSample m s epsilon))
        (nonAmplitudeEnvironmentCompactifiedChordSection (5 + m) (1 + s) 1 (-1)
          (nonAmplitudeEnvironmentTuple (5 + m) (1 + s)
            (mixedReferenceCosineFiveWidthWitnessSample m s epsilon)))
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection (5 + m) (1 + s) 1
          (-1)
          (nonAmplitudeEnvironmentTuple (5 + m) (1 + s)
            (mixedReferenceCosineFiveWidthWitnessSample m s epsilon)))
        (Fin.castAdd m) i (Fin.castAdd m k) =
      mixedReferenceCosineFiveWidthRawCoefficientScalar m epsilon *
        mixedReferenceCosineFiveInnerCoefficientMatrix epsilon i k := by
  unfold frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix
  simp only [Matrix.submatrix_apply, id_eq]
  rw [frozenHiddenTaylorConditionalAllCosineResidualAnalysisMatrix_apply_eq_compactifiedCoefficient,
    frozenHiddenTaylorConditionalReferenceCosineCompactifiedCoefficient_mixedReferenceCosineFiveWidthWitness
      hepsilon m s i k]

/-- The remaining columns of the literal padded selected minor vanish. -/
theorem frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix_mixedReferenceCosineFiveWidthWitness_extra
    {epsilon : ℝ} (hepsilon : epsilon ≠ 0) (m s : ℕ) (i : Fin 5) (k : Fin m) :
    frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix
        (n := 5 + m) (r := 1 + s) (M := 1)
        (nonAmplitudeEnvironmentTuple (5 + m) (1 + s)
          (mixedReferenceCosineFiveWidthWitnessSample m s epsilon))
        (nonAmplitudeEnvironmentCompactifiedChordSection (5 + m) (1 + s) 1 (-1)
          (nonAmplitudeEnvironmentTuple (5 + m) (1 + s)
            (mixedReferenceCosineFiveWidthWitnessSample m s epsilon)))
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection (5 + m) (1 + s) 1
          (-1)
          (nonAmplitudeEnvironmentTuple (5 + m) (1 + s)
            (mixedReferenceCosineFiveWidthWitnessSample m s epsilon)))
        (Fin.castAdd m) i (Fin.natAdd 5 k) = 0 := by
  unfold frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix
  simp only [Matrix.submatrix_apply, id_eq]
  rw [frozenHiddenTaylorConditionalAllCosineResidualAnalysisMatrix_apply_eq_compactifiedCoefficient,
    frozenHiddenTaylorConditionalReferenceCosineCompactifiedCoefficient_mixedReferenceCosineFiveWidthWitness_extra
      hepsilon m s i k]

/-- The literal padded five-row Gram is the scalar rescaling of the bounded
five-by-five coefficient Gram. -/
theorem frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram_mixedReferenceCosineFiveWidthWitness
    {epsilon : ℝ} (hepsilon : epsilon ≠ 0) (m s : ℕ) :
    frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
        (n := 5 + m) (r := 1 + s) (M := 1)
        (nonAmplitudeEnvironmentTuple (5 + m) (1 + s)
          (mixedReferenceCosineFiveWidthWitnessSample m s epsilon))
        (nonAmplitudeEnvironmentCompactifiedChordSection (5 + m) (1 + s) 1 (-1)
          (nonAmplitudeEnvironmentTuple (5 + m) (1 + s)
            (mixedReferenceCosineFiveWidthWitnessSample m s epsilon)))
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection (5 + m) (1 + s) 1
          (-1)
          (nonAmplitudeEnvironmentTuple (5 + m) (1 + s)
            (mixedReferenceCosineFiveWidthWitnessSample m s epsilon)))
        (Fin.castAdd m) =
      (mixedReferenceCosineFiveWidthRawCoefficientScalar m epsilon ^ 2) •
        (mixedReferenceCosineFiveInnerCoefficientMatrix epsilon *
          (mixedReferenceCosineFiveInnerCoefficientMatrix epsilon).transpose) := by
  unfold frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
  exact fiveByWidth_rowGram_eq_of_castAdd_and_natAdd m _ _ _
    (fun i k ↦
      frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix_mixedReferenceCosineFiveWidthWitness_castAdd
        hepsilon m s i k)
    (fun i k ↦
      frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix_mixedReferenceCosineFiveWidthWitness_extra
        hepsilon m s i k)

/-- The padded scalar does not vanish under the same positive small-scale
condition as the width-five witness. -/
theorem mixedReferenceCosineFiveWidthRawCoefficientScalar_ne_zero
    {epsilon : ℝ} (m : ℕ) (hepsilon : 0 < epsilon) (hepsilon_small : epsilon < Real.pi / 4) :
    mixedReferenceCosineFiveWidthRawCoefficientScalar m epsilon ≠ 0 := by
  have hsqrt_three : Real.sqrt (1 / 3 : ℝ) ≠ 0 :=
    (Real.sqrt_pos.2 (by norm_num)).ne'
  have hsqrt_width : Real.sqrt ((5 + m : ℕ) : ℝ) ≠ 0 :=
    (Real.sqrt_pos.2 (by positivity)).ne'
  unfold mixedReferenceCosineFiveWidthRawCoefficientScalar
  apply mul_ne_zero
  · apply mul_ne_zero
    · exact mul_ne_zero hsqrt_three (inv_ne_zero hsqrt_width)
    · exact inv_ne_zero hsqrt_width
  · exact (mixedReferenceCosineFiveChordScalar_pos hepsilon hepsilon_small).ne'

/-- The anchor API sees the same five active columns as the literal padded
minor.  Reassembly makes this an exact identity, rather than a comparison
with a complementary-row approximation. -/
theorem frozenHiddenTaylorConditionalReferenceCosineAnchorEntry_mixedReferenceCosineFiveWidthWitness
    {epsilon : ℝ} (hepsilon : epsilon ≠ 0) (m s : ℕ) (i k : Fin 5) :
    frozenHiddenTaylorConditionalReferenceCosineAnchorEntry (M := 1)
        (mixedReferenceCosineFiveWidthWitnessEnvironment m s epsilon)
        (mixedReferenceCosineFiveWidthAnchorSet m)
        (mixedReferenceCosineFiveWidthWitnessAnchorRows m s epsilon) 1 (-1)
        (Fin.castAdd m) i (mixedReferenceCosineFiveWidthAnchorEquiv m k) =
      mixedReferenceCosineFiveWidthRawCoefficientScalar m epsilon *
        mixedReferenceCosineFiveInnerCoefficientMatrix epsilon i k := by
  unfold mixedReferenceCosineFiveWidthWitnessEnvironment
    mixedReferenceCosineFiveWidthWitnessAnchorRows
  rw [← frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix_assemble_eq_anchorEntry
    (M := 1)
    (outerFeatureMatrixEnvironmentTuple (5 + m) (1 + s)
      (mixedReferenceCosineFiveWidthWitnessSample m s epsilon))
    (mixedReferenceCosineFiveWidthAnchorSet m)
    (initializationOuterFeatureAnchorRows (5 + m) (1 + s)
      (mixedReferenceCosineFiveWidthAnchorSet m)
      (mixedReferenceCosineFiveWidthWitnessSample m s epsilon))
    (initializationOuterFeatureRemainderRows (5 + m) (1 + s)
      (mixedReferenceCosineFiveWidthAnchorSet m)
      (mixedReferenceCosineFiveWidthWitnessSample m s epsilon)) 1 (-1) (Fin.castAdd m)
    (fun l ↦ Fin.castAdd_mem_mixedReferenceCosineFiveWidthAnchorSet m l) i
    (mixedReferenceCosineFiveWidthAnchorEquiv m k)]
  rw [mixedReferenceCosineFiveWidthAnchorEquiv_apply]
  simpa only [outerFeatureMatrixReassembly_anchorRemainder_rows_eq] using
    frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix_mixedReferenceCosineFiveWidthWitness_castAdd
      hepsilon m s i k

/-- Reindexing the exposed anchor columns by `Fin 5` recovers the explicit
mixed coefficient matrix, with its literal width normalization. -/
theorem frozenHiddenTaylorConditionalReferenceCosineAnchorColumnMatrix_mixedReferenceCosineFiveWidthWitness
    {epsilon : ℝ} (hepsilon : epsilon ≠ 0) (m s : ℕ) :
    (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnMatrix (M := 1)
        (mixedReferenceCosineFiveWidthWitnessEnvironment m s epsilon)
        (mixedReferenceCosineFiveWidthAnchorSet m)
        (mixedReferenceCosineFiveWidthWitnessAnchorRows m s epsilon) 1 (-1)
        (Fin.castAdd m)).submatrix id (mixedReferenceCosineFiveWidthAnchorEquiv m) =
      mixedReferenceCosineFiveWidthRawCoefficientScalar m epsilon •
        mixedReferenceCosineFiveInnerCoefficientMatrix epsilon := by
  ext i k
  simpa only [frozenHiddenTaylorConditionalReferenceCosineAnchorColumnMatrix,
    Matrix.submatrix_apply, id_eq, Matrix.smul_apply, smul_eq_mul] using
    frozenHiddenTaylorConditionalReferenceCosineAnchorEntry_mixedReferenceCosineFiveWidthWitness
      hepsilon m s i k

/-- The exposed anchor Gram at the padded witness is the exact rescaling of
the bounded mixed coefficient Gram. -/
theorem frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram_mixedReferenceCosineFiveWidthWitness
    {epsilon : ℝ} (hepsilon : epsilon ≠ 0) (m s : ℕ) :
    frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram (M := 1)
        (mixedReferenceCosineFiveWidthWitnessEnvironment m s epsilon)
        (mixedReferenceCosineFiveWidthAnchorSet m)
        (mixedReferenceCosineFiveWidthWitnessAnchorRows m s epsilon) 1 (-1)
        (Fin.castAdd m) =
      (mixedReferenceCosineFiveWidthRawCoefficientScalar m epsilon ^ 2) •
        (mixedReferenceCosineFiveInnerCoefficientMatrix epsilon *
          (mixedReferenceCosineFiveInnerCoefficientMatrix epsilon).transpose) := by
  unfold frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram
  exact fiveByFive_rowGram_eq_of_equiv_entrywise (mixedReferenceCosineFiveWidthAnchorEquiv m)
    _ _ _ (fun i k ↦
      frozenHiddenTaylorConditionalReferenceCosineAnchorEntry_mixedReferenceCosineFiveWidthWitness
        hepsilon m s i k)

/-- The anchor-column determinant is strictly positive at the padded mixed
witness whenever the bounded coefficient matrix is nonsingular. -/
theorem det_frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram_mixedReferenceCosineFiveWidthWitness_pos
    {epsilon : ℝ} (m s : ℕ) (hepsilon : 0 < epsilon)
    (hepsilon_small : epsilon < Real.pi / 4)
    (hcoefficient : (mixedReferenceCosineFiveInnerCoefficientMatrix epsilon).det ≠ 0) :
    0 < (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram (M := 1)
      (mixedReferenceCosineFiveWidthWitnessEnvironment m s epsilon)
      (mixedReferenceCosineFiveWidthAnchorSet m)
      (mixedReferenceCosineFiveWidthWitnessAnchorRows m s epsilon) 1 (-1)
      (Fin.castAdd m)).det := by
  rw [frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram_mixedReferenceCosineFiveWidthWitness
    (ne_of_gt hepsilon) m s, Matrix.det_smul, Matrix.det_mul, Matrix.det_transpose]
  exact mul_pos
    (pow_pos (sq_pos_of_ne_zero
      (mixedReferenceCosineFiveWidthRawCoefficientScalar_ne_zero m hepsilon hepsilon_small)) _)
    (mul_self_pos.mpr hcoefficient)

/-- A nonsingular bounded coefficient matrix gives a positive literal padded
five-row Gram determinant. -/
theorem det_frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram_mixedReferenceCosineFiveWidthWitness_pos
    {epsilon : ℝ} (m s : ℕ) (hepsilon : 0 < epsilon)
    (hepsilon_small : epsilon < Real.pi / 4)
    (hcoefficient : (mixedReferenceCosineFiveInnerCoefficientMatrix epsilon).det ≠ 0) :
    0 < (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
      (n := 5 + m) (r := 1 + s) (M := 1)
      (nonAmplitudeEnvironmentTuple (5 + m) (1 + s)
        (mixedReferenceCosineFiveWidthWitnessSample m s epsilon))
      (nonAmplitudeEnvironmentCompactifiedChordSection (5 + m) (1 + s) 1 (-1)
        (nonAmplitudeEnvironmentTuple (5 + m) (1 + s)
          (mixedReferenceCosineFiveWidthWitnessSample m s epsilon)))
      (continuous_nonAmplitudeEnvironmentCompactifiedChordSection (5 + m) (1 + s) 1 (-1)
        (nonAmplitudeEnvironmentTuple (5 + m) (1 + s)
          (mixedReferenceCosineFiveWidthWitnessSample m s epsilon)))
      (Fin.castAdd m)).det := by
  rw [frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram_mixedReferenceCosineFiveWidthWitness
    (ne_of_gt hepsilon) m s, Matrix.det_smul, Matrix.det_mul, Matrix.det_transpose]
  exact mul_pos
    (pow_pos (sq_pos_of_ne_zero
      (mixedReferenceCosineFiveWidthRawCoefficientScalar_ne_zero m hepsilon hepsilon_small)) _)
    (mul_self_pos.mpr hcoefficient)

/-- At every padded width and rank, one positive inner scale gives a positive
literal reference-cosine five-row minor.  The result is existential and does
not assert a uniform probability for the resulting neighborhood. -/
theorem exists_mixedReferenceCosineFiveWidthWitness_positive_literal_minor (m s : ℕ) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ epsilon < Real.pi / 4 ∧
      epsilon + Real.pi / 4 < 1 ∧
        0 < (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
          (n := 5 + m) (r := 1 + s) (M := 1)
          (nonAmplitudeEnvironmentTuple (5 + m) (1 + s)
            (mixedReferenceCosineFiveWidthWitnessSample m s epsilon))
          (nonAmplitudeEnvironmentCompactifiedChordSection (5 + m) (1 + s) 1 (-1)
            (nonAmplitudeEnvironmentTuple (5 + m) (1 + s)
              (mixedReferenceCosineFiveWidthWitnessSample m s epsilon)))
          (continuous_nonAmplitudeEnvironmentCompactifiedChordSection (5 + m) (1 + s) 1 (-1)
            (nonAmplitudeEnvironmentTuple (5 + m) (1 + s)
              (mixedReferenceCosineFiveWidthWitnessSample m s epsilon)))
          (Fin.castAdd m)).det := by
  obtain ⟨epsilon, hepsilon, hepsilon_small, hepsilon_phase, hcoefficient⟩ :=
    exists_mixedReferenceCosineFiveInnerCoefficientMatrix_det_ne_zero
  refine ⟨epsilon, hepsilon, hepsilon_small, hepsilon_phase, ?_⟩
  exact
    det_frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram_mixedReferenceCosineFiveWidthWitness_pos
      m s hepsilon hepsilon_small hcoefficient

/-- All padded inner-frequency coordinates lie in the support interior at the
positive scales selected above. -/
theorem mixedReferenceCosineFiveWidthWitnessSample_innerFrequency_mem_Ioo
    {epsilon : ℝ} (m s : ℕ) (hepsilon : 0 < epsilon) (hepsilon_small : epsilon < 1) :
    ∀ input, mixedReferenceCosineFiveWidthWitnessSample m s epsilon (.innerFrequency input) ∈
      Set.Ioo (-1 : ℝ) 1 := by
  intro input
  change epsilon ∈ Set.Ioo (-1 : ℝ) 1
  constructor <;> linarith

/-- All padded inner phases lie in the support interior at the scales used for
the mixed witness. -/
theorem mixedReferenceCosineFiveWidthWitnessSample_innerPhase_mem_Ioo
    {epsilon : ℝ} (m s : ℕ) (hepsilon : 0 < epsilon)
    (hepsilon_phase : epsilon + Real.pi / 4 < 1) :
    ∀ input, mixedReferenceCosineFiveWidthWitnessSample m s epsilon (.innerPhase input) ∈
      Set.Ioo (-1 : ℝ) 1 := by
  intro input
  change Real.pi / 4 + epsilon ∈ Set.Ioo (-1 : ℝ) 1
  constructor <;> nlinarith [Real.pi_pos]

/-- The active mixed phases and zero padded phases all lie strictly inside
the initialized outer-bias support. -/
theorem mixedReferenceCosineFiveWidthWitnessSample_outerBias_mem_Ioo
    (m s : ℕ) (epsilon : ℝ) :
    ∀ row, mixedReferenceCosineFiveWidthWitnessSample m s epsilon (.outerBias row) ∈
      Set.Ioo (-Real.pi) Real.pi := by
  have hquarter : -Real.pi < Real.pi / 4 ∧ Real.pi / 4 < Real.pi := by
    constructor <;> nlinarith [Real.pi_pos]
  have hhalf : -Real.pi < Real.pi / 2 ∧ Real.pi / 2 < Real.pi := by
    constructor <;> nlinarith [Real.pi_pos]
  have hzero : -Real.pi < 0 ∧ 0 < Real.pi := by
    constructor <;> linarith [Real.pi_pos]
  intro row
  refine Fin.addCases ?_ ?_ row
  · intro active
    fin_cases active
    · simpa [mixedReferenceCosineFiveWidthWitnessSample,
        mixedReferenceCosineFiveOuterPhase] using hquarter
    · simpa [mixedReferenceCosineFiveWidthWitnessSample,
        mixedReferenceCosineFiveOuterPhase] using hzero
    · simpa [mixedReferenceCosineFiveWidthWitnessSample,
        mixedReferenceCosineFiveOuterPhase] using hhalf
    · simpa [mixedReferenceCosineFiveWidthWitnessSample,
        mixedReferenceCosineFiveOuterPhase] using hzero
    · simpa [mixedReferenceCosineFiveWidthWitnessSample,
        mixedReferenceCosineFiveOuterPhase] using hhalf
  · intro extra
    simpa [mixedReferenceCosineFiveWidthWitnessSample,
      mixedReferenceCosineFiveOuterPhase] using hzero

/-- The padded witness environment has all inner frequencies in the support
interior required by the anchor witness theorem. -/
theorem mixedReferenceCosineFiveWidthWitnessEnvironment_innerFrequency_mem_Ioo
    {epsilon : ℝ} (m s : ℕ) (hepsilon : 0 < epsilon) (hepsilon_small : epsilon < 1) :
    ∀ j, mixedReferenceCosineFiveWidthWitnessEnvironment m s epsilon
      ⟨.innerFrequency j, by
        simp [initializationOuterFeatureCoordinates, initializationOuterBiasCoordinates,
          initializationOuterWeightCoordinates]⟩ ∈ Set.Ioo (-1 : ℝ) 1 := by
  intro j
  change mixedReferenceCosineFiveWidthWitnessSample m s epsilon (.innerFrequency j) ∈
    Set.Ioo (-1 : ℝ) 1
  exact mixedReferenceCosineFiveWidthWitnessSample_innerFrequency_mem_Ioo m s hepsilon
    hepsilon_small j

/-- The padded witness environment has all inner phases in the support
interior required by the anchor witness theorem. -/
theorem mixedReferenceCosineFiveWidthWitnessEnvironment_innerPhase_mem_Ioo
    {epsilon : ℝ} (m s : ℕ) (hepsilon : 0 < epsilon)
    (hepsilon_phase : epsilon + Real.pi / 4 < 1) :
    ∀ j, mixedReferenceCosineFiveWidthWitnessEnvironment m s epsilon
      ⟨.innerPhase j, by
        simp [initializationOuterFeatureCoordinates, initializationOuterBiasCoordinates,
          initializationOuterWeightCoordinates]⟩ ∈ Set.Ioo (-1 : ℝ) 1 := by
  intro j
  change mixedReferenceCosineFiveWidthWitnessSample m s epsilon (.innerPhase j) ∈
    Set.Ioo (-1 : ℝ) 1
  exact mixedReferenceCosineFiveWidthWitnessSample_innerPhase_mem_Ioo m s hepsilon
    hepsilon_phase j

/-- Every exposed anchor phase of the padded witness is in the interior of
the full-period outer-bias support. -/
theorem mixedReferenceCosineFiveWidthWitnessAnchorRows_phase_mem_Ioo
    (m s : ℕ) (epsilon : ℝ) :
    ∀ k, (mixedReferenceCosineFiveWidthWitnessAnchorRows m s epsilon k).1 ∈
      Set.Ioo (-Real.pi) Real.pi := by
  intro k
  change mixedReferenceCosineFiveWidthWitnessSample m s epsilon (.outerBias (k : Fin (5 + m))) ∈
    Set.Ioo (-Real.pi) Real.pi
  exact mixedReferenceCosineFiveWidthWitnessSample_outerBias_mem_Ioo m s epsilon k

/-- The padded mixed witness gives a positive-probability exposed anchor
margin at every fixed width and rank.  This qualitative result does not give
a width-uniform lower bound on its probability. -/
theorem exists_pos_measure_mixedReferenceCosineFiveWidthAnchorColumnMarginEvent
    (m s : ℕ) :
    ∃ a : ℝ, 0 < a ∧ 0 <
      ((initializationProbabilitySpace (5 + m) (1 + s) :
        Measure (InitializationCoordinate (5 + m) (1 + s) → ℝ)).map
        (initializationOuterFeatureEnvironmentAnchorMap (5 + m) (1 + s)
          (mixedReferenceCosineFiveWidthAnchorSet m)))
        (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGramMarginEvent
          (n := 5 + m) (r := 1 + s) (M := 1)
          (mixedReferenceCosineFiveWidthAnchorSet m) 1 (-1) a (Fin.castAdd m)) := by
  obtain ⟨epsilon, hepsilon, hepsilon_small, hepsilon_phase, hcoefficient⟩ :=
    exists_mixedReferenceCosineFiveInnerCoefficientMatrix_det_ne_zero
  have hepsilon_one : epsilon < 1 := by
    nlinarith [hepsilon_small, Real.pi_lt_four]
  exact exists_pos_measure_anchorColumnMarginEvent_of_interior_det_witness
    (n := 5 + m) (r := 1 + s) (M := 1)
    (e := mixedReferenceCosineFiveWidthWitnessEnvironment m s epsilon)
    (anchor := mixedReferenceCosineFiveWidthWitnessAnchorRows m s epsilon)
    (by omega) (by omega) (mixedReferenceCosineFiveWidthAnchorSet m) 1 (-1) (Fin.castAdd m)
    (mixedReferenceCosineFiveWidthWitnessEnvironment_innerFrequency_mem_Ioo m s hepsilon
      hepsilon_one)
    (mixedReferenceCosineFiveWidthWitnessEnvironment_innerPhase_mem_Ioo m s hepsilon
      hepsilon_phase)
    (mixedReferenceCosineFiveWidthWitnessAnchorRows_phase_mem_Ioo m s epsilon)
    (det_frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram_mixedReferenceCosineFiveWidthWitness_pos
      m s hepsilon hepsilon_small hcoefficient)

/-- Every padded width and rank has one compact positive-mass adaptive-minor
base set.  Its mass may depend on the width and rank, so this is only the
qualitative starting point for a later uniform tail theorem. -/
theorem exists_pos_measure_compact_mixedReferenceCosineFiveWidthAdaptiveMinorEvent
    (m s : ℕ) :
    ∃ delta > 0, ∃ K : Set (NonAmplitudeEnvironment (5 + m) (1 + s)), IsCompact K ∧
      0 < ((initializationProbabilitySpace (5 + m) (1 + s) :
        Measure (InitializationCoordinate (5 + m) (1 + s) → ℝ)).map
          (nonAmplitudeEnvironmentTuple (5 + m) (1 + s))) K ∧
      K ⊆ frozenHiddenTaylorConditionalReferenceCosineAdaptiveFiveRowMinorDetEvent
        (n := 5 + m) (r := 1 + s) (M := 1) 1 (-1) delta := by
  obtain ⟨epsilon, hepsilon, hepsilon_small, hepsilon_phase, hminor⟩ :=
    exists_mixedReferenceCosineFiveWidthWitness_positive_literal_minor m s
  have hepsilon_one : epsilon < 1 := by
    nlinarith [hepsilon_small, Real.pi_lt_four]
  apply exists_pos_measure_compact_map_adaptiveFiveRowMinorDetEvent_of_interior_positive_minor
    (n := 5 + m) (r := 1 + s) (M := 1) (by omega) (by omega) 1 (-1)
  · exact mixedReferenceCosineFiveWidthWitnessSample_innerFrequency_mem_Ioo m s hepsilon
      hepsilon_one
  · exact mixedReferenceCosineFiveWidthWitnessSample_innerPhase_mem_Ioo m s hepsilon
      hepsilon_phase
  · exact mixedReferenceCosineFiveWidthWitnessSample_outerBias_mem_Ioo m s epsilon
  · refine ⟨Fin.castAdd m, Fin.castAdd_injective 5 m, hminor⟩

/-- At every fixed padded width and rank, the mixed witness supplies the
compact base event consumed by the common-energy band reduction.  The
unresolved compact-complement term is retained literally, so this is not a
width-uniform lower-tail estimate. -/
theorem exists_mixedReferenceCosineFiveWidth_compactCommonEnergyBandTail
    (m s : ℕ) (target : RealTrigPolynomial)
    {covarianceRadius biasCap envelopeRadius q u amplitudeCap radius : ℝ}
    (hcovarianceRadius : 0 < covarianceRadius) (hbiasCap : 0 ≤ biasCap)
    (henvelopeRadius : 0 < envelopeRadius) (hu : 0 ≤ u)
    (hbudget : q + covarianceRadius *
      (biasCap + target.coefficientSum + envelopeRadius) ^ 2 ≤ u ^ 2 / 3)
    (hamplitudeCap : 0 ≤ amplitudeCap) (hradius : 0 < radius) :
    ∃ delta > 0, ∃ K : Set (NonAmplitudeEnvironment (5 + m) (1 + s)),
      IsCompact K ∧
      0 < ((initializationProbabilitySpace (5 + m) (1 + s) :
        Measure (InitializationCoordinate (5 + m) (1 + s) → ℝ)).map
          (nonAmplitudeEnvironmentTuple (5 + m) (1 + s))) K ∧
      ∀ sigma : ℝ, 0 < sigma → sigma ^ 2 ≤ delta / (5 / ((5 + m : ℕ) : ℝ)) ^ 4 →
        (initializationProbabilitySpace (5 + m) (1 + s) :
          Measure (InitializationCoordinate (5 + m) (1 + s) → ℝ))
          ((fun z ↦
            (outerWeightMatrixEnvironmentTuple (5 + m) (1 + s) z,
              (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
                (5 + m) (1 + s) 1 z).fst)) ⁻¹'
            (initializationEnvironmentDependentFrozenCommonSectionEnergyBandEvent
              (5 + m) (1 + s) 1 target.eval
              (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily
                (5 + m) (1 + s) 5 1 (-1)) q
              (amplitudeCap ^ 2 * (biasCap + target.coefficientSum + radius) ^ 2)))ᶜ ≤
          (((initializationProbabilitySpace (5 + m) (1 + s) :
            Measure (InitializationCoordinate (5 + m) (1 + s) → ℝ)).map
              (nonAmplitudeEnvironmentTuple (5 + m) (1 + s))) Kᶜ +
            ENNReal.ofReal (2 * Real.exp
              (-biasCap ^ 2 / (2 * (trainableVariance (5 + m) : ℝ)))) +
              (ENNReal.ofReal (((2 / 9 : ℝ) * ((5 + m : ℕ) : ℝ)⁻¹) /
                  covarianceRadius ^ 2) +
                ENNReal.ofReal ((1 / 3 : ℝ) / envelopeRadius ^ 2) +
                (ENNReal.ofReal ((Real.sqrt (2 * Real.pi) * sigma)⁻¹) *
                  ENNReal.ofReal (2 * u)) ^ 5)) +
            (ENNReal.ofReal (2 * Real.exp
                (-biasCap ^ 2 / (2 * (trainableVariance (5 + m) : ℝ)))) +
              ENNReal.ofReal (∑ _k : Fin (5 + m),
                2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ)))) +
              ENNReal.ofReal ((1 / 3 : ℝ) / radius ^ 2)) := by
  obtain ⟨delta0, hdelta0, K, hK, hmass, hsubset⟩ :=
    exists_pos_measure_compact_mixedReferenceCosineFiveWidthAdaptiveMinorEvent m s
  have hKne : K.Nonempty := by
    by_contra hKempty
    rw [Set.not_nonempty_iff_eq_empty.mp hKempty] at hmass
    simpa using hmass
  have hdet : ∀ e ∈ K, ∃ rows : Fin 5 → Fin (5 + m), Function.Injective rows ∧
      0 < (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
        (n := 5 + m) (r := 1 + s) (M := 1) e
        (nonAmplitudeEnvironmentCompactifiedChordSection (5 + m) (1 + s) 1 (-1) e)
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection (5 + m) (1 + s) 1 (-1) e)
        rows).det := by
    intro e he
    rcases hsubset he with ⟨rows, hrows, hfloor⟩
    exact ⟨rows, hrows, hdelta0.trans_le hfloor⟩
  obtain ⟨delta, hdelta, htail⟩ :=
    exists_pos_measure_preimage_compactifiedChordCommonEnergyBand_of_compact_rank
      (n := 5 + m) (r := 1 + s) (M := 1) (by omega) target 1 (-1) K hK hKne hdet
      hcovarianceRadius hbiasCap henvelopeRadius hu hbudget hamplitudeCap hradius
  exact ⟨delta, hdelta, K, hK, hmass, htail⟩

end

end MMNNTrain
