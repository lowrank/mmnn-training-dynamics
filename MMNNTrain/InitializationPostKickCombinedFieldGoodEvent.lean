import MMNNTrain.InitializationPostKickFirstFieldScheduledUniformTail
import MMNNTrain.InitializationPostKickMatrixFieldScheduledUniformTail

/-!
# A common initialized first- and matrix-field event

The two scheduled whole-ball Gaussian tails are combined into one measurable
event. On this event both derivative fields are bounded at every hidden site
in the manuscript ball, including sites selected after initialization.
-/

namespace MMNNTrain

open Filter Topology MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The initialized first-field projection is continuous in the finite
initialization sample when site and direction are fixed. -/
private theorem continuous_postKickFirstField_initializationSample
    {n r : ℕ} (z u : Fin r → ℝ) :
    Continuous (fun sample : InitializationCoordinate n r → ℝ ↦
      postKickAnchoredResponseProjection
        (decodeInitialization sample).1.outerWeight
        (decodeInitialization sample).1.outerBias z u
        (initializationOutputAmplitudeVector n r sample)) := by
  change Continuous (fun sample : InitializationCoordinate n r → ℝ ↦
    ∑ k : Fin n,
      ((∑ i : Fin r, u i * sample (.outerWeight k i)) *
        Real.cos (sample (.outerBias k) +
          ∑ i : Fin r, sample (.outerWeight k i) * z i)) *
        sample (.outputAmplitude k))
  fun_prop

/-- The initialized sine-matrix projection is continuous in the sample. -/
private theorem continuous_postKickMatrixField_initializationSample
    {n r : ℕ} (z u : Fin r → ℝ) :
    Continuous (fun sample : InitializationCoordinate n r → ℝ ↦
      postKickAnchoredMatrixFieldQuadratic
        (decodeInitialization sample).1.outerWeight
        (decodeInitialization sample).1.outerBias z u
        (initializationOutputAmplitudeVector n r sample)) := by
  change Continuous (fun sample : InitializationCoordinate n r → ℝ ↦
    ∑ k : Fin n,
      ((∑ i : Fin r, u i * sample (.outerWeight k i)) ^ 2 *
        Real.sin (sample (.outerBias k) +
          ∑ i : Fin r, sample (.outerWeight k i) * z i)) *
        sample (.outputAmplitude k))
  fun_prop

/-- The existential first-field failure event is open: each fixed test gives
an open strict-inequality event, and arbitrary unions preserve openness. -/
theorem isOpen_initializationPostKickFirstFieldBallBadEvent
    (n r : ℕ) (radius T H : ℝ) :
    IsOpen (initializationPostKickFirstFieldBallBadEvent n r radius T H) := by
  let Z : Set (Fin r → ℝ) := {z | ∑ i, z i ^ 2 ≤ radius ^ 2}
  let U : Set (Fin r → ℝ) := {u | ∑ i, u i ^ 2 = 1}
  have hrepr : initializationPostKickFirstFieldBallBadEvent n r radius T H =
      ⋃ z : Z, ⋃ u : U,
        {sample : InitializationCoordinate n r → ℝ |
          T + H < |postKickAnchoredResponseProjection
            (decodeInitialization sample).1.outerWeight
            (decodeInitialization sample).1.outerBias z.1 u.1
            (initializationOutputAmplitudeVector n r sample)|} := by
    ext sample
    constructor
    · rintro ⟨z, u, hz, hu, hbad⟩
      exact Set.mem_iUnion.mpr ⟨⟨z, hz⟩,
        Set.mem_iUnion.mpr ⟨⟨u, hu⟩, hbad⟩⟩
    · intro hbad
      rcases Set.mem_iUnion.mp hbad with ⟨z, hbad⟩
      rcases Set.mem_iUnion.mp hbad with ⟨u, hbad⟩
      exact ⟨z.1, u.1, z.2, u.2, hbad⟩
  rw [hrepr]
  apply isOpen_iUnion
  intro z
  apply isOpen_iUnion
  intro u
  exact isOpen_lt continuous_const
    (continuous_abs.comp (continuous_postKickFirstField_initializationSample z.1 u.1))

/-- The corresponding initialized matrix-field failure event is open. -/
theorem isOpen_initializationPostKickMatrixFieldBallBadEvent
    (n r : ℕ) (radius T H : ℝ) :
    IsOpen (initializationPostKickMatrixFieldBallBadEvent n r radius T H) := by
  let Z : Set (Fin r → ℝ) := {z | ∑ i, z i ^ 2 ≤ radius ^ 2}
  let U : Set (Fin r → ℝ) := {u | ∑ i, u i ^ 2 = 1}
  have hrepr : initializationPostKickMatrixFieldBallBadEvent n r radius T H =
      ⋃ z : Z, ⋃ u : U,
        {sample : InitializationCoordinate n r → ℝ |
          T + H < |postKickAnchoredMatrixFieldQuadratic
            (decodeInitialization sample).1.outerWeight
            (decodeInitialization sample).1.outerBias z.1 u.1
            (initializationOutputAmplitudeVector n r sample)|} := by
    ext sample
    constructor
    · rintro ⟨z, u, hz, hu, hbad⟩
      exact Set.mem_iUnion.mpr ⟨⟨z, hz⟩,
        Set.mem_iUnion.mpr ⟨⟨u, hu⟩, hbad⟩⟩
    · intro hbad
      rcases Set.mem_iUnion.mp hbad with ⟨z, hbad⟩
      rcases Set.mem_iUnion.mp hbad with ⟨u, hbad⟩
      exact ⟨z.1, u.1, z.2, u.2, hbad⟩
  rw [hrepr]
  apply isOpen_iUnion
  intro z
  apply isOpen_iUnion
  intro u
  exact isOpen_lt continuous_const
    (continuous_abs.comp (continuous_postKickMatrixField_initializationSample z.1 u.1))

/-- One measurable event on which both initialized derivative fields obey
their whole-ball bounds. -/
def initializationPostKickCombinedFieldGoodEvent (n r : ℕ)
    (radius Tfirst Tmatrix H : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  (initializationPostKickFirstFieldBallBadEvent n r radius Tfirst H)ᶜ ∩
    (initializationPostKickMatrixFieldBallBadEvent n r radius Tmatrix H)ᶜ

theorem measurableSet_initializationPostKickCombinedFieldGoodEvent
    (n r : ℕ) (radius Tfirst Tmatrix H : ℝ) :
    MeasurableSet (initializationPostKickCombinedFieldGoodEvent
      n r radius Tfirst Tmatrix H) := by
  exact (isOpen_initializationPostKickFirstFieldBallBadEvent
    n r radius Tfirst H).measurableSet.compl.inter
      (isOpen_initializationPostKickMatrixFieldBallBadEvent
        n r radius Tmatrix H).measurableSet.compl

/-- The common event directly supplies the two pointwise derivative caps
required by a later Hessian estimate. -/
theorem initializationPostKickCombinedFieldGoodEvent_bounds
    {n r : ℕ} {radius Tfirst Tmatrix H : ℝ}
    {sample : InitializationCoordinate n r → ℝ}
    (hgood : sample ∈ initializationPostKickCombinedFieldGoodEvent
      n r radius Tfirst Tmatrix H)
    (z u : Fin r → ℝ) (hz : ∑ i, z i ^ 2 ≤ radius ^ 2)
    (hu : ∑ i, u i ^ 2 = 1) :
    |postKickAnchoredResponseProjection
      (decodeInitialization sample).1.outerWeight
      (decodeInitialization sample).1.outerBias z u
      (initializationOutputAmplitudeVector n r sample)| ≤ Tfirst + H ∧
    |postKickAnchoredMatrixFieldQuadratic
      (decodeInitialization sample).1.outerWeight
      (decodeInitialization sample).1.outerBias z u
      (initializationOutputAmplitudeVector n r sample)| ≤ Tmatrix + H := by
  change sample ∉ initializationPostKickFirstFieldBallBadEvent n r radius Tfirst H ∧
    sample ∉ initializationPostKickMatrixFieldBallBadEvent n r radius Tmatrix H at hgood
  constructor
  · exact le_of_not_gt fun hbad ↦ hgood.1 ⟨z, u, hz, hu, hbad⟩
  · exact le_of_not_gt fun hbad ↦ hgood.2 ⟨z, u, hz, hu, hbad⟩

/-- The common event uses the manuscript logarithmic hidden rank and the
separately calibrated Gaussian thresholds for the first and matrix fields. -/
def initializationPostKickCombinedFieldScheduledGoodEvent
    (R D : ℝ) (n : ℕ) :
    Set (InitializationCoordinate n (logarithmicHiddenRank R n) → ℝ) :=
  initializationPostKickCombinedFieldGoodEvent n (logarithmicHiddenRank R n)
    (2 * (n : ℝ) ^ 5)
    (postKickFirstFieldGaussianGridThreshold n D)
    (postKickMatrixFieldGaussianGridThreshold n (logarithmicHiddenRank R n) D)
    (1 / (n : ℝ))

theorem measurableSet_initializationPostKickCombinedFieldScheduledGoodEvent
    (R D : ℝ) (n : ℕ) :
    MeasurableSet (initializationPostKickCombinedFieldScheduledGoodEvent R D n) :=
  measurableSet_initializationPostKickCombinedFieldGoodEvent _ _ _ _ _ _

/-- Both initialized derivative fields satisfy their whole-ball caps outside
an explicit inverse-logarithmic exceptional event. -/
theorem eventually_initializationPostKickCombinedFieldScheduledGoodEvent_failure_le
    (R D : ℝ) (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      (initializationProbabilitySpace n (logarithmicHiddenRank R n) :
        Measure (InitializationCoordinate n (logarithmicHiddenRank R n) → ℝ)).real
        (initializationPostKickCombinedFieldScheduledGoodEvent R D n)ᶜ ≤
          12 * logarithmicTailTolerance n D := by
  have hfirst :=
    eventually_initializationPostKickFirstFieldBallBadEvent_measureReal_le_inverseLog
      R D hR hD
  have hmatrix :=
    eventually_initializationPostKickMatrixFieldBallBadEvent_measureReal_le_inverseLog
      R D hR hD
  filter_upwards [hfirst, hmatrix] with n hfirst hmatrix
  let r := logarithmicHiddenRank R n
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let q := logarithmicTailTolerance n D
  let first := initializationPostKickFirstFieldBallBadEvent n r
    (2 * (n : ℝ) ^ 5) (postKickFirstFieldGaussianGridThreshold n D) (1 / (n : ℝ))
  let matrix := initializationPostKickMatrixFieldBallBadEvent n r
    (2 * (n : ℝ) ^ 5) (postKickMatrixFieldGaussianGridThreshold n r D) (1 / (n : ℝ))
  have hf : μ.real first ≤ 6 * q := by
    simpa only [μ, first, r, q] using hfirst
  have hm : μ.real matrix ≤ 6 * q := by
    simpa only [μ, matrix, r, q] using hmatrix
  have hcompl : (initializationPostKickCombinedFieldScheduledGoodEvent R D n)ᶜ =
      first ∪ matrix := by
    simp only [initializationPostKickCombinedFieldScheduledGoodEvent,
      initializationPostKickCombinedFieldGoodEvent, compl_inter, compl_compl,
      first, matrix, r]
  change μ.real (initializationPostKickCombinedFieldScheduledGoodEvent R D n)ᶜ ≤
    12 * q
  rw [hcompl]
  calc
    μ.real (first ∪ matrix) ≤ μ.real first + μ.real matrix := measureReal_union_le _ _
    _ ≤ 6 * q + 6 * q := add_le_add hf hm
    _ = 12 * q := by ring

/-- The scheduled bridge for `prop: regularity ball`, consumed downstream by
`MMNNTrain.Paper.RegularityBall`. It combines the first- and matrix-field
caps with the concrete row-energy and all-direction fourth-moment event. -/
def initializationPostKickRegularityBallScheduledGoodEvent
    (R D : ℝ) (n : ℕ) :
    Set (InitializationCoordinate n (logarithmicHiddenRank R n) → ℝ) :=
  initializationPostKickCombinedFieldScheduledGoodEvent R D n ∩
    initializationOuterRowFourthConcreteGoodEvent n (logarithmicHiddenRank R n)

theorem measurableSet_initializationPostKickRegularityBallScheduledGoodEvent
    (R D : ℝ) (n : ℕ) :
    MeasurableSet (initializationPostKickRegularityBallScheduledGoodEvent R D n) := by
  let r := logarithmicHiddenRank R n
  have hrow : MeasurableSet (initializationOuterRowFourthConcreteGoodEvent n r) := by
    have hX : Measurable (nonAmplitudeEnvironmentTuple n r) := by
      exact measurable_pi_lambda _ fun j ↦ measurable_pi_apply _
    rw [← outerRowFourthEnvironmentGoodEvent_preimage_eq]
    exact (measurableSet_outerRowFourthEnvironmentGoodEvent n r).preimage hX
  exact (measurableSet_initializationPostKickCombinedFieldScheduledGoodEvent R D n).inter hrow

/-- The complement of the regularity-ball bridge has the sum of the existing
`12 * logarithmicTailTolerance` field charge and `2 * logarithmicTailTolerance`
row/fourth charge. -/
theorem eventually_initializationPostKickRegularityBallScheduledGoodEvent_failure_le
    (R D : ℝ) (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      (initializationProbabilitySpace n (logarithmicHiddenRank R n) :
        Measure (InitializationCoordinate n (logarithmicHiddenRank R n) → ℝ)).real
        (initializationPostKickRegularityBallScheduledGoodEvent R D n)ᶜ ≤
          14 * logarithmicTailTolerance n D := by
  have hfields :=
    eventually_initializationPostKickCombinedFieldScheduledGoodEvent_failure_le
      R D hR hD
  have hrow :=
    eventually_outerRowFourthConcreteGoodEvent_failure_measureReal_le_two_inverseLog
      R D hR hD
  filter_upwards [hfields, hrow] with n hfields hrow
  let r := logarithmicHiddenRank R n
  let μ : Measure (InitializationCoordinate n r → ℝ) :=
    initializationProbabilitySpace n r
  let q := logarithmicTailTolerance n D
  have hfields' : μ.real (initializationPostKickCombinedFieldScheduledGoodEvent R D n)ᶜ ≤
      12 * q := by
    simpa only [μ, r, q, logarithmicTailTolerance] using hfields
  have hrow' : μ.real (initializationOuterRowFourthConcreteGoodEvent n r)ᶜ ≤
      2 * q := by
    simpa only [μ, r, q, logarithmicTailTolerance] using hrow
  have hcompl : (initializationPostKickRegularityBallScheduledGoodEvent R D n)ᶜ =
      (initializationPostKickCombinedFieldScheduledGoodEvent R D n)ᶜ ∪
        (initializationOuterRowFourthConcreteGoodEvent n (logarithmicHiddenRank R n))ᶜ := by
    change (initializationPostKickCombinedFieldScheduledGoodEvent R D n ∩
      initializationOuterRowFourthConcreteGoodEvent n (logarithmicHiddenRank R n))ᶜ = _
    rw [compl_inter]
  change μ.real (initializationPostKickRegularityBallScheduledGoodEvent R D n)ᶜ ≤
    14 * q
  rw [hcompl]
  calc
    μ.real ((initializationPostKickCombinedFieldScheduledGoodEvent R D n)ᶜ ∪
        (initializationOuterRowFourthConcreteGoodEvent n r)ᶜ) ≤
        μ.real (initializationPostKickCombinedFieldScheduledGoodEvent R D n)ᶜ +
          μ.real (initializationOuterRowFourthConcreteGoodEvent n r)ᶜ :=
      measureReal_union_le _ _
    _ ≤ 12 * q + 2 * q := add_le_add hfields' hrow'
    _ = 14 * q := by ring

/-- Membership splits into the two event premises used in `prop: regularity
ball`: the scheduled first/matrix-field event and the concrete outer-row
fourth-moment event consumed by `MMNNTrain.Paper.RegularityBall`. -/
theorem initializationPostKickRegularityBallScheduledGoodEvent_elim
    {R D : ℝ} {n : ℕ}
    {sample : InitializationCoordinate n (logarithmicHiddenRank R n) → ℝ}
    (hgood : sample ∈ initializationPostKickRegularityBallScheduledGoodEvent R D n) :
    sample ∈ initializationPostKickCombinedFieldGoodEvent n (logarithmicHiddenRank R n)
        (2 * (n : ℝ) ^ 5) (postKickFirstFieldGaussianGridThreshold n D)
        (postKickMatrixFieldGaussianGridThreshold n (logarithmicHiddenRank R n) D)
        (1 / (n : ℝ)) ∧
      sample ∈ initializationOuterRowFourthConcreteGoodEvent n (logarithmicHiddenRank R n) := by
  change sample ∈ initializationPostKickCombinedFieldScheduledGoodEvent R D n ∧
    sample ∈ initializationOuterRowFourthConcreteGoodEvent n (logarithmicHiddenRank R n) at hgood
  exact hgood

#print axioms eventually_initializationPostKickCombinedFieldScheduledGoodEvent_failure_le
#print axioms eventually_initializationPostKickRegularityBallScheduledGoodEvent_failure_le
#print axioms initializationPostKickRegularityBallScheduledGoodEvent_elim

/-- A unit-direction bound on the signed matrix field extends to every
direction by quadratic homogeneity. -/
theorem postKickAnchoredMatrixFieldQuadratic_abs_le_of_unit_bound
    {n r : ℕ} (W : Fin n → Fin r → ℝ) (B A : Fin n → ℝ)
    (z : Fin r → ℝ) (C : ℝ)
    (hunit : ∀ u : Fin r → ℝ, (∑ i, u i ^ 2) = 1 →
      |postKickAnchoredMatrixFieldQuadratic W B z u A| ≤ C)
    (u : Fin r → ℝ) :
    |postKickAnchoredMatrixFieldQuadratic W B z u A| ≤
      C * ∑ i, u i ^ 2 := by
  let S : ℝ := ∑ i, u i ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  by_cases hzero : S = 0
  · have hu0 (i : Fin r) : u i = 0 := by
      have hi : u i ^ 2 ≤ S :=
        Finset.single_le_sum (fun j _ ↦ sq_nonneg (u j)) (Finset.mem_univ i)
      nlinarith [sq_nonneg (u i)]
    simp [postKickAnchoredMatrixFieldQuadratic, hu0]
  · have hSpos : 0 < S := lt_of_le_of_ne hS (Ne.symm hzero)
    let s := Real.sqrt S
    have hs : 0 < s := Real.sqrt_pos.2 hSpos
    let v : Fin r → ℝ := fun i ↦ u i / s
    have hvunit : (∑ i, v i ^ 2) = 1 := by
      dsimp [v]
      calc
        (∑ i, (u i / s) ^ 2) = S / s ^ 2 := by
          simp only [div_pow, ← Finset.sum_div]
          rfl
        _ = 1 := by rw [Real.sq_sqrt hSpos.le]; exact div_self (ne_of_gt hSpos)
    have hproj (k : Fin n) :
        (∑ i, u i * W k i) = s * (∑ i, v i * W k i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [v]
      field_simp [ne_of_gt hs]
    have hscale : postKickAnchoredMatrixFieldQuadratic W B z u A =
        S * postKickAnchoredMatrixFieldQuadratic W B z v A := by
      unfold postKickAnchoredMatrixFieldQuadratic
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [hproj, ← Real.sq_sqrt hSpos.le]
      ring
    rw [hscale, abs_mul, abs_of_nonneg hS]
    change S * |postKickAnchoredMatrixFieldQuadratic W B z v A| ≤ C * S
    calc
      S * |postKickAnchoredMatrixFieldQuadratic W B z v A| ≤ S * C :=
        mul_le_mul_of_nonneg_left (hunit v hvunit) hS
      _ = C * S := by ring

/-- Outside the concrete matrix-field failure event, every direction has
the homogeneous bound at every site of the declared hidden ball. -/
theorem postKickInitializedMatrixField_ball_abs_le_homogeneous
    {n r : ℕ} (sample : InitializationCoordinate n r → ℝ)
    {radius T H : ℝ}
    (hgood : sample ∉ initializationPostKickMatrixFieldBallBadEvent
      n r radius T H)
    (z u : Fin r → ℝ) (hz : ∑ i, z i ^ 2 ≤ radius ^ 2) :
    |postKickAnchoredMatrixFieldQuadratic
      (decodeInitialization sample).1.outerWeight
      (decodeInitialization sample).1.outerBias z u
      (initializationOutputAmplitudeVector n r sample)| ≤
        (T + H) * ∑ i, u i ^ 2 := by
  apply postKickAnchoredMatrixFieldQuadratic_abs_le_of_unit_bound _ _ _ _ _ _ u
  intro v hv
  exact le_of_not_gt fun hbad ↦ hgood ⟨z, v, hz, hv, hbad⟩

#print axioms postKickAnchoredMatrixFieldQuadratic_abs_le_of_unit_bound
#print axioms postKickInitializedMatrixField_ball_abs_le_homogeneous

end

end MMNNTrain
