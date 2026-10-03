import MMNNTrain.Initialization.EntryKick.Schedules.InitializationPostKickFirstFieldScheduledUniformTail
import MMNNTrain.Initialization.EntryKick.Schedules.InitializationPostKickMatrixFieldScheduledUniformTail
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickInitialResidualCapTail
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryGaussianBudgetLogarithmicRank
import MMNNTrain.Dynamics.Schedules.LogarithmicHiddenRankTailRate
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickRowFourthMatrixCap
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterRowFourthEnvironmentEvent

/-!
# A common initialized first- and matrix-field event

Reusable event scaffold for TeX `prop: regularity ball`
(`MMNN_GD.tex:4889`), and event-input owner for `lem: T A_1`
(`MMNN_GD.tex:3614`).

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

/-- Polynomial-tail version of the common event. The two-step exponent reserve
absorbs the union of the first- and matrix-field failures. -/
def initializationPostKickCombinedFieldPolynomialGoodEvent
    (R D : ℝ) (n : ℕ) :
    Set (InitializationCoordinate n (logarithmicHiddenRank R n) → ℝ) :=
  initializationPostKickCombinedFieldGoodEvent n (logarithmicHiddenRank R n)
    (2 * (n : ℝ) ^ 5)
    (postKickFirstFieldGaussianGridThreshold n (D + 2 + 2))
    (postKickMatrixFieldGaussianGridThreshold n (logarithmicHiddenRank R n) (D + 2 + 2))
    (1 / (n : ℝ))

theorem measurableSet_initializationPostKickCombinedFieldPolynomialGoodEvent
    (R D : ℝ) (n : ℕ) :
    MeasurableSet (initializationPostKickCombinedFieldPolynomialGoodEvent R D n) := by
  exact measurableSet_initializationPostKickCombinedFieldGoodEvent _ _ _ _ _ _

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

/-- The two adaptive whole-ball fields fail together with any prescribed
fixed-polynomial width tail. -/
theorem eventually_initializationPostKickCombinedFieldPolynomialGoodEvent_failure_le
    (R D : ℝ) (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      (initializationProbabilitySpace n (logarithmicHiddenRank R n) :
        Measure (InitializationCoordinate n (logarithmicHiddenRank R n) → ℝ)).real
        (initializationPostKickCombinedFieldPolynomialGoodEvent R D n)ᶜ ≤
          ((n : ℝ) ^ D)⁻¹ := by
  have hfirst :=
    eventually_initializationPostKickFirstFieldBallBadEvent_measureReal_le_inverseWidthPow
      R (D + 2) hR (by linarith)
  have hmatrix :=
    eventually_initializationPostKickMatrixFieldBallBadEvent_measureReal_le_inverseWidthPow
      R (D + 2) hR (by linarith)
  filter_upwards [hfirst, hmatrix, eventually_ge_atTop 2] with n hfirst hmatrix hn
  let r := logarithmicHiddenRank R n
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let q := ((n : ℝ) ^ (D + 2))⁻¹
  let first := initializationPostKickFirstFieldBallBadEvent n r
    (2 * (n : ℝ) ^ 5) (postKickFirstFieldGaussianGridThreshold n (D + 2 + 2))
    (1 / (n : ℝ))
  let matrix := initializationPostKickMatrixFieldBallBadEvent n r
    (2 * (n : ℝ) ^ 5)
    (postKickMatrixFieldGaussianGridThreshold n r (D + 2 + 2)) (1 / (n : ℝ))
  have hfirst' : μ.real first ≤ q := by
    simpa only [μ, first, r, q] using hfirst
  have hmatrix' : μ.real matrix ≤ q := by
    simpa only [μ, matrix, r, q] using hmatrix
  have hcompl : (initializationPostKickCombinedFieldPolynomialGoodEvent R D n)ᶜ =
      first ∪ matrix := by
    simp only [initializationPostKickCombinedFieldPolynomialGoodEvent,
      initializationPostKickCombinedFieldGoodEvent, compl_inter, compl_compl,
      first, matrix, r]
  have hq : 0 ≤ q := by positivity
  have hsum : 2 * q ≤ ((n : ℝ) ^ D)⁻¹ := by
    calc
      2 * q ≤ 4 * q := by nlinarith
      _ ≤ ((n : ℝ) ^ D)⁻¹ := by
        simpa only [q] using four_mul_inverseWidthPow_add_two_le n hn D
  change μ.real (initializationPostKickCombinedFieldPolynomialGoodEvent R D n)ᶜ ≤
    ((n : ℝ) ^ D)⁻¹
  rw [hcompl]
  calc
    μ.real (first ∪ matrix) ≤ μ.real first + μ.real matrix := measureReal_union_le _ _
    _ ≤ q + q := add_le_add hfirst' hmatrix'
    _ = 2 * q := by ring
    _ ≤ ((n : ℝ) ^ D)⁻¹ := hsum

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

/-- The scheduled input event for TeX `lem: T A_1` combines the exact initial
residual cap with the whole-ball initialized response/matrix fields and the
concrete row-fourth event.  The field bounds on this event still concern
`A_0`; the deterministic transport to the updated anchor `A_1` is a separate
conclusion, not part of this event definition. -/
def initializationPostKickTA1InputGoodEvent
    (R D : ℝ) (target : RealTrigPolynomial) (n : ℕ) :
    Set (InitializationCoordinate n (logarithmicHiddenRank R n) → ℝ) :=
  let r := logarithmicHiddenRank R n
  let δ := logarithmicTailTolerance n D
  let residualThreshold := 2 * (D + 2) * Real.log (Real.log (n : ℝ))
  let residualCap := fullEntryGaussianTrainableThreshold n r δ +
    ‖target.evalL2‖ + Real.sqrt residualThreshold
  initializationExactResidualL2CapEvent n r target residualCap ∩
    initializationPostKickRegularityBallScheduledGoodEvent R D n

/-- Membership in the `T A_1` input event exposes the exact residual cap and
all the scheduled initialized-field/row-moment hypotheses separately. -/
theorem initializationPostKickTA1InputGoodEvent_elim
    {R D : ℝ} {target : RealTrigPolynomial} {n : ℕ}
    {sample : InitializationCoordinate n (logarithmicHiddenRank R n) → ℝ}
    (hgood : sample ∈ initializationPostKickTA1InputGoodEvent R D target n) :
    ‖residualL2 (decodeInitialization sample).1 (decodeInitialization sample).2
      target.continuous_eval‖ ≤
        fullEntryGaussianTrainableThreshold n (logarithmicHiddenRank R n)
          (logarithmicTailTolerance n D) + ‖target.evalL2‖ +
            Real.sqrt (2 * (D + 2) * Real.log (Real.log (n : ℝ))) ∧
      sample ∈ initializationPostKickRegularityBallScheduledGoodEvent R D n := by
  change sample ∈ initializationExactResidualL2CapEvent n
      (logarithmicHiddenRank R n) target
        (fullEntryGaussianTrainableThreshold n (logarithmicHiddenRank R n)
          (logarithmicTailTolerance n D) + ‖target.evalL2‖ +
            Real.sqrt (2 * (D + 2) * Real.log (Real.log (n : ℝ))) ) ∧
    sample ∈ initializationPostKickRegularityBallScheduledGoodEvent R D n at hgood
  exact hgood

/-- The residual-cap charge at the manuscript logarithmic-rank schedule is
at most two inverse-log units.  Its Gaussian threshold is `O_D(sqrt(log log n))`;
the first summand is the exact shared full-entry Gaussian budget. -/
theorem eventually_initializationPostKickTA1InputResidualFailure_le
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let δ := logarithmicTailTolerance n D
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
          (initializationExactResidualL2CapEvent n r target
            (fullEntryGaussianTrainableThreshold n r δ + ‖target.evalL2‖ +
              Real.sqrt (2 * (D + 2) * Real.log (Real.log (n : ℝ)))))ᶜ ≤
        2 * δ := by
  have hfull := eventually_fullEntryGaussianFailureBudget_sharedQuantile_logarithmicRank_le
    (show 0 < R by linarith) hD
  have htail := eventually_const_mul_logarithmicTailTolerance_succ_lt
    (Real.exp (1 / 3 : ℝ)) (D + 1) (by positivity)
  have htol : ∀ᶠ n : ℕ in atTop,
      logarithmicTailTolerance n (D + 1) < logarithmicTailTolerance n D :=
    by
      simpa only [one_mul] using
        eventually_const_mul_logarithmicTailTolerance_succ_lt 1 D (by norm_num)
  have hloglog : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hthreshold : ∀ᶠ n : ℕ in atTop,
      0 ≤ 2 * (D + 2) * Real.log (Real.log (n : ℝ)) := by
    filter_upwards [hloglog.eventually (eventually_ge_atTop 0)] with n hn
    positivity
  have hexp : ∀ᶠ n : ℕ in atTop,
      Real.exp (-(2 * (D + 2) * Real.log (Real.log (n : ℝ)) / 2) + 1 / 3) ≤
        logarithmicTailTolerance n D := by
    filter_upwards [htail, htol, eventually_gt_atTop 1, hloglog.eventually
      (eventually_gt_atTop 0)] with n htail htol hn hloglog_pos
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    have hpow : Real.exp (-(D + 2) * Real.log (Real.log (n : ℝ))) =
        logarithmicTailTolerance n (D + 2) := by
      calc
        Real.exp (-(D + 2) * Real.log (Real.log (n : ℝ))) =
            Real.exp (Real.log (Real.log (n : ℝ)) * (-(D + 2))) := by
          congr 1
          ring
        _ = (Real.log (n : ℝ)) ^ (-(D + 2)) :=
          (Real.rpow_def_of_pos hlogn (-(D + 2))).symm
        _ = logarithmicTailTolerance n (D + 2) := rfl
    have hstep :
        Real.exp (-(2 * (D + 2) * Real.log (Real.log (n : ℝ)) / 2) + 1 / 3) <
          logarithmicTailTolerance n D := by
      have htail' : Real.exp (1 / 3 : ℝ) *
          logarithmicTailTolerance n (D + 2) < logarithmicTailTolerance n (D + 1) := by
        convert htail using 1 <;> congr 1 <;> ring
      calc
        Real.exp (-(2 * (D + 2) * Real.log (Real.log (n : ℝ)) / 2) + 1 / 3) =
            Real.exp (1 / 3 : ℝ) * logarithmicTailTolerance n (D + 2) := by
          rw [show -(2 * (D + 2) * Real.log (Real.log (n : ℝ)) / 2) + 1 / 3 =
            1 / 3 + (-(D + 2) * Real.log (Real.log (n : ℝ))) by ring,
            Real.exp_add, hpow]
        _ < logarithmicTailTolerance n (D + 1) := htail'
        _ < logarithmicTailTolerance n D := htol
    exact hstep.le
  filter_upwards [hfull, hthreshold, hexp, eventually_gt_atTop 1] with n hfull
      hthreshold hexp hn
  let r := logarithmicHiddenRank R n
  let δ := logarithmicTailTolerance n D
  let B := fullEntryGaussianTrainableThreshold n r δ
  let W := fullEntryGaussianOuterThreshold n r δ
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have hδ : 0 ≤ δ := (logarithmicTailTolerance_pos hn D).le
  have hn0 : n ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt hn)
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hpow : 0 < (Real.log (n : ℝ)) ^ R := Real.rpow_pos_of_pos hlogn R
  have hr0 : r ≠ 0 := by
    dsimp [r, logarithmicHiddenRank]
    intro hceil
    have hceil' : (Nat.ceil ((Real.log (n : ℝ)) ^ R) : ℝ) = 0 := by
      exact_mod_cast hceil
    have : (Real.log (n : ℝ)) ^ R ≤ 0 := by
      rw [← hceil']
      exact Nat.le_ceil _
    linarith
  have hbudget : fullEntryGaussianFailureBudget n r B B W B ≤ δ := by
    simpa only [B, W, δ, r] using hfull
  have hcap := measure_initializationExactResidualL2CapEvent_compl_le_gaussian
    n r target hn0 B B W B
      (2 * (D + 2) * Real.log (Real.log (n : ℝ)))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      hthreshold
  have hcap' : μ (initializationExactResidualL2CapEvent n r target
      (B + ‖target.evalL2‖ +
        Real.sqrt (2 * (D + 2) * Real.log (Real.log (n : ℝ)))))ᶜ ≤
      ENNReal.ofReal δ + ENNReal.ofReal δ := by
    calc
      μ (initializationExactResidualL2CapEvent n r target
          (B + ‖target.evalL2‖ +
            Real.sqrt (2 * (D + 2) * Real.log (Real.log (n : ℝ)))))ᶜ ≤
          ENNReal.ofReal (fullEntryGaussianFailureBudget n r B B W B) +
            ENNReal.ofReal (Real.exp
              (-(2 * (D + 2) * Real.log (Real.log (n : ℝ)) / 2) + 1 / 3)) := by
        simpa only [μ] using hcap
      _ ≤ ENNReal.ofReal δ + ENNReal.ofReal δ := by
        exact add_le_add (ENNReal.ofReal_le_ofReal hbudget)
          (ENNReal.ofReal_le_ofReal hexp)
  have hcapReal : μ.real (initializationExactResidualL2CapEvent n r target
      (B + ‖target.evalL2‖ +
        Real.sqrt (2 * (D + 2) * Real.log (Real.log (n : ℝ)))))ᶜ ≤ 2 * δ := by
    have hupper : μ (initializationExactResidualL2CapEvent n r target
        (B + ‖target.evalL2‖ +
          Real.sqrt (2 * (D + 2) * Real.log (Real.log (n : ℝ)))))ᶜ ≤
        ENNReal.ofReal (2 * δ) := by
      calc
        _ ≤ ENNReal.ofReal δ + ENNReal.ofReal δ := hcap'
        _ = ENNReal.ofReal (2 * δ) := by
          rw [← ENNReal.ofReal_add hδ hδ]
          congr 1
          ring
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hupper
    rw [ENNReal.toReal_ofReal (mul_nonneg (by norm_num) hδ)] at hreal
    exact hreal
  simpa only [μ, r, δ, B, logarithmicTailTolerance] using hcapReal

/-- The complete `T A_1` input event has inverse-log failure at the selected
rank schedule.  This is the event ledger only: its matrix and response field
component is still initialized at `A_0`, so it does not assert the final
`A_1` anchor bounds from TeX `lem: T A_1`. -/
theorem eventually_initializationPostKickTA1InputGoodEvent_failure_le
    {R D : ℝ} {target : RealTrigPolynomial}
    (hR : 2 ≤ R) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop,
      (initializationProbabilitySpace n (logarithmicHiddenRank R n) :
        Measure (InitializationCoordinate n (logarithmicHiddenRank R n) → ℝ)).real
        (initializationPostKickTA1InputGoodEvent R D target n)ᶜ ≤
          16 * logarithmicTailTolerance n D := by
  have hcap := eventually_initializationPostKickTA1InputResidualFailure_le
    (target := target) hR hD
  have hregularity := eventually_initializationPostKickRegularityBallScheduledGoodEvent_failure_le
    R D hR (le_of_lt hD)
  filter_upwards [hcap, hregularity] with n hcap hregularity
  let r := logarithmicHiddenRank R n
  let δ := logarithmicTailTolerance n D
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let cap := initializationExactResidualL2CapEvent n r target
    (fullEntryGaussianTrainableThreshold n r δ + ‖target.evalL2‖ +
      Real.sqrt (2 * (D + 2) * Real.log (Real.log (n : ℝ))))
  let regularity := initializationPostKickRegularityBallScheduledGoodEvent R D n
  have hcap' : μ.real capᶜ ≤ 2 * δ := by
    simpa only [μ, cap, r, δ, logarithmicTailTolerance] using hcap
  have hregularity' : μ.real regularityᶜ ≤ 14 * δ := by
    simpa only [μ, regularity, r, δ, logarithmicTailTolerance] using hregularity
  have hcompl : (initializationPostKickTA1InputGoodEvent R D target n)ᶜ =
      capᶜ ∪ regularityᶜ := by
    change (cap ∩ regularity)ᶜ = capᶜ ∪ regularityᶜ
    ext z
    simp <;> tauto
  rw [hcompl]
  change μ.real (capᶜ ∪ regularityᶜ) ≤ 16 * δ
  calc
    μ.real (capᶜ ∪ regularityᶜ) ≤ μ.real capᶜ + μ.real regularityᶜ :=
      measureReal_union_le _ _
    _ ≤ 2 * δ + 14 * δ := add_le_add hcap' hregularity'
    _ = 16 * δ := by ring

/-- The scheduled event yields the exact first-kick amplitude displacement
estimate.  Transport of the two anchored fields from `A_0` to `A_1` remains
separate, as in TeX `lem: T A_1`. -/
theorem initializationPostKickTA1_amplitudeDisplacement_of_inputEvent
    {R D : ℝ} {target : RealTrigPolynomial} {n : ℕ}
    (hn : n ≠ 0) (expansion : ℝ)
    (sample : InitializationCoordinate n (logarithmicHiddenRank R n) → ℝ)
    (hgood : sample ∈ initializationPostKickTA1InputGoodEvent R D target n) :
    ‖(EuclideanSpace.equiv (Fin n) ℝ).symm
        ((simultaneousStep (decodeInitialization sample).2
          (populationGradient (decodeInitialization sample).1 (decodeInitialization sample).2
            target.eval) (etaKick n (logarithmicHiddenRank R n) expansion)).outputAmplitude -
          (decodeInitialization sample).2.outputAmplitude)‖ ≤
      |etaKick n (logarithmicHiddenRank R n) expansion| * Real.sqrt (n : ℝ) *
        (fullEntryGaussianTrainableThreshold n (logarithmicHiddenRank R n)
          (logarithmicTailTolerance n D) + ‖target.evalL2‖ +
            Real.sqrt (2 * (D + 2) * Real.log (Real.log (n : ℝ)))) := by
  have hresidual := (initializationPostKickTA1InputGoodEvent_elim hgood).1
  exact initializationFirstKick_outputAmplitude_displacement_norm_le_of_residualCap
    hn sample target (etaKick n (logarithmicHiddenRank R n) expansion)
    (fullEntryGaussianTrainableThreshold n (logarithmicHiddenRank R n)
      (logarithmicTailTolerance n D) + ‖target.evalL2‖ +
        Real.sqrt (2 * (D + 2) * Real.log (Real.log (n : ℝ)))) hresidual

/-- The same row-fourth event gives the (2n/r) projected-row energy
bound needed for the response-amplitude perturbation. -/
private theorem postKick_projectedRowEnergy_of_concreteEvent
    {n r : ℕ} (sample : InitializationCoordinate n r → ℝ)
    (hrow : sample ∈ initializationOuterRowFourthConcreteGoodEvent n r)
    (hr : 0 < r) :
    ∀ u : Fin r → ℝ,
      (∑ k, (∑ i, u i * (decodeInitialization sample).1.outerWeight k i) ^ 2) ≤
        (2 * (n : ℝ) / r) * ∑ i, u i ^ 2 := by
  intro u
  let q : Fin n → ℝ := fun k ↦
    ∑ i, u i * (decodeInitialization sample).1.outerWeight k i
  let s : ℝ := ∑ i, u i ^ 2
  have hs : 0 ≤ s := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ : Finset (Fin n)) (fun _ ↦ (1 : ℝ)) (fun k ↦ q k ^ 2)
  have hq4 := (initializationOuterRowFourthConcreteGoodEvent_bounds sample hrow).2 u
  have hsum' : (∑ k, q k ^ 2) ^ 2 ≤ (n : ℝ) * ∑ k, (q k ^ 2) ^ 2 := by
    simpa [q] using hcs
  have hsum : (∑ k, q k ^ 2) ^ 2 ≤ (n : ℝ) * ∑ k, q k ^ 4 := by
    calc
      _ ≤ (n : ℝ) * ∑ k, (q k ^ 2) ^ 2 := hsum'
      _ = (n : ℝ) * ∑ k, q k ^ 4 := by
        congr 1
        apply Finset.sum_congr rfl
        intro k _
        ring
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast hr
  have hqnonneg : 0 ≤ ∑ k, q k ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have htarget : 0 ≤ (2 * (n : ℝ) / r) * s := by positivity
  have hsq : ((∑ k, q k ^ 2)) ^ 2 ≤ ((2 * (n : ℝ) / r) * s) ^ 2 := by
    calc
      _ ≤ (n : ℝ) * ∑ k, q k ^ 4 := hsum
      _ ≤ (n : ℝ) * ((2 * (n : ℝ) / (r : ℝ) ^ 2) * s ^ 2) := by
        exact mul_le_mul_of_nonneg_left (by simpa [q, s] using hq4) (by positivity)
      _ ≤ ((2 * (n : ℝ) / r) * s) ^ 2 := by
        have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
        have hfactor : (n : ℝ) * (2 * (n : ℝ) / (r : ℝ) ^ 2) ≤
            (2 * (n : ℝ) / r) ^ 2 := by
          have hrne : (r : ℝ) ≠ 0 := ne_of_gt hrpos
          field_simp
          nlinarith [sq_nonneg (n : ℝ)]
        nlinarith [mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hfactor)]
  nlinarith [sq_nonneg ((∑ k, q k ^ 2) - (2 * (n : ℝ) / r) * s)]

/-- The regularity-ball event's row-fourth component supplies the aggregate
projected-row covariance bound used by both response and amplitude transport. -/
theorem initializationPostKickRegularityBallScheduledGoodEvent_projectedRowEnergy
    {R D : ℝ} {n : ℕ}
    {sample : InitializationCoordinate n (logarithmicHiddenRank R n) → ℝ}
    (hgood : sample ∈ initializationPostKickRegularityBallScheduledGoodEvent R D n)
    (hr : 0 < logarithmicHiddenRank R n) :
    ∀ u : Fin (logarithmicHiddenRank R n) → ℝ,
      (∑ k, (∑ i, u i * (decodeInitialization sample).1.outerWeight k i) ^ 2) ≤
        (2 * (n : ℝ) / logarithmicHiddenRank R n) * ∑ i, u i ^ 2 := by
  exact postKick_projectedRowEnergy_of_concreteEvent sample
    (initializationPostKickRegularityBallScheduledGoodEvent_elim hgood).2 hr

/-- Perturbing the initialized amplitudes by Euclidean size `E` transports
both whole-ball fields to the post-kick amplitude vector. The response loss
uses the projected-row consequence of the fourth-moment event; the matrix
loss uses the same fourth moment directly. This is the deterministic core of
TeX `lem: T A_1`, before substituting the residual-cap schedule for `E`. -/
theorem initializationPostKickTA1PointwiseFieldBounds_of_amplitudeDisplacement
    {n : ℕ} {R D E : ℝ}
    (sample : InitializationCoordinate n (logarithmicHiddenRank R n) → ℝ)
    (A1 : Fin n → ℝ)
    (hgood : sample ∈ initializationPostKickRegularityBallScheduledGoodEvent R D n)
    (hr : 0 < logarithmicHiddenRank R n) (hE : 0 ≤ E)
    (hmove : ∑ k, (A1 k - initializationOutputAmplitudeVector n
      (logarithmicHiddenRank R n) sample k) ^ 2 ≤ E ^ 2)
    (z u : Fin (logarithmicHiddenRank R n) → ℝ)
    (hz : ∑ i, z i ^ 2 ≤ (2 * (n : ℝ) ^ 5) ^ 2)
    (hu : ∑ i, u i ^ 2 = 1) :
    |postKickAnchoredResponseProjection
        (decodeInitialization sample).1.outerWeight
        (decodeInitialization sample).1.outerBias z u A1| ≤
          postKickFirstFieldGaussianGridThreshold n D + 1 / (n : ℝ) +
            2 * Real.sqrt ((n : ℝ) / logarithmicHiddenRank R n) * E ∧
      |postKickAnchoredMatrixFieldQuadratic
        (decodeInitialization sample).1.outerWeight
        (decodeInitialization sample).1.outerBias z u A1| ≤
          postKickMatrixFieldGaussianGridThreshold n (logarithmicHiddenRank R n) D +
            1 / (n : ℝ) +
            (2 * Real.sqrt (n : ℝ) / logarithmicHiddenRank R n) * E := by
  let r := logarithmicHiddenRank R n
  let Tfirst := postKickFirstFieldGaussianGridThreshold n D
  let Tmatrix := postKickMatrixFieldGaussianGridThreshold n r D
  let H : ℝ := 1 / (n : ℝ)
  let radius : ℝ := 2 * (n : ℝ) ^ 5
  have hparts := initializationPostKickRegularityBallScheduledGoodEvent_elim hgood
  have hz' : ∑ i, z i ^ 2 ≤ radius ^ 2 := by simpa [radius] using hz
  have hbase := initializationPostKickCombinedFieldGoodEvent_bounds hparts.1 z u hz' hu
  have hfourth := (initializationOuterRowFourthConcreteGoodEvent_bounds
    sample hparts.2).2
  have hrowEnergy := postKick_projectedRowEnergy_of_concreteEvent sample hparts.2 hr
  let Δ : Fin n → ℝ := fun k ↦ A1 k - initializationOutputAmplitudeVector n r sample k
  have hΔ : ∑ k, Δ k ^ 2 ≤ E ^ 2 := by simpa [Δ] using hmove
  have hΔnonneg : 0 ≤ ∑ k, Δ k ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hPsplit :
      postKickAnchoredResponseProjection
          (decodeInitialization sample).1.outerWeight
          (decodeInitialization sample).1.outerBias z u A1 =
        postKickAnchoredResponseProjection
            (decodeInitialization sample).1.outerWeight
            (decodeInitialization sample).1.outerBias z u
            (initializationOutputAmplitudeVector n r sample) +
          postKickAnchoredResponseProjection
            (decodeInitialization sample).1.outerWeight
            (decodeInitialization sample).1.outerBias z u Δ := by
    unfold postKickAnchoredResponseProjection Δ
    rw [← Finset.sum_add_distrib]
    congr 1
    funext k
    ring
  have hMsplit :
      postKickAnchoredMatrixFieldQuadratic
          (decodeInitialization sample).1.outerWeight
          (decodeInitialization sample).1.outerBias z u A1 =
        postKickAnchoredMatrixFieldQuadratic
            (decodeInitialization sample).1.outerWeight
            (decodeInitialization sample).1.outerBias z u
            (initializationOutputAmplitudeVector n r sample) +
          postKickAnchoredMatrixFieldQuadratic
            (decodeInitialization sample).1.outerWeight
            (decodeInitialization sample).1.outerBias z u Δ := by
    unfold postKickAnchoredMatrixFieldQuadratic Δ
    rw [← Finset.sum_add_distrib]
    congr 1
    funext k
    ring
  have hPΔ :
      |postKickAnchoredResponseProjection
        (decodeInitialization sample).1.outerWeight
        (decodeInitialization sample).1.outerBias z u Δ| ≤
          2 * Real.sqrt ((n : ℝ) / r) * E := by
    unfold postKickAnchoredResponseProjection
    let q : Fin n → ℝ := fun k ↦
      ∑ i, u i * (decodeInitialization sample).1.outerWeight k i
    let c : Fin n → ℝ := fun k ↦ Real.cos ((decodeInitialization sample).1.outerBias k +
      ∑ i, (decodeInitialization sample).1.outerWeight k i * z i)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ : Finset (Fin n)) q (fun k ↦ c k * Δ k)
    have hcos (k : Fin n) : c k ^ 2 ≤ 1 := by
      dsimp [c]
      nlinarith [Real.sin_sq_add_cos_sq
        ((decodeInitialization sample).1.outerBias k +
          ∑ i, (decodeInitialization sample).1.outerWeight k i * z i)]
    have hcosΔ : ∑ k, (c k * Δ k) ^ 2 ≤ ∑ k, Δ k ^ 2 := by
      apply Finset.sum_le_sum
      intro k _
      calc
        (c k * Δ k) ^ 2 = c k ^ 2 * Δ k ^ 2 := by ring
        _ ≤ 1 * Δ k ^ 2 :=
          mul_le_mul_of_nonneg_right (hcos k) (sq_nonneg (Δ k))
        _ = Δ k ^ 2 := by ring
    have hq : ∑ k, q k ^ 2 ≤ (2 * (n : ℝ) / r) * (∑ i, u i ^ 2) := by
      simpa [q] using hrowEnergy u
    have hprod :
        (postKickAnchoredResponseProjection
          (decodeInitialization sample).1.outerWeight
          (decodeInitialization sample).1.outerBias z u Δ) ^ 2 ≤
          (2 * (n : ℝ) / r) * (∑ i, u i ^ 2) * (∑ k, Δ k ^ 2) := by
      have hsumEq :
          postKickAnchoredResponseProjection
              (decodeInitialization sample).1.outerWeight
              (decodeInitialization sample).1.outerBias z u Δ =
            ∑ k, q k * (c k * Δ k) := by
        unfold postKickAnchoredResponseProjection q c
        apply Finset.sum_congr rfl
        intro k _
        ring
      rw [hsumEq]
      calc
        _ ≤ (∑ k, q k ^ 2) * ∑ k, (c k * Δ k) ^ 2 := hcs
        _ ≤ ((2 * (n : ℝ) / r) * (∑ i, u i ^ 2)) * ∑ k, Δ k ^ 2 := by
          exact mul_le_mul hq hcosΔ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
    have hratio : 0 ≤ (n : ℝ) / r := by positivity
    have hcoeff : 2 * (n : ℝ) / r = 2 * ((n : ℝ) / r) := by
      have hrne : (r : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hr)
      field_simp
    have hunit : ∑ i, u i ^ 2 = 1 := hu
    have hbound :
        (postKickAnchoredResponseProjection
          (decodeInitialization sample).1.outerWeight
          (decodeInitialization sample).1.outerBias z u Δ) ^ 2 ≤
          (2 * Real.sqrt ((n : ℝ) / r) * E) ^ 2 := by
      calc
        _ ≤ (2 * (n : ℝ) / r) * (∑ k, Δ k ^ 2) := by simpa [hunit] using hprod
        _ ≤ (2 * (n : ℝ) / r) * E ^ 2 := mul_le_mul_of_nonneg_left hΔ (by positivity)
        _ ≤ (2 * Real.sqrt ((n : ℝ) / r) * E) ^ 2 := by
          have hsqrt : Real.sqrt ((n : ℝ) / r) ^ 2 = (n : ℝ) / r :=
            Real.sq_sqrt hratio
          have hiden :
              (2 * Real.sqrt ((n : ℝ) / r) * E) ^ 2 =
                4 * ((n : ℝ) / r) * E ^ 2 := by
            calc
              _ = 4 * Real.sqrt ((n : ℝ) / r) ^ 2 * E ^ 2 := by ring
              _ = 4 * ((n : ℝ) / r) * E ^ 2 := by rw [hsqrt]
          rw [hiden]
          rw [hcoeff]
          have haE : 0 ≤ ((n : ℝ) / r) * E ^ 2 :=
            mul_nonneg hratio (sq_nonneg E)
          nlinarith
    have hright : 0 ≤ 2 * Real.sqrt ((n : ℝ) / r) * E := by positivity
    have habsSq :
        |postKickAnchoredResponseProjection
          (decodeInitialization sample).1.outerWeight
          (decodeInitialization sample).1.outerBias z u Δ| ^ 2 ≤
          (2 * Real.sqrt ((n : ℝ) / r) * E) ^ 2 := by
      simpa only [sq_abs] using hbound
    exact (sq_le_sq₀ (abs_nonneg _) hright).mp habsSq
  have hMenergy :
      (2 * (n : ℝ) / r ^ 2) * ∑ k, Δ k ^ 2 ≤
        ((2 * Real.sqrt (n : ℝ) / r) * E) ^ 2 := by
    calc
      _ ≤ (2 * (n : ℝ) / r ^ 2) * E ^ 2 := by
        exact mul_le_mul_of_nonneg_left hΔ (by positivity)
      _ ≤ ((2 * Real.sqrt (n : ℝ) / r) * E) ^ 2 := by
        have hnnonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
        have hrpos : 0 < (r : ℝ) := by exact_mod_cast hr
        have hiden : ((2 * Real.sqrt (n : ℝ) / r) * E) ^ 2 =
            4 * (n : ℝ) / r ^ 2 * E ^ 2 := by
          have hsqrt : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) :=
            Real.sq_sqrt hnnonneg
          calc
            _ = 4 * Real.sqrt (n : ℝ) ^ 2 / r ^ 2 * E ^ 2 := by ring
            _ = 4 * (n : ℝ) / r ^ 2 * E ^ 2 := by rw [hsqrt]
        rw [hiden]
        have hrne : (r : ℝ) ≠ 0 := ne_of_gt hrpos
        field_simp
        nlinarith [mul_nonneg hnnonneg (sq_nonneg E)]
  have hMΔraw := postKickAnchoredMatrixFieldQuadratic_abs_le_of_rowFourth_amplitudeEnergy
    (decodeInitialization sample).1.outerWeight (decodeInitialization sample).1.outerBias Δ
    (2 * (n : ℝ) / r ^ 2) (2 * Real.sqrt (n : ℝ) / r * E) (by positivity)
    hfourth hMenergy z u
  have hMΔ :
      |postKickAnchoredMatrixFieldQuadratic
        (decodeInitialization sample).1.outerWeight
        (decodeInitialization sample).1.outerBias z u Δ| ≤
          (2 * Real.sqrt (n : ℝ) / r) * E := by
    simpa [hu] using hMΔraw
  constructor
  · rw [hPsplit]
    calc
      |postKickAnchoredResponseProjection
          (decodeInitialization sample).1.outerWeight
          (decodeInitialization sample).1.outerBias z u
          (initializationOutputAmplitudeVector n r sample) +
        postKickAnchoredResponseProjection
          (decodeInitialization sample).1.outerWeight
          (decodeInitialization sample).1.outerBias z u Δ| ≤
          |postKickAnchoredResponseProjection
              (decodeInitialization sample).1.outerWeight
              (decodeInitialization sample).1.outerBias z u
              (initializationOutputAmplitudeVector n r sample)| +
            |postKickAnchoredResponseProjection
              (decodeInitialization sample).1.outerWeight
              (decodeInitialization sample).1.outerBias z u Δ| := abs_add_le _ _
      _ ≤ Tfirst + H + 2 * Real.sqrt ((n : ℝ) / r) * E := by
        linarith [hbase.1, hPΔ]
  · rw [hMsplit]
    calc
      |postKickAnchoredMatrixFieldQuadratic
          (decodeInitialization sample).1.outerWeight
          (decodeInitialization sample).1.outerBias z u
          (initializationOutputAmplitudeVector n r sample) +
        postKickAnchoredMatrixFieldQuadratic
          (decodeInitialization sample).1.outerWeight
          (decodeInitialization sample).1.outerBias z u Δ| ≤
          |postKickAnchoredMatrixFieldQuadratic
              (decodeInitialization sample).1.outerWeight
              (decodeInitialization sample).1.outerBias z u
              (initializationOutputAmplitudeVector n r sample)| +
            |postKickAnchoredMatrixFieldQuadratic
              (decodeInitialization sample).1.outerWeight
              (decodeInitialization sample).1.outerBias z u Δ| := abs_add_le _ _
      _ ≤ Tmatrix + H + (2 * Real.sqrt (n : ℝ) / r) * E := by
        linarith [hbase.2, hMΔ]

/-- The finite Euclidean amplitude norm is exactly the coordinate square sum
used by the deterministic field perturbation estimate. -/
private theorem postKick_sum_sq_eq_euclideanNorm_sq
    (n : ℕ) (a : Fin n → ℝ) :
    (∑ k, a k ^ 2) =
      ‖(EuclideanSpace.equiv (Fin n) ℝ).symm a‖ ^ 2 := by
  let E := EuclideanSpace.equiv (Fin n) ℝ
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 a
  have hx : x = E.symm a := by
    apply E.injective
    ext k
    rfl
  rw [← hx, EuclideanSpace.real_norm_sq_eq]

/-- Actual first-kick specialization of the pointwise field transport in
TeX `lem: T A_1`. The same scheduled event that pays its `16·δ` failure
charge supplies both the initialized caps and the residual-derived movement;
the remaining displayed terms are the exact Gaussian thresholds and their
deterministic amplitude-transport costs. -/
theorem initializationPostKickTA1PointwiseFieldBounds
    {n : ℕ} {R D expansion : ℝ}
    (hn : n ≠ 0) (hr : 0 < logarithmicHiddenRank R n)
    (sample : InitializationCoordinate n (logarithmicHiddenRank R n) → ℝ)
    (target : RealTrigPolynomial)
    (hgood : sample ∈ initializationPostKickTA1InputGoodEvent R D target n)
    (z u : Fin (logarithmicHiddenRank R n) → ℝ)
    (hz : ∑ i, z i ^ 2 ≤ (2 * (n : ℝ) ^ 5) ^ 2)
    (hu : ∑ i, u i ^ 2 = 1) :
    |postKickAnchoredResponseProjection
        (decodeInitialization sample).1.outerWeight
        (decodeInitialization sample).1.outerBias z u
        (simultaneousStep (decodeInitialization sample).2
          (populationGradient (decodeInitialization sample).1
            (decodeInitialization sample).2 target.eval)
          (etaKick n (logarithmicHiddenRank R n) expansion)).outputAmplitude| ≤
      postKickFirstFieldGaussianGridThreshold n D + 1 / (n : ℝ) +
        2 * Real.sqrt ((n : ℝ) / logarithmicHiddenRank R n) *
          (|etaKick n (logarithmicHiddenRank R n) expansion| * Real.sqrt (n : ℝ) *
            (fullEntryGaussianTrainableThreshold n (logarithmicHiddenRank R n)
                (logarithmicTailTolerance n D) + ‖target.evalL2‖ +
              Real.sqrt (2 * (D + 2) * Real.log (Real.log (n : ℝ))))) ∧
    |postKickAnchoredMatrixFieldQuadratic
        (decodeInitialization sample).1.outerWeight
        (decodeInitialization sample).1.outerBias z u
        (simultaneousStep (decodeInitialization sample).2
          (populationGradient (decodeInitialization sample).1
            (decodeInitialization sample).2 target.eval)
          (etaKick n (logarithmicHiddenRank R n) expansion)).outputAmplitude| ≤
      postKickMatrixFieldGaussianGridThreshold n (logarithmicHiddenRank R n) D +
        1 / (n : ℝ) +
        (2 * Real.sqrt (n : ℝ) / logarithmicHiddenRank R n) *
          (|etaKick n (logarithmicHiddenRank R n) expansion| * Real.sqrt (n : ℝ) *
            (fullEntryGaussianTrainableThreshold n (logarithmicHiddenRank R n)
                (logarithmicTailTolerance n D) + ‖target.evalL2‖ +
              Real.sqrt (2 * (D + 2) * Real.log (Real.log (n : ℝ))))) := by
  let r := logarithmicHiddenRank R n
  let updated := simultaneousStep (decodeInitialization sample).2
    (populationGradient (decodeInitialization sample).1
      (decodeInitialization sample).2 target.eval) (etaKick n r expansion)
  let d : Fin n → ℝ := updated.outputAmplitude - (decodeInitialization sample).2.outputAmplitude
  let E : ℝ := |etaKick n r expansion| * Real.sqrt (n : ℝ) *
    (fullEntryGaussianTrainableThreshold n r (logarithmicTailTolerance n D) +
      ‖target.evalL2‖ + Real.sqrt (2 * (D + 2) * Real.log (Real.log (n : ℝ))))
  have hquantile : 0 ≤ fullEntryGaussianTrainableThreshold n r
      (logarithmicTailTolerance n D) := by
    unfold fullEntryGaussianTrainableThreshold
    exact Real.sqrt_nonneg _
  have hresidualCap : 0 ≤
      fullEntryGaussianTrainableThreshold n r (logarithmicTailTolerance n D) +
        ‖target.evalL2‖ + Real.sqrt (2 * (D + 2) * Real.log (Real.log (n : ℝ))) :=
    add_nonneg (add_nonneg hquantile (norm_nonneg _)) (Real.sqrt_nonneg _)
  have hE : 0 ≤ E := by
    dsimp [E]
    exact mul_nonneg
      (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) hresidualCap
  have hmoveNorm :
      ‖(EuclideanSpace.equiv (Fin n) ℝ).symm d‖ ≤ E := by
    simpa only [d, updated, E, r] using
      initializationPostKickTA1_amplitudeDisplacement_of_inputEvent
        hn expansion sample hgood
  have hmoveSq : ‖(EuclideanSpace.equiv (Fin n) ℝ).symm d‖ ^ 2 ≤ E ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) hE).mpr hmoveNorm
  have hmove :
      ∑ k, (updated.outputAmplitude k -
        initializationOutputAmplitudeVector n r sample k) ^ 2 ≤ E ^ 2 := by
    have hsum := hmoveSq
    rw [← postKick_sum_sq_eq_euclideanNorm_sq n d] at hsum
    have hA0 : (decodeInitialization sample).2.outputAmplitude =
        initializationOutputAmplitudeVector n r sample := by
      ext k
      rfl
    simpa [d, hA0] using hsum
  have hregularity : sample ∈ initializationPostKickRegularityBallScheduledGoodEvent R D n :=
    (initializationPostKickTA1InputGoodEvent_elim hgood).2
  have hpoint := initializationPostKickTA1PointwiseFieldBounds_of_amplitudeDisplacement
    sample updated.outputAmplitude hregularity hr hE hmove z u hz hu
  simpa only [updated, r, E] using hpoint

#print axioms eventually_initializationPostKickCombinedFieldScheduledGoodEvent_failure_le
#print axioms eventually_initializationPostKickCombinedFieldPolynomialGoodEvent_failure_le
#print axioms eventually_initializationPostKickRegularityBallScheduledGoodEvent_failure_le
#print axioms initializationPostKickRegularityBallScheduledGoodEvent_elim
#print axioms initializationPostKickRegularityBallScheduledGoodEvent_projectedRowEnergy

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
#print axioms eventually_initializationPostKickTA1InputResidualFailure_le
#print axioms eventually_initializationPostKickTA1InputGoodEvent_failure_le
#print axioms initializationPostKickTA1_amplitudeDisplacement_of_inputEvent
#print axioms initializationPostKickTA1PointwiseFieldBounds_of_amplitudeDisplacement
#print axioms initializationPostKickTA1PointwiseFieldBounds

end

end MMNNTrain
