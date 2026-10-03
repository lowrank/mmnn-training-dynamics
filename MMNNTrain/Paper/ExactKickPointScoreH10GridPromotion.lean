import MMNNTrain.Paper.ExactKickPointH10ChordSchedule
import MMNNTrain.Initialization.EntryKick.Fields.InitializationPostKickPointScoreSeparation
import MMNNTrain.Initialization.Fields.Score.InitializationPointScoreSampleMeasurability
import MMNNTrain.Initialization.EntryKick.Fields.InitializationPostKickMixedPointScoreGoodEventMeasurable
import MMNNTrain.Model.MathematicalAdapters.CompactifiedChordFiniteGrid
import MMNNTrain.Initialization.SourceOutput.InitializationUnitIntervalMesh
import MMNNTrain.Initialization.Fields.Score.InitializationActualPointScoreNormalResponseTransfer
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorChordActualScoreErrorSchedule
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryScaledFactorialCauchyHiddenGoodEventFailure
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryGaussianBudgetLogarithmicRank
import MMNNTrain.Initialization.Fields.AdaptedGrids.InitializationKernelAdaptedChordGridGaussianQuantileAdmissibility

/-!
## Mathematical correspondence

Role: Paper-specific grid or probability-ledger proof step.
Mathematical content: An H10 derivative bound transfers a finite source-grid point-score lower bound
to the full source interval.
Lean entry: `exactKickPointH10Scheduled_pointScore_norm_le_of_not_mem_failureEvent`.
Manuscript references (secondary): `lem: exact kick lower`, `prop: entry package`.
A supporting module is not by itself a proof of the full referenced paper statement.
-/

/-!
# One-dimensional H10 promotion for the literal point score

The scheduled point-score H10 event bounds the exact compactified divided-
difference score in Euclidean norm, with no full-entry or `sqrt r` loss.
Consequently an ordinary one-dimensional mesh promotes the literal decoded
finite-grid lower event to the interval-uniform point-score event.  The
probability theorem below leaves the charged exact-grid tail and H10 failure
tail as separate explicit inputs, so it can be fed directly by the existing
adapted point-kernel margin ledger and the paper's H10 schedule.
-/

namespace MMNNTrain

open Filter MeasureTheory Set

noncomputable section

/-- The affine `N+1`-node grid on the physical point-score interval. -/
def exactKickPointScoreUniformSourceGrid (N : ℕ) : Fin (N + 1) → ℝ :=
  fun j ↦ 2 * (j.1 : ℝ) / (N : ℝ) - 1

/-- Each explicit point-grid node is the corresponding node of the reusable
compactified source grid, so the actual point-chart determinant bridge applies
without a second discretization. -/
theorem exactKickPointScoreUniformSourceGrid_mem_compactifiedChordSourceGrid
    (N : ℕ) (j : Fin (N + 1)) :
    exactKickPointScoreUniformSourceGrid N j ∈ compactifiedChordSourceGrid N := by
  rw [compactifiedChordSourceGrid]
  apply Finset.mem_image.mpr
  refine ⟨(j.1 : ℝ) / (N : ℝ), ?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨j.1, Finset.mem_range.mpr j.2, rfl⟩
  · dsimp [exactKickPointScoreUniformSourceGrid]
    ring

/-- The affine point-score grid covers `[-1,1]` at radius `2/N`. -/
theorem exactKickPointScoreUniformSourceGrid_covers {N : ℕ} (hN : 0 < N) :
    ∀ x ∈ Icc (-1 : ℝ) 1,
      ∃ j : Fin (N + 1),
        exactKickPointScoreUniformSourceGrid N j ∈ Icc (-1 : ℝ) 1 ∧
          |x - exactKickPointScoreUniformSourceGrid N j| ≤ 2 / (N : ℝ) := by
  intro x hx
  have hxUnit : (x + 1) / 2 ∈ Icc (0 : ℝ) 1 := by
    constructor <;> rcases hx with ⟨hxlo, hxhi⟩ <;> nlinarith
  obtain ⟨q, hq, hqIcc, hqBound⟩ := unitIntervalMesh_covers hN ((x + 1) / 2) hxUnit
  rcases Finset.mem_image.mp hq with ⟨k, hk, hqEq⟩
  let j : Fin (N + 1) := ⟨k, by simpa using Finset.mem_range.mp hk⟩
  have hgrid : exactKickPointScoreUniformSourceGrid N j = 2 * q - 1 := by
    change 2 * (k : ℝ) / (N : ℝ) - 1 = 2 * q - 1
    calc
      2 * (k : ℝ) / (N : ℝ) - 1 = 2 * ((k : ℝ) / (N : ℝ)) - 1 := by ring
      _ = 2 * q - 1 := by rw [hqEq]
  refine ⟨j, ?_, ?_⟩
  · rw [hgrid]
    rcases hqIcc with ⟨hqlo, hqhi⟩
    constructor <;> nlinarith
  · rw [hgrid]
    calc
      |x - (2 * q - 1)| = 2 * |(x + 1) / 2 - q| := by
        rw [show x - (2 * q - 1) = 2 * ((x + 1) / 2 - q) by ring,
          abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ 2 * (1 / (N : ℝ)) := by gcongr
      _ = 2 / (N : ℝ) := by ring

/-- A Euclidean divided-difference bound gives the corresponding Lipschitz
modulus for the exact point-score vector. -/
theorem norm_initialHiddenKickPointScoreEuclideanVector_sub_le_of_chordBound
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (htarget : Continuous target) (a : Fin n → ℝ) (fixed : FixedParameters n r)
    (C : ℝ) (x y : ℝ)
    (hchord : ‖initialHiddenKickCompactifiedChordScoreEuclideanVector
      e target a fixed x y‖ ≤ C) :
    ‖initialHiddenKickPointScoreEuclideanVector e target a fixed x -
      initialHiddenKickPointScoreEuclideanVector e target a fixed y‖ ≤
        C * |x - y| := by
  by_cases hxy : x = y
  · subst y
    simp
  · have hidentity :
        initialHiddenKickPointScoreEuclideanVector e target a fixed x -
          initialHiddenKickPointScoreEuclideanVector e target a fixed y =
        (x - y) • initialHiddenKickCompactifiedChordScoreEuclideanVector
          e target a fixed x y := by
      ext i
      change initialHiddenKickPointScore e target a fixed x i -
          initialHiddenKickPointScore e target a fixed y i =
        (x - y) * initialHiddenKickCompactifiedChordScore e target a fixed x y i
      rw [initialHiddenKickCompactifiedChordScore_eq_pointScore_quotient
        e target a fixed hxy htarget i]
      field_simp [hxy]
    calc
      _ = |x - y| *
          ‖initialHiddenKickCompactifiedChordScoreEuclideanVector
            e target a fixed x y‖ := by
        rw [hidentity, norm_smul, Real.norm_eq_abs]
      _ ≤ |x - y| * C := mul_le_mul_of_nonneg_left hchord (abs_nonneg _)
      _ = C * |x - y| := by ring

/-- A grid lower certificate plus an exact score-vector modulus proves the
literal interval-uniform lower event. -/
theorem initializationPostKickMixedPointScoreGoodEvent_of_finiteGrid_and_modulus
    {n r m : ℕ} (target : RealTrigPolynomial) (grid : Fin m → ℝ)
    (z : InitializationCoordinate n r → ℝ) (u t mesh slope : ℝ)
    (hu : 0 ≤ u) (ht : 0 ≤ t) (hslope : 0 ≤ slope)
    (hcover : ∀ x ∈ Icc (-1 : ℝ) 1, ∃ j,
      grid j ∈ Icc (-1 : ℝ) 1 ∧ |x - grid j| ≤ mesh)
    (hbudget : u + slope * mesh ≤ t)
    (hmodulus : ∀ x y : ℝ, x ∈ Icc (-1 : ℝ) 1 → y ∈ Icc (-1 : ℝ) 1 →
      ‖initialHiddenKickPointScoreEuclideanVector
          (nonAmplitudeEnvironmentTuple n r z) target.eval
          (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x -
        initialHiddenKickPointScoreEuclideanVector
          (nonAmplitudeEnvironmentTuple n r z) target.eval
          (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 y‖ ≤
        slope * |x - y|)
    (hgrid : z ∈ initializationActualPointScoreFiniteGridLowerEvent
      target.eval grid (t ^ 2)) :
    z ∈ initializationPostKickMixedPointScoreGoodEvent target n r (u ^ 2) := by
  rw [initializationPostKickMixedPointScoreGoodEvent]
  intro x hx
  obtain ⟨j, hjIcc, hjdist⟩ := hcover x hx
  let score : ℝ → EuclideanSpace ℝ (Fin r) := fun y ↦
    initialHiddenKickPointScoreEuclideanVector
      (nonAmplitudeEnvironmentTuple n r z) target.eval
      (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 y
  have hmod : ‖score x - score (grid j)‖ ≤ slope * mesh := by
    calc
      ‖score x - score (grid j)‖ ≤ slope * |x - grid j| := by
        simpa only [score] using hmodulus x (grid j) hx hjIcc
      _ ≤ slope * mesh := mul_le_mul_of_nonneg_left hjdist hslope
  have hgridNorm : t < ‖score (grid j)‖ := by
    change t < ‖initialHiddenKickPointScoreEuclideanVector
      (nonAmplitudeEnvironmentTuple n r z) target.eval
      (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 (grid j)‖
    rw [norm_initialHiddenKickPointScoreEuclideanVector]
    have hsum : 0 ≤ ∑ i,
        (initialHiddenKickPointScore (nonAmplitudeEnvironmentTuple n r z) target.eval
          (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
          (grid j) i) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have henergy := hgrid j
    have hsqrt : Real.sqrt (∑ i,
        (initialHiddenKickPointScore (nonAmplitudeEnvironmentTuple n r z) target.eval
          (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
          (grid j) i) ^ 2) ^ 2 = ∑ i,
        (initialHiddenKickPointScore (nonAmplitudeEnvironmentTuple n r z) target.eval
          (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
          (grid j) i) ^ 2 := Real.sq_sqrt hsum
    have hsq : t ^ 2 < Real.sqrt (∑ i,
        (initialHiddenKickPointScore (nonAmplitudeEnvironmentTuple n r z) target.eval
          (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
          (grid j) i) ^ 2) ^ 2 := by nlinarith
    exact (sq_lt_sq₀ ht (Real.sqrt_nonneg _)).1 hsq
  have htriangle : ‖score (grid j)‖ ≤ ‖score x‖ + ‖score x - score (grid j)‖ := by
    calc
      ‖score (grid j)‖ = ‖score x - (score x - score (grid j))‖ := by
        congr 1
        abel
      _ ≤ ‖score x‖ + ‖score x - score (grid j)‖ := norm_sub_le _ _
  have huNorm : u ≤ ‖score x‖ := by linarith [hbudget, hmod, hgridNorm, htriangle]
  have hsum : 0 ≤ ∑ i,
      (initialHiddenKickPointScore (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  change u ^ 2 ≤ ∑ i,
    (initialHiddenKickPointScore (nonAmplitudeEnvironmentTuple n r z) target.eval
      (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x i) ^ 2
  have hnormSq : ‖score x‖ ^ 2 = ∑ i,
      (initialHiddenKickPointScore (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x i) ^ 2 := by
    rw [norm_initialHiddenKickPointScoreEuclideanVector]
    exact Real.sq_sqrt hsum
  have hle : u ^ 2 ≤ ‖score x‖ ^ 2 := (sq_le_sq₀ hu (norm_nonneg _)).2 huNorm
  calc
    u ^ 2 ≤ ‖score x‖ ^ 2 := hle
    _ = ∑ i,
        (initialHiddenKickPointScore (nonAmplitudeEnvironmentTuple n r z) target.eval
          (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x i) ^ 2 := hnormSq

/-- On the scheduled point-score H10 event, the exact decoded point score has
Lipschitz constant `3 (log n)^K`, independent of the hidden width. -/
theorem initializationPostKickMixedPointScoreGoodEvent_of_finiteGrid_and_H10
    {n r m : ℕ} (hn : 0 < n) (hr : 25 ≤ r) (threshold K : ℝ)
    (hthreshold : threshold ≤ (n : ℝ) / (2 * (r : ℝ)))
    (hlog : 1 < Real.log (n : ℝ)) (target : RealTrigPolynomial)
    (htarget : populationNormSq target.eval = 1)
    (grid : Fin m → ℝ) (z : InitializationCoordinate n r → ℝ)
    (u t mesh : ℝ) (hu : 0 ≤ u) (ht : 0 ≤ t)
    (hcover : ∀ x ∈ Icc (-1 : ℝ) 1, ∃ j,
      grid j ∈ Icc (-1 : ℝ) 1 ∧ |x - grid j| ≤ mesh)
    (hbudget : u + 3 * (Real.log (n : ℝ)) ^ K * mesh ≤ t)
    (hz : z ∉ exactKickPointH10ScheduledChordFailureEvent n r threshold K target)
    (hgrid : z ∈ initializationActualPointScoreFiniteGridLowerEvent
      target.eval grid (t ^ 2)) :
    z ∈ initializationPostKickMixedPointScoreGoodEvent target n r (u ^ 2) := by
  have hbounds := exactKickPointH10ScheduledChord_bounds_of_not_mem_failureEvent
    hn hr threshold K hthreshold hlog target htarget z hz
  let e := nonAmplitudeEnvironmentTuple n r z
  let a := initializationOutputAmplitudeVector n r z
  let fixed := (decodeInitialization z).1
  have hfixed : exactKickH10FixedFromEnvironment e = fixed := by
    calc
      exactKickH10FixedFromEnvironment e = exactKickUpperEnvironmentFixedParameters e :=
        (exactKickUpperEnvironmentFixedParameters_eq_h10Fixed e).symm
      _ = (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1 := rfl
      _ = (decodeInitialization z).1 :=
        decodeInitialization_fixed_eq_nonAmplitudeEnvironmentLift e z rfl
  have hchord (x y : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1)
      (hy : y ∈ Icc (-1 : ℝ) 1) :
      ‖initialHiddenKickCompactifiedChordScoreEuclideanVector e target.eval a fixed x y‖ ≤
        3 * (Real.log (n : ℝ)) ^ K := by
    have h := hbounds.2.1 x y hx hy
    simpa only [e, a, fixed, hfixed] using h
  have hmodulus (x y : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1)
      (hy : y ∈ Icc (-1 : ℝ) 1) :
      ‖initialHiddenKickPointScoreEuclideanVector e target.eval a fixed x -
        initialHiddenKickPointScoreEuclideanVector e target.eval a fixed y‖ ≤
      (3 * (Real.log (n : ℝ)) ^ K) * |x - y| := by
    exact norm_initialHiddenKickPointScoreEuclideanVector_sub_le_of_chordBound
      e target.eval target.continuous_eval a fixed (3 * (Real.log (n : ℝ)) ^ K)
      x y (hchord x y hx hy)
  apply initializationPostKickMixedPointScoreGoodEvent_of_finiteGrid_and_modulus
    target grid z u t mesh (3 * (Real.log (n : ℝ)) ^ K) hu ht
    (by positivity) hcover hbudget hmodulus hgrid

/-- With grid threshold `2u`, the H10 modulus is paid by the affine grid as
soon as `N*u ≥ 6L`, where `L=(log n)^K`.  Thus the grid has `N+1 = O(L/u)`
nodes at radius `2/N`. -/
theorem exactKickPointScoreUniformSourceGrid_meshBudget_of_scaledResolution
    {N : ℕ} {u L : ℝ} (hN : 0 < N) (hu : 0 < u) (hL : 0 ≤ L)
    (hscale : 6 * L ≤ (N : ℝ) * u) :
    u + 3 * L * (2 / (N : ℝ)) ≤ 2 * u := by
  have hNreal : 0 < (N : ℝ) := by exact_mod_cast hN
  have hdivision : 3 * L * (2 / (N : ℝ)) ≤ u := by
    calc
      3 * L * (2 / (N : ℝ)) = (6 * L) / (N : ℝ) := by ring
      _ ≤ u := (div_le_iff₀ hNreal).2 (by nlinarith [hscale])
  linarith

/-- A generic probability splice for the H10 mesh promotion and a charged
literal decoded-grid tail.  In particular `gridFailure` may be supplied by
`measure_initializationActualPointScoreFiniteGridLowerEvent_compl_le_of_chargedPointKernelMargin`;
the latter's five-direction point-adapted margin and all its failure charges
remain explicit. -/
theorem measureReal_initializationPostKickMixedPointScoreGoodEvent_compl_le_of_H10GridTail
    {n r m : ℕ} (hn : 0 < n) (hr : 25 ≤ r) (threshold K : ℝ)
    (hthreshold : threshold ≤ (n : ℝ) / (2 * (r : ℝ)))
    (hlog : 1 < Real.log (n : ℝ)) (target : RealTrigPolynomial)
    (htarget : populationNormSq target.eval = 1)
    (grid : Fin m → ℝ) (u t mesh failureH10 failureGrid : ℝ)
    (hu : 0 ≤ u) (ht : 0 ≤ t)
    (hcover : ∀ x ∈ Icc (-1 : ℝ) 1, ∃ j,
      grid j ∈ Icc (-1 : ℝ) 1 ∧ |x - grid j| ≤ mesh)
    (hbudget : u + 3 * (Real.log (n : ℝ)) ^ K * mesh ≤ t)
    (hH10 : (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        (exactKickPointH10ScheduledChordFailureEvent n r threshold K target) ≤ failureH10)
    (hgrid : (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        (initializationActualPointScoreFiniteGridLowerEvent
          target.eval grid (t ^ 2))ᶜ ≤ failureGrid) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostKickMixedPointScoreGoodEvent target n r (u ^ 2))ᶜ ≤
      failureH10 + failureGrid := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let h10good := (exactKickPointH10ScheduledChordFailureEvent n r threshold K target)ᶜ
  let gridGood := initializationActualPointScoreFiniteGridLowerEvent
    (n := n) (r := r) target.eval grid (t ^ 2)
  let scoreGood := initializationPostKickMixedPointScoreGoodEvent target n r (u ^ 2)
  have hsubset : scoreGoodᶜ ⊆ h10goodᶜ ∪ gridGoodᶜ := by
    intro z hz
    by_contra hnot
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hnot
    exact hz (initializationPostKickMixedPointScoreGoodEvent_of_finiteGrid_and_H10
      hn hr threshold K hthreshold hlog target htarget grid z u t mesh hu ht
      hcover hbudget hnot.1 hnot.2)
  calc
    μ.real scoreGoodᶜ ≤ μ.real (h10goodᶜ ∪ gridGoodᶜ) :=
      measureReal_mono hsubset (measure_ne_top _ _)
    _ ≤ μ.real h10goodᶜ + μ.real gridGoodᶜ := measureReal_union_le _ _
    _ ≤ failureH10 + failureGrid := add_le_add (by simpa [μ, h10good] using hH10)
      (by simpa [μ, gridGood] using hgrid)

/-- Adapt an `ENNReal` finite-grid score charge to the real-valued H10 splice.
This lets the shared-band small-ball ledger feed the existing paper-facing
uniformization without reproving the H10 or mesh argument. -/
theorem
    measureReal_initializationPostKickMixedPointScoreGoodEvent_compl_le_of_H10GridTailENNReal
    {n r m : ℕ} (hn : 0 < n) (hr : 25 ≤ r) (threshold K : ℝ)
    (hthreshold : threshold ≤ (n : ℝ) / (2 * (r : ℝ)))
    (hlog : 1 < Real.log (n : ℝ)) (target : RealTrigPolynomial)
    (htarget : populationNormSq target.eval = 1)
    (grid : Fin m → ℝ) (u t mesh failureH10 : ℝ)
    (gridCharge : ENNReal) (hgridCharge : gridCharge ≠ ⊤)
    (hu : 0 ≤ u) (ht : 0 ≤ t)
    (hcover : ∀ x ∈ Icc (-1 : ℝ) 1, ∃ j,
      grid j ∈ Icc (-1 : ℝ) 1 ∧ |x - grid j| ≤ mesh)
    (hbudget : u + 3 * (Real.log (n : ℝ)) ^ K * mesh ≤ t)
    (hH10 : (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        (exactKickPointH10ScheduledChordFailureEvent n r threshold K target) ≤ failureH10)
    (hgrid : (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
        (initializationActualPointScoreFiniteGridLowerEvent
          (n := n) (r := r) target.eval grid (t ^ 2))ᶜ ≤ gridCharge) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostKickMixedPointScoreGoodEvent target n r (u ^ 2))ᶜ ≤
      failureH10 + gridCharge.toReal := by
  have hgridReal : (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        (initializationActualPointScoreFiniteGridLowerEvent
          (n := n) (r := r) target.eval grid (t ^ 2))ᶜ ≤ gridCharge.toReal := by
    change ((initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
        (initializationActualPointScoreFiniteGridLowerEvent
          (n := n) (r := r) target.eval grid (t ^ 2))ᶜ).toReal ≤ gridCharge.toReal
    exact ENNReal.toReal_mono hgridCharge hgrid
  exact measureReal_initializationPostKickMixedPointScoreGoodEvent_compl_le_of_H10GridTail
    hn hr threshold K hthreshold hlog target htarget grid u t mesh failureH10
    gridCharge.toReal hu ht hcover hbudget hH10 hgridReal

/-- Compose the shared-band normal-response tail with the reusable H10 mesh
promotion. The grid and mesh are the affine source grid, so there is no second
discretization or full-entry modulus in the final uniform point-score event. -/
theorem
    measureReal_initializationPostKickMixedPointScoreGoodEvent_compl_le_of_H10SharedNormalBand
    {n r M N : ℕ} (hn : n ≠ 0) (hnpos : 0 < n) (hr : 25 ≤ r)
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1)
    (threshold K : ℝ) (hthreshold : threshold ≤ (n : ℝ) / (2 * (r : ℝ)))
    (hlog : 1 < Real.log (n : ℝ)) (hK : 0 ≤ K)
    (hN : 0 < N) (u failureH10 : ℝ) (hu : 0 < u)
    (hmeshScale : 6 * (Real.log (n : ℝ)) ^ K ≤ (N : ℝ) * u)
    {B A W H targetCap L energyFloor energyCeiling : ℝ}
    (htargetBound : ∀ y, |target.eval y| ≤ targetCap)
    (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H) (hB : 0 ≤ B)
    (htargetCap : 0 ≤ targetCap) (hL : 1 ≤ L)
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hrank : 2 * (M + 3) < r) (henergyFloor : 0 < energyFloor)
    (hTaylorBudget :
      (2 * u + Real.sqrt (r : ℝ) *
        initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
          n r M A L W H (B + targetCap) 2) ^ 2 ≤ energyFloor / 100)
    {goodFailure bandFailure : ENNReal}
    (hgoodFailure :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationFullEntryScaledFactorialCauchyHiddenGoodEvent
          n r B A W H L)ᶜ ≤ goodFailure)
    (hbandFailure :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        ((fun z ↦
          (outerWeightMatrixEnvironmentTuple n r z,
            (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
              n r M z).fst)) ⁻¹'
          initializationActualPointScoreCommonSectionEnergyBandEvent
            (n := n) (r := r) (m := N + 1) (M := M) target
              (exactKickPointScoreUniformSourceGrid N) energyFloor energyCeiling)ᶜ ≤
        bandFailure)
    (hH10 : (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        (exactKickPointH10ScheduledChordFailureEvent n r threshold K target) ≤ failureH10)
    (hchargeFinite : goodFailure + bandFailure +
      ∑ j : Fin (N + 1), ENNReal.ofReal (Real.exp (-(r : ℝ) / 32)) ≠ ⊤) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostKickMixedPointScoreGoodEvent target n r (u ^ 2))ᶜ ≤
      failureH10 + (goodFailure + bandFailure +
        ∑ j : Fin (N + 1), ENNReal.ofReal (Real.exp (-(r : ℝ) / 32))).toReal := by
  have hLlog : 0 ≤ (Real.log (n : ℝ)) ^ K :=
    Real.rpow_nonneg (le_of_lt (by linarith : 0 < Real.log (n : ℝ))) K
  have hmeshBudget : u + 3 * (Real.log (n : ℝ)) ^ K * (2 / (N : ℝ)) ≤ 2 * u :=
    exactKickPointScoreUniformSourceGrid_meshBudget_of_scaledResolution
      hN hu hLlog hmeshScale
  have hcover := exactKickPointScoreUniformSourceGrid_covers hN
  have hgrid :=
    measure_initializationActualPointScoreFiniteGridLowerEvent_compl_le_of_sharedNormalEnergyBand
      hn target (exactKickPointScoreUniformSourceGrid N) htargetBound hA hW hH hB
      htargetCap hL hcenter (by positivity) hrank henergyFloor hTaylorBudget
      hgoodFailure hbandFailure
  exact measureReal_initializationPostKickMixedPointScoreGoodEvent_compl_le_of_H10GridTailENNReal
    hnpos hr threshold K hthreshold hlog target htarget
    (exactKickPointScoreUniformSourceGrid N) u (2 * u) (2 / (N : ℝ)) failureH10
    (goodFailure + bandFailure +
      ∑ j : Fin (N + 1), ENNReal.ofReal (Real.exp (-(r : ℝ) / 32)))
    hchargeFinite hu.le (by positivity) hcover hmeshBudget hH10 (by
      simpa using hgrid)

/-- Select the paper-scale point-score/H10 mesh and discharge its scalar
resolution and Taylor-budget obligations. The shared energy-band failure
probability remains a separate analytic input to the event splice below.

The point threshold is `(log n)^(-(D/3+3/8))/40`, the H10 exponent is
`D/3+3/4`, and the common-band energy floor is `500 u^2`. The extra inverse
log slack in the existing scaled-factorial error schedule absorbs the fixed
`1/40` and the H10 route's section cap `2`. -/
theorem eventually_exactKickPointScoreH10SharedBandScaleCalibration
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) (target : RealTrigPolynomial)
    (htarget : populationNormSq target.eval = 1) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let Kkick := D / 3 + 3 / 8
      let KH10 := D / 3 + 3 / 4
      let u := logarithmicTailTolerance n Kkick / 40
      let N : ℕ := Nat.ceil (6 * (Real.log (n : ℝ)) ^ KH10 / u)
      let q := logarithmicTailTolerance n (D + 5)
      let B := fullEntryGaussianTrainableThreshold n r q
      let W := fullEntryGaussianOuterThreshold n r q
      let L := factorialCauchyAllOrderCalibrationAmplitude r (q / 8)
      let threshold := initializationOuterWeightProjectedEnergyNetThreshold n r
        ((n : ℝ) ^ (-(D + 5)))
      let μ : Measure (InitializationCoordinate n r → ℝ) :=
        initializationProbabilitySpace n r
      25 ≤ r ∧ 0 < u ∧ 0 < N ∧
        6 * (Real.log (n : ℝ)) ^ KH10 ≤ (N : ℝ) * u ∧
        (2 * u + Real.sqrt (r : ℝ) *
          initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
            n r (r / 4) B L W B (B + target.coefficientSum) 2) ^ 2 ≤
          (500 * u ^ 2) / 100 ∧
        1 < Real.log (n : ℝ) ∧
        threshold ≤ (n : ℝ) / (2 * (r : ℝ)) ∧
        μ.real (exactKickPointH10ScheduledChordFailureEvent n r threshold KH10 target) ≤
          100 * (D + 25) * logarithmicTailTolerance n (D + 5) +
            2 * ((n : ℝ) ^ (D + 5))⁻¹ + logarithmicTailTolerance n (D + 5) := by
  let Kkick : ℝ := D / 3 + 3 / 8
  let KH10 : ℝ := D / 3 + 3 / 4
  have hRpos : 0 < R := by linarith
  have hKH10 : 0 < KH10 := by dsimp [KH10]; linarith
  have hTaylor := eventually_scaledFactorialChordActualScoreError_le_scheduledNodeMargin
    hR hD target
  have hratio := eventually_const_mul_logarithmicTailTolerance_succ_lt
    100 Kkick (by norm_num)
  have hH10 := eventually_measureReal_exactKickPointH10ScheduledChordFailureEvent_le
    hR (by linarith : 0 < D + 5) hKH10 target htarget
  have hthreshold := eventually_projectedRowNet_threshold_le_half_div_power_failure
    R (D + 5) hRpos (by linarith)
  have hlog : ∀ᶠ n : ℕ in atTop, 1 < Real.log (n : ℝ) := by
    exact (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_gt_atTop 1)
  have hrank : ∀ᶠ n : ℕ in atTop, 25 ≤ logarithmicHiddenRank R n :=
    (tendsto_logarithmicHiddenRank_atTop hRpos).eventually (eventually_ge_atTop 25)
  filter_upwards [hTaylor, hratio, hH10, hthreshold, hlog, hrank,
    eventually_gt_atTop (1 : ℕ)] with n hTaylor hratio hH10 hthreshold hlog hrank hn
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 5)
  let B := fullEntryGaussianTrainableThreshold n r q
  let W := fullEntryGaussianOuterThreshold n r q
  let L := factorialCauchyAllOrderCalibrationAmplitude r (q / 8)
  let u := logarithmicTailTolerance n Kkick / 40
  let KH10 := D / 3 + 3 / 4
  let N : ℕ := Nat.ceil (6 * (Real.log (n : ℝ)) ^ KH10 / u)
  let threshold := initializationOuterWeightProjectedEnergyNetThreshold n r
    ((n : ℝ) ^ (-(D + 5)))
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let cap := B + target.coefficientSum + frozenResidualNormLogarithmicRadius n (D + 3)
  let uNode := logarithmicTailTolerance n (D + 2) / (8 * (1 + cap))
  have hnpos : 0 < n := Nat.zero_lt_of_lt hn
  have hlogOne : 1 ≤ Real.log (n : ℝ) := by linarith
  have hKkick : 0 < Kkick := by dsimp [Kkick]; linarith
  have hu : 0 < u := by
    dsimp [u]
    exact div_pos (logarithmicTailTolerance_pos hn Kkick) (by norm_num)
  have hN : 0 < N := by
    apply Nat.ceil_pos.mpr
    exact div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by linarith) KH10)) hu
  have hceil : 6 * (Real.log (n : ℝ)) ^ KH10 / u ≤ (N : ℝ) :=
    Nat.le_ceil _
  have hmesh : 6 * (Real.log (n : ℝ)) ^ KH10 ≤ (N : ℝ) * u := by
    have h := (div_le_iff₀ hu).mp hceil
    nlinarith
  have hcap : 0 ≤ cap := by
    dsimp only [cap, B]
    exact add_nonneg (add_nonneg (Real.sqrt_nonneg _) target.coefficientSum_nonneg)
      (frozenResidualNormLogarithmicRadius_nonneg n (D + 3))
  have huNode : 0 ≤ uNode := by
    dsimp only [uNode]
    exact div_nonneg (logarithmicTailTolerance_pos hn (D + 2)).le
      (mul_nonneg (by norm_num) (add_nonneg (by norm_num) hcap))
  have hTaylor' : Real.sqrt (r : ℝ) *
      initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
        n r (r / 4) B L W B (B + target.coefficientSum) 1 ≤
      Real.sqrt ((uNode ^ 2 / 6) / 100) / 8 := by
    simpa only [r, q, B, W, L, cap, uNode] using hTaylor
  let err₁ := initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
    n r (r / 4) B L W B (B + target.coefficientSum) 1
  let err₂ := initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
    n r (r / 4) B L W B (B + target.coefficientSum) 2
  have hroot : Real.sqrt ((uNode ^ 2 / 6) / 100) ≤ uNode := by
    calc
      Real.sqrt ((uNode ^ 2 / 6) / 100) ≤ Real.sqrt (uNode ^ 2) := by
        apply Real.sqrt_le_sqrt
        nlinarith [sq_nonneg uNode]
      _ = uNode := by rw [Real.sqrt_sq_eq_abs, abs_of_nonneg huNode]
  have herr₁ : Real.sqrt (r : ℝ) * err₁ ≤ uNode / 8 := by
    calc
      _ ≤ Real.sqrt ((uNode ^ 2 / 6) / 100) / 8 := by
        simpa only [err₁, uNode] using hTaylor'
      _ ≤ uNode / 8 := by gcongr
  have herrEq : err₂ = 2 * err₁ := by
    simp [err₁, err₂,
      initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope,
      initializationScoreComparisonErrorOfTail]
  have herr₂ : Real.sqrt (r : ℝ) * err₂ ≤ uNode / 4 := by
    rw [herrEq]
    nlinarith [herr₁]
  have hq2 : 0 < logarithmicTailTolerance n (D + 2) :=
    logarithmicTailTolerance_pos hn (D + 2)
  have htol : logarithmicTailTolerance n (D + 2) ≤
      logarithmicTailTolerance n (Kkick + 1) := by
    unfold logarithmicTailTolerance
    apply Real.rpow_le_rpow_of_exponent_le hlogOne
    dsimp [Kkick]
    linarith
  have hnode : uNode ≤ logarithmicTailTolerance n (D + 2) / 8 := by
    dsimp only [uNode]
    have hden : 8 ≤ 8 * (1 + cap) := by nlinarith [hcap]
    exact div_le_div_of_nonneg_left hq2.le (by norm_num) hden
  have hratio' : 100 * logarithmicTailTolerance n (Kkick + 1) <
      logarithmicTailTolerance n Kkick := by
    simpa only [show Kkick + 1 = Kkick + 1 by rfl] using hratio
  have herrSmall : Real.sqrt (r : ℝ) * err₂ ≤ u / 10 := by
    dsimp only [u]
    have hqK : 0 ≤ logarithmicTailTolerance n Kkick :=
      (logarithmicTailTolerance_pos hn Kkick).le
    nlinarith [herr₂, hnode, htol, hratio']
  have hWnonneg : 0 ≤ W := by
    dsimp only [W, fullEntryGaussianOuterThreshold]
    exact Real.sqrt_nonneg _
  have hBnonneg : 0 ≤ B := by
    dsimp only [B, fullEntryGaussianTrainableThreshold]
    exact Real.sqrt_nonneg _
  have hLone : 1 ≤ L := by
    dsimp only [L]
    have hqle : q ≤ 1 := by
      dsimp only [q, logarithmicTailTolerance]
      exact Real.rpow_le_one_of_one_le_of_nonpos hlogOne (by linarith)
    have hqsmall : q / 8 ≤ 20 * (r : ℝ) := by
      have hr25 : 25 ≤ (r : ℝ) := by
        exact_mod_cast (show 25 ≤ r by simpa only [r] using hrank)
      nlinarith [hqle, hr25]
    exact one_le_factorialCauchyAllOrderCalibrationAmplitude (by omega)
      (div_pos (logarithmicTailTolerance_pos hn (D + 5)) (by norm_num)) hqsmall
  have hLnonneg : 0 ≤ L := le_trans (by norm_num) hLone
  have hphaseNonneg :
      0 ≤ initializationFullEntryHiddenTaylorPhaseTail n r W B (r / 4) := by
    unfold initializationFullEntryHiddenTaylorPhaseTail
    positivity
  have hscaledPhaseNonneg :
      0 ≤ initializationFullEntryScaledFactorialCauchyHiddenTaylorPhaseTail
        n r L W B (r / 4) := by
    unfold initializationFullEntryScaledFactorialCauchyHiddenTaylorPhaseTail
    exact mul_nonneg hLnonneg hphaseNonneg
  have hresponseErrorNonneg :
      0 ≤ initializationScoreComparisonErrorOfTail
        ((n : ℝ) * B) W (B + target.coefficientSum) 2
        (initializationFullEntryScaledFactorialCauchyHiddenTaylorPhaseTail
          n r L W B (r / 4)) := by
    unfold initializationScoreComparisonErrorOfTail
    let X : ℝ := (n : ℝ) * B
    have hXnonneg : 0 ≤ X := by
      dsimp [X]
      exact mul_nonneg (Nat.cast_nonneg n) hBnonneg
    have hXW : 0 ≤ X * W := mul_nonneg hXnonneg hWnonneg
    have hsumXW : 0 ≤ X * W + X * W *
        initializationFullEntryScaledFactorialCauchyHiddenTaylorPhaseTail n r L W B (r / 4) :=
      add_nonneg hXW (mul_nonneg hXW hscaledPhaseNonneg)
    have hfirst : 0 ≤ X * initializationFullEntryScaledFactorialCauchyHiddenTaylorPhaseTail
        n r L W B (r / 4) * (X * W + X * W *
          initializationFullEntryScaledFactorialCauchyHiddenTaylorPhaseTail n r L W B (r / 4)) :=
      mul_nonneg (mul_nonneg hXnonneg hscaledPhaseNonneg) hsumXW
    have hsecond : 0 ≤ (B + target.coefficientSum + X) *
        (X * W * initializationFullEntryScaledFactorialCauchyHiddenTaylorPhaseTail
          n r L W B (r / 4)) :=
      mul_nonneg (add_nonneg (add_nonneg hBnonneg target.coefficientSum_nonneg) hXnonneg)
        (mul_nonneg hXW hscaledPhaseNonneg)
    exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (add_nonneg hfirst hsecond)
  have herrNonneg : 0 ≤ err₂ := by
    simpa [err₂,
      initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope,
      initializationFullEntryScaledFactorialCauchyHiddenTaylorPhaseTail,
      initializationScoreComparisonErrorOfTail] using hresponseErrorNonneg
  have hsum : 2 * u + Real.sqrt (r : ℝ) * err₂ ≤ (21 / 10 : ℝ) * u := by
    calc
      2 * u + Real.sqrt (r : ℝ) * err₂ ≤ 2 * u + u / 10 := by
        linarith [herrSmall]
      _ = (21 / 10 : ℝ) * u := by ring
  have hsumNonneg : 0 ≤ 2 * u + Real.sqrt (r : ℝ) * err₂ := by positivity
  have hsumSquare : (2 * u + Real.sqrt (r : ℝ) * err₂) ^ 2 ≤
      ((21 / 10 : ℝ) * u) ^ 2 :=
    (sq_le_sq₀ hsumNonneg (by positivity)).2 hsum
  have hTaylorBudget : (2 * u + Real.sqrt (r : ℝ) * err₂) ^ 2 ≤
      (500 * u ^ 2) / 100 := by
    calc
      _ ≤ ((21 / 10 : ℝ) * u) ^ 2 := hsumSquare
      _ = (441 / 100 : ℝ) * u ^ 2 := by ring
      _ ≤ 5 * u ^ 2 := by
        exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg u)
      _ = (500 * u ^ 2) / 100 := by ring
  have hthreshold' : threshold ≤ (n : ℝ) / (2 * (r : ℝ)) := by
    simpa only [r, threshold] using hthreshold
  have hH10' : μ.real (exactKickPointH10ScheduledChordFailureEvent n r threshold KH10 target) ≤
      100 * (D + 25) * logarithmicTailTolerance n (D + 5) +
        2 * ((n : ℝ) ^ (D + 5))⁻¹ + logarithmicTailTolerance n (D + 5) := by
    simpa only [r, threshold, μ, KH10, show D + 5 + 20 = D + 25 by ring] using hH10
  exact ⟨by simpa only [r] using hrank, hu, hN, hmesh,
    by simpa only [r, q, B, W, L, u, err₂] using hTaylorBudget,
    hlog, hthreshold', hH10'⟩

/-- Compose the paper-scale H10 calibration with the full-entry factorial
good-event calibration, leaving only the shared-band failure as an external
analytic input.

The required band interface is exact: at
`r = logarithmicHiddenRank R n`, `M = r / 4`,
`N = ceil (6 (log n)^KH10 / u)`, and energy floor `500 u^2`, the preimage of
the common-section band over `exactKickPointScoreUniformSourceGrid N` must
have complement bounded by `bandCharge n`.  The theorem does not assume or
construct this charge; it promotes that charge to a real-measure bound for
the interval-uniform literal point-score event. -/
theorem
    eventually_measureReal_initializationPostKickMixedPointScoreGoodEvent_compl_le_of_exactKickH10SharedBandCharge
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) (target : RealTrigPolynomial)
    (htarget : populationNormSq target.eval = 1)
    (bandCeiling : ℕ → ℝ) (bandCharge : ℕ → ENNReal)
    (hband : ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let Kkick := D / 3 + 3 / 8
      let KH10 := D / 3 + 3 / 4
      let u := logarithmicTailTolerance n Kkick / 40
      let N : ℕ := Nat.ceil (6 * (Real.log (n : ℝ)) ^ KH10 / u)
      let μ : Measure (InitializationCoordinate n r → ℝ) :=
        initializationProbabilitySpace n r
      μ (((fun z ↦
        (outerWeightMatrixEnvironmentTuple n r z,
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r (r / 4) z).fst)) ⁻¹'
        initializationActualPointScoreCommonSectionEnergyBandEvent
          (n := n) (r := r) (m := N + 1) (M := r / 4) target
          (exactKickPointScoreUniformSourceGrid N) (500 * u ^ 2)
          (bandCeiling n))ᶜ) ≤ bandCharge n)
    (hbandFinite : ∀ᶠ n : ℕ in atTop, bandCharge n ≠ ⊤) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let Kkick := D / 3 + 3 / 8
      let KH10 := D / 3 + 3 / 4
      let u := logarithmicTailTolerance n Kkick / 40
      let q := logarithmicTailTolerance n (D + 5)
      let N : ℕ := Nat.ceil (6 * (Real.log (n : ℝ)) ^ KH10 / u)
      let μ : Measure (InitializationCoordinate n r → ℝ) :=
        initializationProbabilitySpace n r
      μ.real (initializationPostKickMixedPointScoreGoodEvent target n r (u ^ 2))ᶜ ≤
        (100 * (D + 25) * q + 2 * ((n : ℝ) ^ (D + 5))⁻¹ + q) +
          (ENNReal.ofReal (2 * q) + bandCharge n +
            ∑ j : Fin (N + 1), ENNReal.ofReal (Real.exp (-(r : ℝ) / 32))).toReal := by
  have hcalibration := eventually_exactKickPointScoreH10SharedBandScaleCalibration
    hR hD target htarget
  have hfull := eventually_fullEntryGaussianFailureBudget_sharedQuantile_logarithmicRank_le
    (by linarith : 0 < R) (by linarith : 0 < D + 5)
  have hqOne := eventually_logarithmicTailTolerance_lt
    (by linarith : 0 < D + 5) (by norm_num : (0 : ℝ) < 1)
  filter_upwards [hcalibration, hfull, hqOne, hband, hbandFinite]
    with n hcalibration hfull hqOne hband hbandFinite
  dsimp only at hcalibration hfull hband hbandFinite ⊢
  let r := logarithmicHiddenRank R n
  let Kkick : ℝ := D / 3 + 3 / 8
  let KH10 : ℝ := D / 3 + 3 / 4
  let u := logarithmicTailTolerance n Kkick / 40
  let q := logarithmicTailTolerance n (D + 5)
  let N : ℕ := Nat.ceil (6 * (Real.log (n : ℝ)) ^ KH10 / u)
  let B := fullEntryGaussianTrainableThreshold n r q
  let W := fullEntryGaussianOuterThreshold n r q
  let L := factorialCauchyAllOrderCalibrationAmplitude r (q / 8)
  let threshold := initializationOuterWeightProjectedEnergyNetThreshold n r
    ((n : ℝ) ^ (-(D + 5)))
  let μ : Measure (InitializationCoordinate n r → ℝ) :=
    initializationProbabilitySpace n r
  rcases hcalibration with
    ⟨hr, hu, hN, hmesh, hTaylor, hlog, hthreshold, hH10⟩
  have hnReal : 0 < (n : ℝ) := by
    by_contra h
    have hzero : (n : ℝ) = 0 := le_antisymm (le_of_not_gt h) (by positivity)
    rw [hzero, Real.log_zero] at hlog
    norm_num at hlog
  have hn : 0 < n := by exact_mod_cast hnReal
  have hnBig : 1 < n := by
    by_contra h
    have hnLe : n ≤ 1 := Nat.le_of_not_gt h
    have hnEq : n = 1 := by omega
    subst n
    norm_num at hlog
  have hqPos : 0 < q := logarithmicTailTolerance_pos hnBig (D + 5)
  have hqLeOne : q ≤ 1 := hqOne.le
  have hbudget : fullEntryGaussianFailureBudget n r B B W B ≤ q := by
    simpa only [r, q, B, W] using hfull
  have hrReal : (25 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hqSmall : q / 8 ≤ 20 * (r : ℝ) := by nlinarith
  have hL : 1 ≤ L := by
    dsimp only [L]
    exact one_le_factorialCauchyAllOrderCalibrationAmplitude (by omega) (by positivity)
      hqSmall
  have hB : 0 ≤ B := by dsimp [B, fullEntryGaussianTrainableThreshold]; positivity
  have hW : 0 ≤ W := by dsimp [W, fullEntryGaussianOuterThreshold]; positivity
  have hcenter : 1 ≤ ((n : ℝ) + 1) * B :=
    fullEntryGaussianTrainableThreshold_center (by omega) hqPos hqLeOne
  have htargetBound : ∀ y, |target.eval y| ≤ target.coefficientSum := by
    intro y
    simpa only [Real.norm_eq_abs, RealTrigPolynomial.coefficientSum] using
      target.norm_eval_le_coefficient_sum y
  have hMRank : 2 * (r / 4 + 3) < r := by omega
  have hfloor : 0 < 500 * u ^ 2 := by positivity
  have hTaylor' :
      (2 * u + Real.sqrt (r : ℝ) *
        initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
          n r (r / 4) B L W B (B + target.coefficientSum) 2) ^ 2 ≤
        (500 * u ^ 2) / 100 := by
    simpa only [r, q, B, W, L, u] using hTaylor
  have hH10' :
      μ.real (exactKickPointH10ScheduledChordFailureEvent n r threshold KH10 target) ≤
        100 * (D + 25) * q + 2 * ((n : ℝ) ^ (D + 5))⁻¹ + q := by
    simpa only [μ, r, q, threshold, KH10] using hH10
  have hgood :=
    initialization_fullEntryScaledFactorialCauchyHiddenGoodEvent_compl_measure_le_calibrated
      n r B B W B (Nat.ne_of_gt hn) (by omega) (δ := q / 8) (by positivity)
      hqSmall hB hB hW hB
  have hgood' :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationFullEntryScaledFactorialCauchyHiddenGoodEvent n r B B W B L)ᶜ ≤
        ENNReal.ofReal (2 * q) := by
    calc
      _ ≤ ENNReal.ofReal (fullEntryGaussianFailureBudget n r B B W B + q / 8) := by
        simpa only [L] using hgood
      _ ≤ ENNReal.ofReal (2 * q) := ENNReal.ofReal_le_ofReal (by linarith)
  have hband' :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        ((fun z ↦
          (outerWeightMatrixEnvironmentTuple n r z,
            (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
              n r (r / 4) z).fst)) ⁻¹'
          initializationActualPointScoreCommonSectionEnergyBandEvent
            (n := n) (r := r) (m := N + 1) (M := r / 4) target
              (exactKickPointScoreUniformSourceGrid N) (500 * u ^ 2)
              (bandCeiling n))ᶜ ≤ bandCharge n := by
    simpa only [r, u, N, μ] using hband
  have hnormalFinite :
      (∑ j : Fin (N + 1), ENNReal.ofReal (Real.exp (-(r : ℝ) / 32))) ≠ ⊤ := by
    apply ENNReal.sum_ne_top.mpr
    intro j hj
    exact ENNReal.ofReal_ne_top
  have hchargeFinite : ENNReal.ofReal (2 * q) + bandCharge n +
      ∑ j : Fin (N + 1), ENNReal.ofReal (Real.exp (-(r : ℝ) / 32)) ≠ ⊤ := by
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
      ⟨ENNReal.ofReal_ne_top, hbandFinite⟩, hnormalFinite⟩
  have hK : 0 ≤ KH10 := by dsimp [KH10]; linarith
  have hscore :=
    measureReal_initializationPostKickMixedPointScoreGoodEvent_compl_le_of_H10SharedNormalBand
      (Nat.ne_of_gt hn) hn hr target htarget threshold KH10 hthreshold hlog hK hN u
      (100 * (D + 25) * q + 2 * ((n : ℝ) ^ (D + 5))⁻¹ + q) hu hmesh
      (B := B) (A := B) (W := W) (H := B)
      (targetCap := target.coefficientSum) (L := L) (energyFloor := 500 * u ^ 2)
      (energyCeiling := bandCeiling n) htargetBound hB hW hB hB
      target.coefficientSum_nonneg hL hcenter hMRank hfloor hTaylor' hgood' hband' hH10'
      hchargeFinite
  simpa only [μ, r, q, Kkick, KH10, u, N] using hscore

/-- The zeroth-order part of the already scheduled H10 event controls the
literal exact point-score vector on the entire source interval. -/
theorem exactKickPointH10Scheduled_pointScore_norm_le_of_not_mem_failureEvent
    {n r : ℕ} (hn : 0 < n) (hr : 25 ≤ r) (threshold K : ℝ)
    (hthreshold : threshold ≤ (n : ℝ) / (2 * (r : ℝ)))
    (hlog : 1 < Real.log (n : ℝ))
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∉ exactKickPointH10ScheduledChordFailureEvent n r threshold K target) :
    ∀ x ∈ Icc (-1 : ℝ) 1,
      ‖initialHiddenKickPointScoreEuclideanVector (nonAmplitudeEnvironmentTuple n r z)
        target.eval (initializationOutputAmplitudeVector n r z)
        (decodeInitialization z).1 x‖ ≤ 3 * (Real.log (n : ℝ)) ^ K := by
  have h := (exactKickPointH10ScheduledChord_bounds_of_not_mem_failureEvent
    hn hr threshold K hthreshold hlog target htarget z hz).2.2.2
  intro x hx
  have hzero := h ⟨0, by omega⟩ x hx
  rw [norm_initialHiddenKickPointScoreEuclideanVector]
  simpa [initialHiddenKickPointScoreIteratedDerivative, initialKickKernelIteratedDerivative,
    initialHiddenKickPointScore,
    exactKickH10FixedFromEnvironment_nonAmplitudeEnvironmentTuple] using hzero

#print axioms exactKickPointH10Scheduled_pointScore_norm_le_of_not_mem_failureEvent

end

end MMNNTrain
