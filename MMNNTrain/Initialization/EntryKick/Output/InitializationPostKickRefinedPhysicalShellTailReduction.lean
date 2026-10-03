import MMNNTrain.Initialization.EntryKick.Schedules.InitializationPostKickRefinedPhysicalShellSafeBudget
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedBlockUnitIntervalMeshEnergyTail
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedBlockUnitIntervalMeshEnergyGoodEvent
import MMNNTrain.Initialization.Trajectory.InitializationStoppedRegionFullEntryProbability
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryFactorialCauchyHiddenGoodEventFailure
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryGaussianBudgetLogarithmicRank
import MMNNTrain.Initialization.SourceOutput.InitializationUnitIntervalMeshEnergyGoodEventCalibration

/-!
# Probabilistic reduction for the refined post-kick physical shell

The initialized order-two field is already controlled by the source-mesh and
row-energy tail.  The only genuinely new probabilistic object is therefore
the order-two derivative of the first-kick correction.  This file isolates
that charge exactly and proves a tail ledger with no coordinatewise `n * P`
envelope.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- Physical order-two derivative before the kick. -/
def initializationInitialPhysicalHiddenSecondDerivative
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ)
    (i : Fin r) (x : ℝ) : ℝ :=
  iteratedDerivWithin 2
    (hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i)
    (Icc (-1 : ℝ) 1) x

/-- Exact physical order-two derivative contributed by the nonlinear first
kick.  It is defined as the literal post-minus-pre field, so no expansion or
coordinate envelope is inserted. -/
def initializationPostFirstKickPhysicalSecondDerivativeCorrection
    {n r : ℕ} (target : RealTrigPolynomial) (expansion : ℝ)
    (z : InitializationCoordinate n r → ℝ) (i : Fin r) (x : ℝ) : ℝ :=
  iteratedDerivWithin 2
      (hiddenCoordinate (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1
            (decodeInitialization z).2 target.eval)
          (etaKick n r expansion)) i)
      (Icc (-1 : ℝ) 1) x -
    initializationInitialPhysicalHiddenSecondDerivative z i x

/-- The sole new derivative-family charge: some physical order-two kick
correction exceeds `kickBound`. -/
def initializationPostFirstKickPhysicalSecondDerivativeCorrectionTailEvent
    (n r : ℕ) (target : RealTrigPolynomial) (expansion kickBound : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  {z | ∃ i : Fin r, ∃ x ∈ Icc (-1 : ℝ) 1,
    kickBound <
      |initializationPostFirstKickPhysicalSecondDerivativeCorrection
        target expansion z i x|}

/-- Full-entry deterministic cap for the kick correction alone.  Unlike the
coarse post-kick shell, this contains no initialized hidden-weight envelope
`H`: it charges only the population-gradient displacement. -/
def initializationPostFirstKickPhysicalSecondDerivativeCorrectionFullEntryCap
    (n r : ℕ) (B A W : ℝ) (target : RealTrigPolynomial) (expansion : ℝ) : ℝ :=
  |etaKick n r expansion| * (n : ℝ) *
    (((n : ℝ) * A * W) * (B + (n : ℝ) * A + target.coefficientSum))

/-- On full entry, the exact physical second derivative of the kick
correction is controlled by the gradient displacement, without paying for
the initialized hidden weights a second time. -/
theorem fullEntryEvent_abs_postFirstKickPhysicalSecondDerivativeCorrection_le
    {n r : ℕ} (hn : n ≠ 0)
    (B A W H : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (target : RealTrigPolynomial) (expansion : ℝ)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ fullEntryEvent n r B A W H)
    (i : Fin r) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    |initializationPostFirstKickPhysicalSecondDerivativeCorrection
        target expansion z i x| ≤
      initializationPostFirstKickPhysicalSecondDerivativeCorrectionFullEntryCap
        n r B A W target expansion := by
  let fixed := (decodeInitialization z).1
  let initial := (decodeInitialization z).2
  let gradient := populationGradient fixed initial target.eval
  let post := simultaneousStep initial gradient (etaKick n r expansion)
  let D := ((n : ℝ) * A * W) *
    (B + (n : ℝ) * A + target.coefficientSum)
  have hpoint (u : ℝ) :
      hiddenCoordinate fixed post i u - hiddenCoordinate fixed initial i u =
        -etaKick n r expansion * hiddenCoordinate fixed gradient i u := by
    dsimp only [post]
    rw [← parameterPerturb_neg_eq_simultaneousStep]
    rw [hiddenCoordinate_parameterPerturb]
    simp only [hiddenDirectionalVariation, hiddenCoordinate]
    ring
  have hpost : ContDiff ℝ 2 (hiddenCoordinate fixed post i) := by
    dsimp only [fixed, post, initial, gradient]
    unfold hiddenCoordinate innerFeature
    fun_prop
  have hinitial : ContDiff ℝ 2 (hiddenCoordinate fixed initial i) := by
    dsimp only [fixed, initial]
    unfold hiddenCoordinate innerFeature
    fun_prop
  have hcorrection :
      initializationPostFirstKickPhysicalSecondDerivativeCorrection
          target expansion z i x =
        -etaKick n r expansion * iteratedDerivWithin 2
          (hiddenCoordinate fixed gradient i) (Icc (-1 : ℝ) 1) x := by
    unfold initializationPostFirstKickPhysicalSecondDerivativeCorrection
      initializationInitialPhysicalHiddenSecondDerivative
    change iteratedDerivWithin 2 (hiddenCoordinate fixed post i) (Icc (-1 : ℝ) 1) x -
        iteratedDerivWithin 2 (hiddenCoordinate fixed initial i) (Icc (-1 : ℝ) 1) x = _
    rw [← iteratedDerivWithin_sub hx (uniqueDiffOn_Icc (by norm_num))
      hpost.contDiffWithinAt hinitial.contDiffWithinAt]
    calc
      iteratedDerivWithin 2
          (hiddenCoordinate fixed post i - hiddenCoordinate fixed initial i)
          (Icc (-1 : ℝ) 1) x =
        iteratedDerivWithin 2
          (fun u => -etaKick n r expansion * hiddenCoordinate fixed gradient i u)
          (Icc (-1 : ℝ) 1) x := by
            exact (iteratedDerivWithin_congr (n := 2) (s := Icc (-1 : ℝ) 1)
              (fun u _hu => by simpa only [Pi.sub_apply] using hpoint u)) hx
      _ = _ := by rw [iteratedDerivWithin_const_mul_field]
  have ht : (x + 1) / 2 ∈ Icc (0 : ℝ) 1 := by
    constructor <;> linarith [hx.1, hx.2]
  have hsource := norm_iteratedDerivWithin_sourceTaylorRescaled_hiddenCoordinate_le
    2 (by norm_num) fixed gradient i ((x + 1) / 2) ht
  have hchain :=
    iteratedDerivWithin_sourceTaylorRescaled_hiddenCoordinate_eq_pow_mul_physical
      fixed gradient i 2 hx
  have hfrequency (j : Fin n) : |fixed.innerFrequency j| ≤ 1 := by
    dsimp only [fixed]
    exact abs_le.mpr
      ((fullEntryEvent_decoded_fixed_mem_compactUniformFixedBlock B A W H z hz).1 j)
  have hgradient (j : Fin n) : |gradient.hiddenWeight i j| ≤ D := by
    dsimp only [gradient, fixed, initial, D]
    exact fullEntryEvent_abs_decodedPopulationGradient_hiddenWeight_le
      B A W H hB hA hW z hz target i j
  have hD : 0 ≤ D := by
    dsimp only [D]
    exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hA) hW)
      (add_nonneg (add_nonneg hB (mul_nonneg (Nat.cast_nonneg n) hA))
        target.coefficientSum_nonneg)
  have hsum :
      (∑ j, |gradient.hiddenWeight i j| * |2 * fixed.innerFrequency j| ^ 2) ≤
        (n : ℝ) * (D * 4) := by
    calc
      _ ≤ ∑ _j : Fin n, D * 4 := by
        apply Finset.sum_le_sum
        intro j _
        have hfreq : |2 * fixed.innerFrequency j| ≤ 2 := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          nlinarith [hfrequency j, abs_nonneg (fixed.innerFrequency j)]
        apply mul_le_mul (hgradient j) ?_ (sq_nonneg _) hD
        convert pow_le_pow_left₀ (abs_nonneg _) hfreq 2 using 1 <;> norm_num
      _ = (n : ℝ) * (D * 4) := by simp
  rw [hchain, norm_mul] at hsource
  norm_num [Real.norm_eq_abs] at hsource
  have hphysical :
      |iteratedDerivWithin 2 (hiddenCoordinate fixed gradient i)
          (Icc (-1 : ℝ) 1) x| ≤ (n : ℝ) * D := by
    have hsource' :
        4 * |iteratedDerivWithin 2 (hiddenCoordinate fixed gradient i)
            (Icc (-1 : ℝ) 1) x| ≤
          ∑ j, |gradient.hiddenWeight i j| * |2 * fixed.innerFrequency j| ^ 2 := by
      simpa only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] using hsource
    have htotal := hsource'.trans hsum
    nlinarith
  rw [hcorrection, abs_mul, abs_neg]
  exact (mul_le_mul_of_nonneg_left hphysical (abs_nonneg _)).trans_eq (by
    unfold initializationPostFirstKickPhysicalSecondDerivativeCorrectionFullEntryCap
    dsimp only [D]
    ring)

/-- The manuscript kick rate cancels the apparent extra width in the
correction cap.  Only the natural hidden-gradient scale `n * A * W` remains. -/
theorem initializationPostFirstKickPhysicalSecondDerivativeCorrectionFullEntryCap_eq
    {n r : ℕ} (hn : n ≠ 0)
    (B A W : ℝ) (target : RealTrigPolynomial) (expansion : ℝ) :
    initializationPostFirstKickPhysicalSecondDerivativeCorrectionFullEntryCap
        n r B A W target expansion =
      Real.sqrt (r : ℝ) * |expansion| *
        (((n : ℝ) * A * W) *
          (B + (n : ℝ) * A + target.coefficientSum)) := by
  unfold initializationPostFirstKickPhysicalSecondDerivativeCorrectionFullEntryCap
  have heta : |etaKick n r expansion| * (n : ℝ) =
      Real.sqrt (r : ℝ) * |expansion| := by
    calc
      |etaKick n r expansion| * (n : ℝ) =
          |etaKick n r expansion| * |(n : ℝ)| := by
            exact congrArg (fun t : ℝ => |etaKick n r expansion| * t)
              (abs_of_nonneg (Nat.cast_nonneg n)).symm
      _ = |etaKick n r expansion * (n : ℝ)| := (abs_mul _ _).symm
      _ = |(n : ℝ) * etaKick n r expansion| := by rw [mul_comm]
      _ = |Real.sqrt (r : ℝ) * expansion| := by
        rw [width_mul_etaKick expansion hn]
      _ = Real.sqrt (r : ℝ) * |expansion| := by
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [← mul_assoc, heta]
  ring

/-- The isolated correction event at the deterministic full-entry cap is
charged by the already-proved full-entry Gaussian tail. -/
theorem initialization_postFirstKickPhysicalSecondDerivativeCorrectionTailEvent_measureReal_le_fullEntryTailBound
    {n r : ℕ} (hn : n ≠ 0)
    (B A W H : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (target : RealTrigPolynomial) (expansion : ℝ) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (initializationPostFirstKickPhysicalSecondDerivativeCorrectionTailEvent
        n r target expansion
          (initializationPostFirstKickPhysicalSecondDerivativeCorrectionFullEntryCap
            n r B A W target expansion)) ≤
      fullEntryTailBound n r B A W H := by
  let μ : Measure (InitializationCoordinate n r → ℝ) :=
    initializationProbabilitySpace n r
  let tail := initializationPostFirstKickPhysicalSecondDerivativeCorrectionTailEvent
    n r target expansion
      (initializationPostFirstKickPhysicalSecondDerivativeCorrectionFullEntryCap
        n r B A W target expansion)
  have hsubset : tail ⊆ (fullEntryEvent n r B A W H)ᶜ := by
    intro z htail hzEntry
    obtain ⟨i, x, hx, hlt⟩ := htail
    exact (not_lt_of_ge
      (fullEntryEvent_abs_postFirstKickPhysicalSecondDerivativeCorrection_le
        hn B A W H hB hA hW target expansion hzEntry i hx)) hlt
  have hmono : μ.real tail ≤ μ.real (fullEntryEvent n r B A W H)ᶜ :=
    measureReal_mono hsubset (measure_ne_top _ _)
  have hentry := initialization_fullEntry_measure_lower_bound
    n r hB hA hW hH
  have hcomplement :
      μ.real (fullEntryEvent n r B A W H) +
      μ.real (fullEntryEvent n r B A W H)ᶜ = 1 :=
    probReal_add_probReal_compl (measurableSet_fullEntryEvent n r B A W H)
  dsimp only [μ] at hcomplement
  dsimp only [μ, tail] at hmono ⊢
  have hcomp :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
          (fullEntryEvent n r B A W H)ᶜ ≤ fullEntryTailBound n r B A W H := by
    change 1 - fullEntryTailBound n r B A W H ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (fullEntryEvent n r B A W H) at hentry
    linarith
  exact le_trans hmono hcomp

/-- At the manuscript logarithmic hidden rank and shared Gaussian quantiles,
the isolated physical second-derivative correction costs at most the selected
inverse-logarithmic failure budget.  The threshold is the exact deterministic
full-entry correction cap, so this adds no coordinatewise derivative-family
union bound. -/
theorem eventually_initialization_postFirstKickPhysicalSecondDerivativeCorrectionTailEvent_measureReal_le_logarithmicTailTolerance
    (target : RealTrigPolynomial) (expansion : ℝ)
    {R D : ℝ} (hR : 0 < R) (hD : 0 < D) :
    ∀ᶠ n : ℕ in Filter.atTop,
      let r := logarithmicHiddenRank R n
      let δ := logarithmicTailTolerance n D
      let T := fullEntryGaussianTrainableThreshold n r δ
      let O := fullEntryGaussianOuterThreshold n r δ
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostFirstKickPhysicalSecondDerivativeCorrectionTailEvent
          n r target expansion
            (initializationPostFirstKickPhysicalSecondDerivativeCorrectionFullEntryCap
              n r T T O target expansion)) ≤ δ := by
  have hbudget :=
    eventually_fullEntryGaussianFailureBudget_sharedQuantile_logarithmicRank_le hR hD
  filter_upwards [hbudget, Filter.eventually_gt_atTop 1] with n hbudget hn
  let r := logarithmicHiddenRank R n
  let δ := logarithmicTailTolerance n D
  let T := fullEntryGaussianTrainableThreshold n r δ
  let O := fullEntryGaussianOuterThreshold n r δ
  have hn0 : n ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt hn)
  dsimp only [r, δ, T, O] at hbudget ⊢
  have htail :=
    initialization_postFirstKickPhysicalSecondDerivativeCorrectionTailEvent_measureReal_le_fullEntryTailBound
      (r := logarithmicHiddenRank R n) hn0 T T O T
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) target expansion
  exact htail.trans (by
    simpa only [fullEntryTailBound, fullEntryGaussianFailureBudget] using hbudget)

/-- The initialized mesh envelope after conversion from `[0,1]` to physical
coordinates. -/
def initializationInitialPhysicalSecondDerivativeMeshEnvelope
    (n r N : ℕ) (nodeBound energyBound : ℝ) : ℝ :=
  (nodeBound +
    (Real.sqrt energyBound * (Real.sqrt (n : ℝ) * 8)) * (N : ℝ)⁻¹) / 4

/-- The refined common coordinate cap is the initialized mesh envelope plus
the exact first-kick correction cap. -/
def initializationPostFirstKickRefinedSecondDerivativeCoordinateCap
    (n r N : ℕ) (nodeBound energyBound kickBound : ℝ) : ℝ :=
  initializationInitialPhysicalSecondDerivativeMeshEnvelope
    n r N nodeBound energyBound + kickBound

/-- Outside the existing mesh/energy bad event and the one new correction
charge, every post-kick physical second derivative has the refined cap. -/
theorem abs_postFirstKick_physicalHiddenSecondDerivative_le_of_mesh_and_correction
    {n r N : ℕ} (hN : 0 < N)
    (target : RealTrigPolynomial) (expansion nodeBound energyBound kickBound : ℝ)
    {z : InitializationCoordinate n r → ℝ}
    (hmesh : z ∉ initializationSourceGridEnergyMeshBadEvent n r
      (unitIntervalMesh N) {2} nodeBound energyBound)
    (hfrequency : initializationUniformFixedBlock n r z ∈
      uniformFixedBlockInnerFrequencyUnitEvent n)
    (hcorrection : z ∉
      initializationPostFirstKickPhysicalSecondDerivativeCorrectionTailEvent
        n r target expansion kickBound)
    (i : Fin r) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    |iteratedDerivWithin 2
        (hiddenCoordinate (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1
              (decodeInitialization z).2 target.eval)
            (etaKick n r expansion)) i)
        (Icc (-1 : ℝ) 1) x| ≤
      initializationPostFirstKickRefinedSecondDerivativeCoordinateCap
        n r N nodeBound energyBound kickBound := by
  let E := nodeBound +
    (Real.sqrt energyBound * (Real.sqrt (n : ℝ) * 8)) * (N : ℝ)⁻¹
  have ht : (x + 1) / 2 ∈ Icc (0 : ℝ) 1 := by
    constructor <;> linarith [hx.1, hx.2]
  have hrescaled :=
    abs_iteratedDerivWithin_sourceTaylorRescaled_hiddenCoordinate_le_of_actual_unitIntervalMesh_energy
      N {2} 2 nodeBound hN (by simp) hmesh hfrequency i ht
  have hchain :=
    iteratedDerivWithin_sourceTaylorRescaled_hiddenCoordinate_eq_pow_mul_physical
      (decodeInitialization z).1 (decodeInitialization z).2 i 2 hx
  have hinitial :
      |initializationInitialPhysicalHiddenSecondDerivative z i x| ≤ E / 4 := by
    rw [hchain, abs_mul] at hrescaled
    norm_num at hrescaled
    simpa only [initializationInitialPhysicalHiddenSecondDerivative, E] using
      (show |iteratedDerivWithin 2
          (hiddenCoordinate (decodeInitialization z).1
            (decodeInitialization z).2 i) (Icc (-1 : ℝ) 1) x| ≤ E / 4 by
        linarith)
  have hkick :
      |initializationPostFirstKickPhysicalSecondDerivativeCorrection
        target expansion z i x| ≤ kickBound := by
    by_contra hnot
    apply hcorrection
    exact ⟨i, x, hx, lt_of_not_ge hnot⟩
  rw [show iteratedDerivWithin 2
        (hiddenCoordinate (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1
              (decodeInitialization z).2 target.eval)
            (etaKick n r expansion)) i) (Icc (-1 : ℝ) 1) x =
      initializationInitialPhysicalHiddenSecondDerivative z i x +
        initializationPostFirstKickPhysicalSecondDerivativeCorrection
          target expansion z i x by
      unfold initializationPostFirstKickPhysicalSecondDerivativeCorrection
      ring]
  calc
    _ ≤ |initializationInitialPhysicalHiddenSecondDerivative z i x| +
        |initializationPostFirstKickPhysicalSecondDerivativeCorrection
          target expansion z i x| := abs_add_le _ _
    _ ≤ E / 4 + kickBound := add_le_add hinitial hkick
    _ = initializationPostFirstKickRefinedSecondDerivativeCoordinateCap
        n r N nodeBound energyBound kickBound := by
      unfold initializationPostFirstKickRefinedSecondDerivativeCoordinateCap
        initializationInitialPhysicalSecondDerivativeMeshEnvelope
      rfl

/-- The actual refined derivative good event: the existing almost-sure
frequency/mesh/energy event intersected with avoidance of the one new kick
correction charge. -/
def initializationPostFirstKickRefinedSecondDerivativeGoodEvent
    (n r N : ℕ) (target : RealTrigPolynomial) (expansion nodeBound energyBound
      kickBound : ℝ) : Set (InitializationCoordinate n r → ℝ) :=
  initializationUnitIntervalMeshEnergyGoodEvent n r N {2} nodeBound energyBound ∩
    (initializationPostFirstKickPhysicalSecondDerivativeCorrectionTailEvent
      n r target expansion kickBound)ᶜ

/-- Membership in the refined derivative good event gives the literal
uniform post-kick order-two field bound. -/
theorem initializationPostFirstKickRefinedSecondDerivativeGoodEvent_bound
    {n r N : ℕ} (hN : 0 < N)
    (target : RealTrigPolynomial) (expansion nodeBound energyBound kickBound : ℝ)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostFirstKickRefinedSecondDerivativeGoodEvent
      n r N target expansion nodeBound energyBound kickBound)
    (i : Fin r) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    |iteratedDerivWithin 2
        (hiddenCoordinate (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1
              (decodeInitialization z).2 target.eval)
            (etaKick n r expansion)) i)
        (Icc (-1 : ℝ) 1) x| ≤
      initializationPostFirstKickRefinedSecondDerivativeCoordinateCap
        n r N nodeBound energyBound kickBound := by
  exact abs_postFirstKick_physicalHiddenSecondDerivative_le_of_mesh_and_correction
    hN target expansion nodeBound energyBound kickBound hz.1.2 hz.1.1 hz.2 i hx

/-- A coordinate second-derivative cap gives the corresponding Lipschitz
bound for the exact post-kick tangent coordinate. -/
theorem abs_initializationPostFirstKickTangentVector_apply_sub_le_of_refinedSecondDerivativeGoodEvent
    {n r N : ℕ} (hN : 0 < N)
    (target : RealTrigPolynomial) (expansion nodeBound energyBound kickBound : ℝ)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostFirstKickRefinedSecondDerivativeGoodEvent
      n r N target expansion nodeBound energyBound kickBound)
    (i : Fin r) {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1)
    (hy : y ∈ Icc (-1 : ℝ) 1) :
    |initializationPostFirstKickTangentVector target expansion z y i -
        initializationPostFirstKickTangentVector target expansion z x i| ≤
      initializationPostFirstKickRefinedSecondDerivativeCoordinateCap
        n r N nodeBound energyBound kickBound * |y - x| := by
  let fixed := (decodeInitialization z).1
  let post := simultaneousStep (decodeInitialization z).2
    (populationGradient (decodeInitialization z).1
      (decodeInitialization z).2 target.eval)
    (etaKick n r expansion)
  let f : ℝ → ℝ := hiddenCoordinate fixed post i
  let C := initializationPostFirstKickRefinedSecondDerivativeCoordinateCap
    n r N nodeBound energyBound kickBound
  have hf : ContDiff ℝ 2 f := by
    dsimp only [f, fixed, post]
    unfold hiddenCoordinate innerFeature
    fun_prop
  have hsecond (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
      ‖deriv (deriv f) t‖ ≤ C := by
    rw [show deriv (deriv f) = iteratedDeriv 2 f by
      rw [show (2 : ℕ) = 1 + 1 by norm_num, iteratedDeriv_succ,
        iteratedDeriv_one]]
    rw [← iteratedDerivWithin_eq_iteratedDeriv
      (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1)) hf.contDiffAt ht,
      Real.norm_eq_abs]
    simpa only [f, fixed, post, C] using
      initializationPostFirstKickRefinedSecondDerivativeGoodEvent_bound
        hN target expansion nodeBound energyBound kickBound hz i ht
  have hderiv : |deriv f y - deriv f x| ≤ C * |y - x| := by
    rw [← Real.norm_eq_abs, ← Real.norm_eq_abs (y - x)]
    exact Convex.norm_image_sub_le_of_norm_deriv_le
      (f := deriv f) (s := Icc (-1 : ℝ) 1)
      (fun _ _ ↦ hf.differentiable_deriv_two _) hsecond
      (convex_Icc (-1 : ℝ) 1) hx hy
  simp only [initializationPostFirstKickTangentVector,
    hiddenCurveCompactifiedDividedDifferenceEuclideanVector_apply,
    hiddenCurveCompactifiedDividedDifference,
    hiddenCoordinateCompactifiedDividedDifference, ite_eq_left]
  simpa only [f, fixed, post, C] using hderiv

/-- The refined event yields the Euclidean tangent-Lipschitz constant with
only the unavoidable `sqrt r` aggregation factor. -/
theorem norm_initializationPostFirstKickTangentVector_sub_le_of_refinedSecondDerivativeGoodEvent
    {n r N : ℕ} (hN : 0 < N)
    (target : RealTrigPolynomial) (expansion nodeBound energyBound kickBound : ℝ)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostFirstKickRefinedSecondDerivativeGoodEvent
      n r N target expansion nodeBound energyBound kickBound)
    (hcap : 0 ≤ initializationPostFirstKickRefinedSecondDerivativeCoordinateCap
      n r N nodeBound energyBound kickBound)
    {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1) :
    ‖initializationPostFirstKickTangentVector target expansion z y -
        initializationPostFirstKickTangentVector target expansion z x‖ ≤
      (Real.sqrt (r : ℝ) *
        initializationPostFirstKickRefinedSecondDerivativeCoordinateCap
          n r N nodeBound energyBound kickBound) * |y - x| := by
  let C := initializationPostFirstKickRefinedSecondDerivativeCoordinateCap
    n r N nodeBound energyBound kickBound
  have hcoordinate (i : Fin r) :
      |(initializationPostFirstKickTangentVector target expansion z y -
        initializationPostFirstKickTangentVector target expansion z x) i| ≤
          C * |y - x| := by
    simpa only [PiLp.sub_apply, C] using
      abs_initializationPostFirstKickTangentVector_apply_sub_le_of_refinedSecondDerivativeGoodEvent
        hN target expansion nodeBound energyBound kickBound hz i hx hy
  have henergy :
      (∑ i, |(initializationPostFirstKickTangentVector target expansion z y -
        initializationPostFirstKickTangentVector target expansion z x) i| ^ 2) ≤
        (r : ℝ) * (C * |y - x|) ^ 2 := by
    calc
      _ ≤ ∑ _i : Fin r, (C * |y - x|) ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        exact pow_le_pow_left₀ (abs_nonneg _) (hcoordinate i) 2
      _ = (r : ℝ) * (C * |y - x|) ^ 2 := by simp
  rw [EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs]
  calc
    _ ≤ Real.sqrt ((r : ℝ) * (C * |y - x|) ^ 2) := Real.sqrt_le_sqrt henergy
    _ = Real.sqrt (r : ℝ) * (C * |y - x|) := by
      rw [Real.sqrt_mul (Nat.cast_nonneg r), Real.sqrt_sq_eq_abs,
        abs_of_nonneg (mul_nonneg hcap (abs_nonneg _))]
    _ = (Real.sqrt (r : ℝ) * C) * |y - x| := by ring

/-- Ordered scalar Taylor remainder under the refined event. -/
theorem abs_postFirstKick_hiddenCoordinate_sub_tangent_le_of_le_of_refinedSecondDerivativeGoodEvent
    {n r N : ℕ} (hN : 0 < N)
    (target : RealTrigPolynomial) (expansion nodeBound energyBound kickBound : ℝ)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostFirstKickRefinedSecondDerivativeGoodEvent
      n r N target expansion nodeBound energyBound kickBound)
    (i : Fin r) {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1)
    (hy : y ∈ Icc (-1 : ℝ) 1) (hxy : x ≤ y) :
    |hiddenCoordinate (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1
              (decodeInitialization z).2 target.eval)
            (etaKick n r expansion)) i y -
        (hiddenCoordinate (decodeInitialization z).1
            (simultaneousStep (decodeInitialization z).2
              (populationGradient (decodeInitialization z).1
                (decodeInitialization z).2 target.eval)
              (etaKick n r expansion)) i x +
          (y - x) * initializationPostFirstKickTangentVector
            target expansion z x i)| ≤
      initializationPostFirstKickRefinedSecondDerivativeCoordinateCap
        n r N nodeBound energyBound kickBound * (y - x) ^ 2 := by
  let fixed := (decodeInitialization z).1
  let post := simultaneousStep (decodeInitialization z).2
    (populationGradient (decodeInitialization z).1
      (decodeInitialization z).2 target.eval) (etaKick n r expansion)
  let f : ℝ → ℝ := hiddenCoordinate fixed post i
  let C := initializationPostFirstKickRefinedSecondDerivativeCoordinateCap
    n r N nodeBound energyBound kickBound
  by_cases heq : x = y
  · subst y
    simp
  · have hxy' : x < y := lt_of_le_of_ne hxy heq
    have hf : ContDiff ℝ 2 f := by
      dsimp only [f, fixed, post]
      unfold hiddenCoordinate innerFeature
      fun_prop
    have hsecond : ∀ t ∈ Icc x y,
        ‖iteratedDerivWithin 2 f (Icc x y) t‖ ≤ C := by
      intro t ht
      have htSource : t ∈ Icc (-1 : ℝ) 1 :=
        ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hxy')
          hf.contDiffAt ht,
        ← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num))
          hf.contDiffAt htSource,
        Real.norm_eq_abs]
      simpa only [f, fixed, post, C] using
        initializationPostFirstKickRefinedSecondDerivativeGoodEvent_bound
          hN target expansion nodeBound energyBound kickBound hz i htSource
    have htaylor := taylor_mean_remainder_bound
      (f := f) (a := x) (b := y) (C := C) (x := y) (n := 1)
        hxy hf.contDiffOn ⟨hxy, le_rfl⟩ hsecond
    have hfirst : iteratedDerivWithin 1 f (Icc x y) x =
        initializationPostFirstKickTangentVector target expansion z x i := by
      rw [iteratedDerivWithin_one]
      change derivWithin (hiddenCoordinate fixed post i) (Icc x y) x =
        hiddenCoordinateCompactifiedDividedDifference fixed post i x x
      rw [(hasDerivAt_hiddenCoordinate fixed post i x).hasDerivWithinAt.derivWithin
          ((uniqueDiffOn_Icc hxy').uniqueDiffWithinAt (left_mem_Icc.mpr hxy)),
        hiddenCoordinateCompactifiedDividedDifference, if_pos rfl,
        (hasDerivAt_hiddenCoordinate fixed post i x).deriv]
    have hpoly : taylorWithinEval f 1 (Icc x y) x y =
        f x + (y - x) * initializationPostFirstKickTangentVector
          target expansion z x i := by
      rw [show (1 : ℕ) = 0 + 1 by norm_num, taylorWithinEval_succ,
        taylor_within_zero_eval, hfirst]
      norm_num
    rw [hpoly, Real.norm_eq_abs] at htaylor
    norm_num [Nat.factorial_one] at htaylor
    simpa only [f, fixed, post, C] using htaylor

/-- The fixed-base Euclidean Taylor remainder inherits twice the refined
coordinate cap for arbitrary endpoint ordering. -/
theorem norm_initializationPostFirstKickHiddenChordTangentRemainder_le_of_refinedSecondDerivativeGoodEvent
    {n r N : ℕ} (hN : 0 < N)
    (target : RealTrigPolynomial) (expansion nodeBound energyBound kickBound : ℝ)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostFirstKickRefinedSecondDerivativeGoodEvent
      n r N target expansion nodeBound energyBound kickBound)
    (hcap : 0 ≤ initializationPostFirstKickRefinedSecondDerivativeCoordinateCap
      n r N nodeBound energyBound kickBound)
    {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1) :
    ‖initializationPostFirstKickHiddenChordTangentRemainder
        target expansion z x y‖ ≤
      (2 * Real.sqrt (r : ℝ) *
        initializationPostFirstKickRefinedSecondDerivativeCoordinateCap
          n r N nodeBound energyBound kickBound) * (y - x) ^ 2 := by
  let C := initializationPostFirstKickRefinedSecondDerivativeCoordinateCap
    n r N nodeBound energyBound kickBound
  have hcoordinate (i : Fin r) :
      |initializationPostFirstKickHiddenChordTangentRemainder
        target expansion z x y i| ≤ 2 * C * (y - x) ^ 2 := by
    rcases le_total x y with hxy | hyx
    · have hforward :=
        abs_postFirstKick_hiddenCoordinate_sub_tangent_le_of_le_of_refinedSecondDerivativeGoodEvent
          hN target expansion nodeBound energyBound kickBound hz i hx hy hxy
      exact hforward.trans (by nlinarith [hcap, sq_nonneg (y - x)])
    · have hreverse :=
        abs_postFirstKick_hiddenCoordinate_sub_tangent_le_of_le_of_refinedSecondDerivativeGoodEvent
          hN target expansion nodeBound energyBound kickBound hz i hy hx hyx
      have htangent :=
        abs_initializationPostFirstKickTangentVector_apply_sub_le_of_refinedSecondDerivativeGoodEvent
          hN target expansion nodeBound energyBound kickBound hz i hx hy
      simp only [initializationPostFirstKickHiddenChordTangentRemainder,
        PiLp.toLp_apply]
      have hid :
          hiddenCoordinate (decodeInitialization z).1
                (simultaneousStep (decodeInitialization z).2
                  (populationGradient (decodeInitialization z).1
                    (decodeInitialization z).2 target.eval)
                  (etaKick n r expansion)) i y -
              (hiddenCoordinate (decodeInitialization z).1
                  (simultaneousStep (decodeInitialization z).2
                    (populationGradient (decodeInitialization z).1
                      (decodeInitialization z).2 target.eval)
                    (etaKick n r expansion)) i x +
                (y - x) * initializationPostFirstKickTangentVector
                  target expansion z x i) =
            -(hiddenCoordinate (decodeInitialization z).1
                  (simultaneousStep (decodeInitialization z).2
                    (populationGradient (decodeInitialization z).1
                      (decodeInitialization z).2 target.eval)
                    (etaKick n r expansion)) i x -
                (hiddenCoordinate (decodeInitialization z).1
                    (simultaneousStep (decodeInitialization z).2
                      (populationGradient (decodeInitialization z).1
                        (decodeInitialization z).2 target.eval)
                      (etaKick n r expansion)) i y +
                  (x - y) * initializationPostFirstKickTangentVector
                    target expansion z y i)) +
              (y - x) *
                (initializationPostFirstKickTangentVector target expansion z y i -
                  initializationPostFirstKickTangentVector target expansion z x i) := by
        ring
      rw [hid]
      calc
        _ ≤
            |hiddenCoordinate (decodeInitialization z).1
                (simultaneousStep (decodeInitialization z).2
                  (populationGradient (decodeInitialization z).1
                    (decodeInitialization z).2 target.eval)
                  (etaKick n r expansion)) i x -
              (hiddenCoordinate (decodeInitialization z).1
                  (simultaneousStep (decodeInitialization z).2
                    (populationGradient (decodeInitialization z).1
                      (decodeInitialization z).2 target.eval)
                    (etaKick n r expansion)) i y +
                (x - y) * initializationPostFirstKickTangentVector
                  target expansion z y i)| +
              |y - x| *
                |initializationPostFirstKickTangentVector target expansion z y i -
                  initializationPostFirstKickTangentVector target expansion z x i| := by
            simpa only [abs_neg, abs_mul] using abs_add_le
              (-(hiddenCoordinate (decodeInitialization z).1
                (simultaneousStep (decodeInitialization z).2
                  (populationGradient (decodeInitialization z).1
                    (decodeInitialization z).2 target.eval)
                  (etaKick n r expansion)) i x -
                (hiddenCoordinate (decodeInitialization z).1
                  (simultaneousStep (decodeInitialization z).2
                    (populationGradient (decodeInitialization z).1
                      (decodeInitialization z).2 target.eval)
                    (etaKick n r expansion)) i y +
                  (x - y) * initializationPostFirstKickTangentVector
                    target expansion z y i)))
              ((y - x) *
                (initializationPostFirstKickTangentVector target expansion z y i -
                  initializationPostFirstKickTangentVector target expansion z x i))
        _ ≤ C * (x - y) ^ 2 + |y - x| * (C * |y - x|) :=
          add_le_add hreverse (mul_le_mul_of_nonneg_left htangent (abs_nonneg _))
        _ = 2 * C * (y - x) ^ 2 := by nlinarith [sq_abs (y - x)]
  have henergy :
      (∑ i, |initializationPostFirstKickHiddenChordTangentRemainder
        target expansion z x y i| ^ 2) ≤
        (r : ℝ) * (2 * C * (y - x) ^ 2) ^ 2 := by
    calc
      _ ≤ ∑ _i : Fin r, (2 * C * (y - x) ^ 2) ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        exact pow_le_pow_left₀ (abs_nonneg _) (hcoordinate i) 2
      _ = (r : ℝ) * (2 * C * (y - x) ^ 2) ^ 2 := by simp
  rw [EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs]
  calc
    _ ≤ Real.sqrt ((r : ℝ) * (2 * C * (y - x) ^ 2) ^ 2) :=
      Real.sqrt_le_sqrt henergy
    _ = Real.sqrt (r : ℝ) * (2 * C * (y - x) ^ 2) := by
      rw [Real.sqrt_mul (Nat.cast_nonneg r), Real.sqrt_sq_eq_abs,
        abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) hcap) (sq_nonneg _))]
    _ = (2 * Real.sqrt (r : ℝ) * C) * (y - x) ^ 2 := by ring

/-- The scheduled derivative event supplies exactly the two refined geometric
fields once the lower and upper chord events are intersected with it. -/
theorem RealTrigPolynomial.initializationPostFirstKickRefinedPhysicalParametrixShell_of_secondDerivativeGoodEvent
    {n r N : ℕ} (hN : 0 < N)
    (target : RealTrigPolynomial) (expansion lower upper nodeBound energyBound
      kickBound : ℝ) {z : InitializationCoordinate n r → ℝ}
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper)
    (hzDerivative : z ∈ initializationPostFirstKickRefinedSecondDerivativeGoodEvent
      n r N target expansion nodeBound energyBound kickBound)
    (hcap : 0 ≤ initializationPostFirstKickRefinedSecondDerivativeCoordinateCap
      n r N nodeBound energyBound kickBound) :
    target.initializationPostFirstKickRefinedPhysicalParametrixShell expansion z
      lower upper
      (Real.sqrt (r : ℝ) *
        initializationPostFirstKickRefinedSecondDerivativeCoordinateCap
          n r N nodeBound energyBound kickBound)
      (2 * Real.sqrt (r : ℝ) *
        initializationPostFirstKickRefinedSecondDerivativeCoordinateCap
          n r N nodeBound energyBound kickBound) := by
  refine ⟨hzLower, hzUpper, ?_, ?_⟩
  · intro x hx y hy
    exact norm_initializationPostFirstKickTangentVector_sub_le_of_refinedSecondDerivativeGoodEvent
      hN target expansion nodeBound energyBound kickBound hzDerivative hcap hx hy
  · intro x hx y hy
    exact norm_initializationPostFirstKickHiddenChordTangentRemainder_le_of_refinedSecondDerivativeGoodEvent
      hN target expansion nodeBound energyBound kickBound hzDerivative hcap hx hy

/-- Pointwise end-to-end safe budget on the refined derivative event.  This
is the deterministic companion to the manuscript-scheduled probability
theorem below: the mesh/correction cap is used directly as the physical
curvature scale in both refined defect radii. -/
theorem RealTrigPolynomial.initializationPostFirstKick_safeParametrixBudget_of_secondDerivativeGoodEvent
    {n r derivativeN d L netN : ℕ} (hr : r ≠ 0) (hderivativeN : 0 < derivativeN)
    (target : RealTrigPolynomial) (expansion B A W H : ℝ)
    {lower upper scale U cutoff step epsilon nodeBound energyBound kickBound : ℝ}
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hstep : 0 ≤ step) (hepsilon : 0 ≤ epsilon)
    (hlower : 0 < lower) (hupper : 0 ≤ upper)
    (hscale : 0 < scale) (hU : 0 ≤ U)
    (hcutoff : 0 ≤ cutoff) (h2cutoff : 2 * cutoff ≤ 2)
    (hwindow : U / scale ≤ cutoff)
    {z : InitializationCoordinate n r → ℝ}
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper)
    (hzDerivative : z ∈ initializationPostFirstKickRefinedSecondDerivativeGoodEvent
      n r derivativeN target expansion nodeBound energyBound kickBound)
    (hcap : 0 ≤ initializationPostFirstKickRefinedSecondDerivativeCoordinateCap
      n r derivativeN nodeBound energyBound kickBound)
    (hcalibration :
      let C := initializationPostFirstKickRefinedSecondDerivativeCoordinateCap
        n r derivativeN nodeBound energyBound kickBound
      (2 * Real.sqrt (r : ℝ) * C) *
        (2 * (U / scale) * upper +
          (2 * Real.sqrt (r : ℝ) * C) * (U / scale) ^ 2) ≤
        (Real.sqrt lower) ^ 2 / 2)
    (hconstantRadius :
      let C := initializationPostFirstKickRefinedSecondDerivativeCoordinateCap
        n r derivativeN nodeBound energyBound kickBound
      initializationPostFirstKickRefinedAffineHardCutoffDefectRadius r target
          lower upper (Real.sqrt (r : ℝ) * C) (2 * Real.sqrt (r : ℝ) * C)
          scale U cutoff 1 0 ≤
        target.initializationPostFirstKickSafeDefectBasisTolerance)
    (hcenteredRadius :
      let C := initializationPostFirstKickRefinedSecondDerivativeCoordinateCap
        n r derivativeN nodeBound energyBound kickBound
      initializationPostFirstKickRefinedAffineHardCutoffDefectRadius r target
          lower upper (Real.sqrt (r : ℝ) * C) (2 * Real.sqrt (r : ℝ) * C)
          scale U cutoff (-target.cosine 0) 1 ≤
        target.initializationPostFirstKickSafeDefectBasisTolerance)
    (hoperator :
      initializationPostKickAnalyticCurveNetOperatorError
          n r d L netN B A W H step epsilon target expansion ≤
        target.initializationPostKickSafeAnalyticNetOperatorTolerance r upper) :
    initializationPostFirstKickTargetHardCutoffDefectConstant
          hr target expansion hlower hupper hscale hcutoff hzLower hzUpper +
        initializationPostKickAnalyticCurveNetOperatorError
            n r d L netN B A W H step epsilon target expansion *
          initializationPostFirstKickTargetHardCutoffSafeParametrixNormConstant
            hr target expansion hlower hupper hscale hcutoff hzLower hzUpper < 1 := by
  let C := initializationPostFirstKickRefinedSecondDerivativeCoordinateCap
    n r derivativeN nodeBound energyBound kickBound
  have hzShell :=
    target.initializationPostFirstKickRefinedPhysicalParametrixShell_of_secondDerivativeGoodEvent
      hderivativeN expansion lower upper nodeBound energyBound kickBound
      hzLower hzUpper hzDerivative hcap
  exact target.initializationPostFirstKick_safeParametrixBudget_of_refinedShell
    hr expansion B A W H hB hA hW hH hstep hepsilon hlower hupper
    (mul_nonneg (Real.sqrt_nonneg _) hcap)
    (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hcap)
    hscale hU hcutoff h2cutoff hwindow hzShell hcalibration
    hconstantRadius hcenteredRadius hoperator

/-- Probability lower bound for the refined derivative event.  The first
failure term is completely explicit; `correctionBudget` is precisely the one
remaining nonlinear derivative-family charge. -/
theorem initialization_postFirstKickRefinedSecondDerivativeGoodEvent_measureReal_lower
    (n r N : ℕ) (hN : 0 < N) (hn : n ≠ 0)
    (target : RealTrigPolynomial) (expansion : ℝ)
    {nodeBound energyBound kickBound correctionBudget : ℝ}
    (hnodeBound : 0 < nodeBound) (henergyBound : 0 ≤ energyBound)
    (hcorrection :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostFirstKickPhysicalSecondDerivativeCorrectionTailEvent
          n r target expansion kickBound) ≤ correctionBudget) :
    1 - (initializationUnitIntervalMeshEnergyFailureBudget
          n r N {2} nodeBound energyBound).toReal - correctionBudget ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostFirstKickRefinedSecondDerivativeGoodEvent
          n r N target expansion nodeBound energyBound kickBound) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) :=
    initializationProbabilitySpace n r
  have hbase := initialization_unitIntervalMesh_energyMeshGoodEvent_measureReal_lower
    n r N {2} hN (by intro m hm; simp only [Finset.mem_singleton] at hm; omega)
      hn hnodeBound henergyBound
  exact measureReal_inter_compl_lower_of_measure_le μ
    (initializationUnitIntervalMeshEnergyGoodEvent
      n r N {2} nodeBound energyBound)
    (initializationPostFirstKickPhysicalSecondDerivativeCorrectionTailEvent
      n r target expansion kickBound)
    hbase hcorrection

/-- The complete refined order-two shell event has cost at most two copies of
the manuscript inverse-logarithmic budget: one for the initialized mesh and
row-energy envelope, and one for the exact first-kick correction.  The mesh
uses `n + 1` points and the only selected derivative order is two. -/
theorem eventually_initializationPostFirstKickRefinedSecondDerivativeGoodEvent_measureReal_lower_manuscriptSchedule
    (target : RealTrigPolynomial) (expansion : ℝ)
    {R D : ℝ} (hR : 0 < R) (hD : 0 < D) :
    ∀ᶠ n : ℕ in Filter.atTop,
      let r := logarithmicHiddenRank R n
      let δ := logarithmicTailTolerance n D
      let T := fullEntryGaussianTrainableThreshold n r δ
      let O := fullEntryGaussianOuterThreshold n r δ
      let nodeBound := initializationUnitIntervalMeshEnergyNodeThreshold n r 1 2 δ
      let energyBound := initializationUnitIntervalMeshEnergyRowThreshold n r δ
      let kickBound :=
        initializationPostFirstKickPhysicalSecondDerivativeCorrectionFullEntryCap
          n r T T O target expansion
      1 - 2 * δ ≤
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real
          (initializationPostFirstKickRefinedSecondDerivativeGoodEvent
            n r n target expansion nodeBound energyBound kickBound) := by
  have hrank : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ logarithmicHiddenRank R n :=
    (tendsto_logarithmicHiddenRank_atTop hR).eventually
      (Filter.eventually_ge_atTop 1)
  have hδsmall : ∀ᶠ n : ℕ in Filter.atTop,
      logarithmicTailTolerance n D < 1 :=
    eventually_logarithmicTailTolerance_lt hD zero_lt_one
  have hcorrection :=
    eventually_initialization_postFirstKickPhysicalSecondDerivativeCorrectionTailEvent_measureReal_le_logarithmicTailTolerance
      target expansion hR hD
  filter_upwards [Filter.eventually_gt_atTop 1, hrank, hδsmall, hcorrection] with
      n hn hrank hδsmall hcorrection
  let r := logarithmicHiddenRank R n
  let δ := logarithmicTailTolerance n D
  let T := fullEntryGaussianTrainableThreshold n r δ
  let O := fullEntryGaussianOuterThreshold n r δ
  let nodeBound := initializationUnitIntervalMeshEnergyNodeThreshold n r 1 2 δ
  let energyBound := initializationUnitIntervalMeshEnergyRowThreshold n r δ
  let kickBound :=
    initializationPostFirstKickPhysicalSecondDerivativeCorrectionFullEntryCap
      n r T T O target expansion
  have hn0 : n ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt hn)
  have hr0 : r ≠ 0 := by dsimp only [r]; omega
  have hδ : 0 < δ := by
    dsimp only [δ]
    exact logarithmicTailTolerance_pos hn D
  have hnodeδlt : δ <
      4 * ((n + 1 : ℕ) : ℝ) * (r : ℝ) * (({2} : Finset ℕ).card : ℝ) := by
    have hrReal : 1 ≤ (r : ℝ) := by exact_mod_cast hrank
    have hnReal : 1 ≤ ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_pos n
    simp only [Finset.card_singleton, Nat.cast_one, mul_one]
    nlinarith
  have hrowδle : δ ≤ 4 * (r : ℝ) * (n : ℝ) := by
    have hrReal : 1 ≤ (r : ℝ) := by exact_mod_cast hrank
    have hnReal : 1 ≤ (n : ℝ) := by exact_mod_cast (Nat.one_le_of_lt hn)
    nlinarith
  have hbase :=
    initializationUnitIntervalMeshEnergyGoodEvent_measureReal_lower_calibrated
      n r n 2 {2} hn0 hr0 (Nat.zero_lt_of_lt hn)
      (by simp) (by intro m hm; simp only [Finset.mem_singleton] at hm; omega)
      hδ hnodeδlt hrowδle
      (by intro m hm; simp only [Finset.mem_singleton] at hm; omega)
  have hinter := measureReal_inter_compl_lower_of_measure_le
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
    (initializationUnitIntervalMeshEnergyGoodEvent n r n {2} nodeBound energyBound)
    (initializationPostFirstKickPhysicalSecondDerivativeCorrectionTailEvent
      n r target expansion kickBound)
    (by simpa only [nodeBound, energyBound, Finset.card_singleton] using hbase)
    (by simpa only [r, δ, T, O, kickBound] using hcorrection)
  simpa only [r, δ, T, O, nodeBound, energyBound, kickBound,
    initializationPostFirstKickRefinedSecondDerivativeGoodEvent,
    sub_sub, two_mul] using hinter

/-- The refined derivative shell's complement is charged by the mesh-energy
failure and the single nonlinear kick-correction failure. -/
theorem measureReal_refinedSecondDerivativeGoodEvent_compl_le_of_componentTails
    {n r N : ℕ} (target : RealTrigPolynomial) (expansion nodeBound energyBound kickBound : ℝ)
    (meshFailure correctionFailure : ℝ)
    (hmesh :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationSourceGridEnergyMeshBadEvent
          n r (unitIntervalMesh N) {2} nodeBound energyBound) ≤ meshFailure)
    (hcorrection :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostFirstKickPhysicalSecondDerivativeCorrectionTailEvent
          n r target expansion kickBound) ≤ correctionFailure) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      (initializationPostFirstKickRefinedSecondDerivativeGoodEvent
        n r N target expansion nodeBound energyBound kickBound)ᶜ ≤
      meshFailure + correctionFailure := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let F : Set (InitializationCoordinate n r → ℝ) := {z |
    initializationUniformFixedBlock n r z ∈ uniformFixedBlockInnerFrequencyUnitEvent n}
  let B : Set (InitializationCoordinate n r → ℝ) :=
    initializationSourceGridEnergyMeshBadEvent n r (unitIntervalMesh N) {2}
      nodeBound energyBound
  let C : Set (InitializationCoordinate n r → ℝ) :=
    initializationPostFirstKickPhysicalSecondDerivativeCorrectionTailEvent
      n r target expansion kickBound
  let G : Set (InitializationCoordinate n r → ℝ) :=
    initializationPostFirstKickRefinedSecondDerivativeGoodEvent
      n r N target expansion nodeBound energyBound kickBound
  have hfrequency : ∀ᵐ z ∂μ, z ∈ F := by
    change ∀ᵐ z ∂μ,
      initializationUniformFixedBlock n r z ∈ uniformFixedBlockInnerFrequencyUnitEvent n
    simpa only [μ] using
      ae_mem_initializationUniformFixedBlockInnerFrequencyUnitEvent n r
  have hfrequencyZero : μ.real Fᶜ = 0 := by
    have hzero : μ Fᶜ = 0 := ae_iff.mp hfrequency
    rw [Measure.real, hzero]
    simp
  have hbad : Gᶜ ⊆ Fᶜ ∪ (B ∪ C) := by
    intro z hz
    change z ∉ G at hz
    by_cases hF : z ∈ F
    · by_cases hB : z ∈ B
      · exact Or.inr (Or.inl hB)
      · by_cases hC : z ∈ C
        · exact Or.inr (Or.inr hC)
        · have hzGood : z ∈ G := by
            dsimp only [G]
            change z ∈
              initializationUnitIntervalMeshEnergyGoodEvent n r N {2}
                nodeBound energyBound ∩ Cᶜ
            constructor
            · change z ∈ F ∩ Bᶜ
              exact ⟨hF, hB⟩
            · exact hC
          exact False.elim (hz hzGood)
    · exact Or.inl hF
  calc
    μ.real Gᶜ ≤ μ.real (Fᶜ ∪ (B ∪ C)) :=
      measureReal_mono hbad (measure_ne_top _ _)
    _ ≤ μ.real Fᶜ + μ.real (B ∪ C) := measureReal_union_le _ _
    _ ≤ μ.real Fᶜ + (μ.real B + μ.real C) := by
      gcongr
      exact measureReal_union_le _ _
    _ ≤ meshFailure + correctionFailure := by
      rw [hfrequencyZero]
      linarith

/-- At the manuscript schedule, the complete refined order-two shell has
inverse-logarithmic complement charge, not just a probability lower bound. -/
theorem eventually_measureReal_refinedSecondDerivativeGoodEvent_compl_le_scheduled
    (target : RealTrigPolynomial) (expansion : ℝ) {R D : ℝ}
    (hR : 0 < R) (hD : 0 < D) :
    ∀ᶠ n : ℕ in Filter.atTop,
      let r := logarithmicHiddenRank R n
      let δ := logarithmicTailTolerance n D
      let T := fullEntryGaussianTrainableThreshold n r δ
      let O := fullEntryGaussianOuterThreshold n r δ
      let nodeBound := initializationUnitIntervalMeshEnergyNodeThreshold n r 1 2 δ
      let energyBound := initializationUnitIntervalMeshEnergyRowThreshold n r δ
      let kickBound :=
        initializationPostFirstKickPhysicalSecondDerivativeCorrectionFullEntryCap
          n r T T O target expansion
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostFirstKickRefinedSecondDerivativeGoodEvent
          n r n target expansion nodeBound energyBound kickBound)ᶜ ≤ 2 * δ := by
  have hrank := (tendsto_logarithmicHiddenRank_atTop hR).eventually
    (Filter.eventually_ge_atTop 1)
  have hδsmall := eventually_logarithmicTailTolerance_lt hD zero_lt_one
  have hcorrection :=
    eventually_initialization_postFirstKickPhysicalSecondDerivativeCorrectionTailEvent_measureReal_le_logarithmicTailTolerance
      target expansion hR hD
  filter_upwards [Filter.eventually_gt_atTop 1, hrank, hδsmall, hcorrection]
    with n hn hrank hδsmall hcorrection
  dsimp only at hcorrection ⊢
  let r := logarithmicHiddenRank R n
  let δ := logarithmicTailTolerance n D
  let T := fullEntryGaussianTrainableThreshold n r δ
  let O := fullEntryGaussianOuterThreshold n r δ
  let nodeBound := initializationUnitIntervalMeshEnergyNodeThreshold n r 1 2 δ
  let energyBound := initializationUnitIntervalMeshEnergyRowThreshold n r δ
  let kickBound :=
    initializationPostFirstKickPhysicalSecondDerivativeCorrectionFullEntryCap
      n r T T O target expansion
  have hnpos : 0 < n := by omega
  have hn0 : n ≠ 0 := Nat.ne_of_gt hnpos
  have hr0 : r ≠ 0 := by
    dsimp only [r]
    omega
  have hδ : 0 < δ := logarithmicTailTolerance_pos hn D
  have hnodeδlt : δ <
      4 * ((n + 1 : ℕ) : ℝ) * (r : ℝ) * (({2} : Finset ℕ).card : ℝ) := by
    have hrReal : 1 ≤ (r : ℝ) := by exact_mod_cast hrank
    have hnReal : 1 ≤ ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_pos n
    have hδsmall' : δ < 1 := by simpa only [δ] using hδsmall
    simp only [Finset.card_singleton, Nat.cast_one, mul_one]
    nlinarith
  have hrowδle : δ ≤ 4 * (r : ℝ) * (n : ℝ) := by
    have hrReal : 1 ≤ (r : ℝ) := by exact_mod_cast hrank
    have hnReal : 1 ≤ (n : ℝ) := by exact_mod_cast (Nat.one_le_of_lt hn)
    have hδsmall' : δ < 1 := by simpa only [δ] using hδsmall
    nlinarith
  have hnodeBound : 0 < nodeBound := by
    dsimp only [nodeBound]
    exact initializationUnitIntervalMeshEnergy_nodeThreshold_pos
      n r 1 2 hr0 (by norm_num) hδ hnodeδlt
  have henergyBound : 0 ≤ energyBound := by
    dsimp only [energyBound]
    exact initializationUnitIntervalMeshEnergy_rowThreshold_nonneg
      n r hn0 hr0 hδ hrowδle
  have hmeshENN := initialization_unitIntervalMesh_energyMeshBadEvent_measure_le_failureBudget
    n r n {2} (Nat.zero_lt_of_lt hnpos)
    (by intro m hm; simp only [Finset.mem_singleton] at hm; omega)
    hn0 hnodeBound henergyBound
  have hbudgetTop : initializationUnitIntervalMeshEnergyFailureBudget
      n r n {2} nodeBound energyBound ≠ ∞ := by
    unfold initializationUnitIntervalMeshEnergyFailureBudget
    apply ENNReal.add_ne_top.mpr
    constructor
    · apply ENNReal.mul_ne_top
      · exact ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top
      · apply ENNReal.sum_ne_top.mpr
        intro m _
        exact ENNReal.ofReal_ne_top
    · exact ENNReal.ofReal_ne_top
  have hmeshReal :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
          (initializationSourceGridEnergyMeshBadEvent
            n r (unitIntervalMesh n) {2} nodeBound energyBound) ≤
        (initializationUnitIntervalMeshEnergyFailureBudget
          n r n {2} nodeBound energyBound).toReal := by
    rw [Measure.real]
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) hbudgetTop).mpr hmeshENN
  have hledger := initializationUnitIntervalMeshEnergy_realLedger_le_failureBudget
    n r n 2 {2} hn0 hr0 (by simp) hδ (le_of_lt hnodeδlt)
    (by intro m hm; simp only [Finset.mem_singleton] at hm; omega)
  have hmeshCharge :
      (initializationUnitIntervalMeshEnergyFailureBudget
        n r n {2} nodeBound energyBound).toReal ≤ δ := by
    rw [initializationUnitIntervalMeshEnergyFailureBudget_toReal]
    simpa only [nodeBound, energyBound, Finset.card_singleton] using hledger
  have hcorrection' :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
          (initializationPostFirstKickPhysicalSecondDerivativeCorrectionTailEvent
            n r target expansion kickBound) ≤ δ := by
    simpa only [r, δ, T, O, kickBound] using hcorrection
  have htail :=
    measureReal_refinedSecondDerivativeGoodEvent_compl_le_of_componentTails
      target expansion nodeBound energyBound kickBound δ δ
        (hmeshReal.trans hmeshCharge) hcorrection'
  calc
    _ ≤ δ + δ := htail
    _ = 2 * δ := by ring

/-- The derivative-family bad event has exactly the existing initialized
mesh charge plus the single nonlinear kick-correction charge. -/
def initializationPostFirstKickRefinedSecondDerivativeBadEvent
    (n r N : ℕ) (target : RealTrigPolynomial) (expansion nodeBound energyBound
      kickBound : ℝ) : Set (InitializationCoordinate n r → ℝ) :=
  initializationSourceGridEnergyMeshBadEvent n r (unitIntervalMesh N) {2}
      nodeBound energyBound ∪
    initializationPostFirstKickPhysicalSecondDerivativeCorrectionTailEvent
      n r target expansion kickBound

/-- Explicit tail ledger.  Every initialized-field term is discharged by an
existing theorem; the final summand is the smallest missing nonlinear
derivative-family probability. -/
theorem initialization_postFirstKickRefinedSecondDerivativeBadEvent_measure_le
    (n r N : ℕ) (hN : 0 < N) (hn : n ≠ 0)
    (target : RealTrigPolynomial) (expansion : ℝ)
    {nodeBound energyBound kickBound : ℝ}
    (hnodeBound : 0 < nodeBound) (henergyBound : 0 ≤ energyBound) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
        (initializationPostFirstKickRefinedSecondDerivativeBadEvent
          n r N target expansion nodeBound energyBound kickBound) ≤
      ((N + 1 : ℕ) : ENNReal) * (r : ENNReal) *
          (∑ m : {m // m ∈ ({2} : Finset ℕ)}, ENNReal.ofReal
            (2 * Real.exp (-nodeBound ^ 2 /
              (2 * ((4 : ℝ) ^ (m : ℕ) / 3))))) +
        ENNReal.ofReal
          (2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * energyBound / 2))) +
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ))
          (initializationPostFirstKickPhysicalSecondDerivativeCorrectionTailEvent
            n r target expansion kickBound) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) :=
    initializationProbabilitySpace n r
  have hinitial := initialization_unitIntervalMesh_energyMeshBadEvent_measure_le
    n r N {2} hN (by intro m hm; simp only [Finset.mem_singleton] at hm; omega)
      hn hnodeBound henergyBound
  change μ (_ ∪ _) ≤ _
  refine (measure_union_le _ _).trans ?_
  exact add_le_add hinitial le_rfl

end

end MMNNTrain
