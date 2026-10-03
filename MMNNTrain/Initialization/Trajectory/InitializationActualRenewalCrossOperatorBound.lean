import MMNNTrain.Initialization.Trajectory.InitializationActualRenewalCrossOperatorAction
import MMNNTrain.Initialization.Trajectory.InitializationRenewalRowSourceProjectionContraction
import MMNNTrain.Model.Operators.NormalizedUniformKernelOperatorBound
import MMNNTrain.Paper.DeterministicTubeRenewalHilbertGrid
import MMNNTrain.Initialization.Fields.Score.InitializationInitialCurveEnvelopeRenewalSchedule

/-!
# Hilbert--Schmidt control of the actual renewal operator

The exact renewal action pairs the three-block source-pair kernel against the
output and right-hidden source fields.  The input is embedded isometrically
into the same three-block fiber by setting the unused left-hidden block to
zero.
-/

namespace MMNNTrain

open MeasureTheory
open scoped ENNReal

noncomputable section

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private instance : IsProbabilityMeasure normalizedIntervalMeasure :=
  ⟨normalizedIntervalMeasure_univ⟩

local instance {r M : ℕ} :
    FiniteDimensional ℝ (shiftedLegendreL2HilbertSubspace r M) :=
  finiteDimensional_shiftedLegendreL2HilbertSubspace r M

local instance {r M : ℕ} :
    CompleteSpace (shiftedLegendreL2HilbertSubspace r M) :=
  FiniteDimensional.complete ℝ (shiftedLegendreL2HilbertSubspace r M)

/-- Embed the scalar output and right-hidden source fields into the
three-block renewal fiber, with the unused left-hidden block set to zero. -/
def initializationAmplitudeFieldToRenewalFiber {r : ℕ}
    (f : InitialAmplitudeL2HilbertField r) (y : ℝ) :
    deterministicTubeRenewalFiber r :=
  deterministicTubeRenewalDirectSumValue (f none y) (fun _ ↦ 0)
    (fun i ↦ f (some i) y)

private theorem memLp_initializationAmplitudeFieldToRenewalFiber
    {r : ℕ} (f : InitialAmplitudeL2HilbertField r) :
    MemLp (initializationAmplitudeFieldToRenewalFiber f) 2 normalizedIntervalMeasure := by
  apply MemLp.of_eval_piLp
  intro q
  change MemLp
    (fun y ↦ (initializationAmplitudeFieldToRenewalFiber f y).ofLp q) 2
      normalizedIntervalMeasure
  rcases q with q | q
  · fin_cases q
    simpa [initializationAmplitudeFieldToRenewalFiber,
      deterministicTubeRenewalDirectSumValue, PiLp.toLp_apply] using
      (Lp.memLp (f none))
  · rcases q with q | q
    · simp [initializationAmplitudeFieldToRenewalFiber,
        deterministicTubeRenewalDirectSumValue, PiLp.toLp_apply]
    · simpa [initializationAmplitudeFieldToRenewalFiber,
        deterministicTubeRenewalDirectSumValue, PiLp.toLp_apply] using
        (Lp.memLp (f (some q)))

private theorem inner_deterministicTubeRenewalThreeBlockRowValue_initializationAmplitudeField
    {r : ℕ} (Theta Psi : ℝ → Fin r → ℝ) (p : ℝ × (Fin r → ℝ))
    (f : InitialAmplitudeL2HilbertField r) (x y : ℝ) :
    inner ℝ (deterministicTubeRenewalThreeBlockRowValue Theta Psi p x y)
      (initializationAmplitudeFieldToRenewalFiber f y) =
        deterministicTubeRenewalThreeBlockRowValue Theta Psi p x y
            (Sum.inl (0 : Fin 1)) * f none y +
          ∑ i, deterministicTubeRenewalThreeBlockRowValue Theta Psi p x y
            (Sum.inr (Sum.inr i)) * f (some i) y := by
  rw [PiLp.inner_apply]
  simp [initializationAmplitudeFieldToRenewalFiber,
    deterministicTubeRenewalDirectSumValue, PiLp.toLp_apply,
    Fintype.sum_sum_type]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro i hi
    ring

private theorem norm_sq_memLp_toLp_eq_integral_norm_sq
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure α} {u : α → E}
    (hu : MemLp u 2 μ) :
    ‖hu.toLp u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

private theorem norm_sq_l2_scalar_eq_integral_sq
    (u : Lp ℝ 2 normalizedIntervalMeasure) :
    ‖u‖ ^ 2 = ∫ y, u y ^ 2 ∂normalizedIntervalMeasure := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards with y
  rw [Real.inner_apply]
  ring

private theorem norm_initializationAmplitudeFieldToRenewalFiber_toLp
    {r : ℕ} (f : InitialAmplitudeL2HilbertField r) :
    ‖(memLp_initializationAmplitudeFieldToRenewalFiber f).toLp
      (initializationAmplitudeFieldToRenewalFiber f)‖ = ‖f‖ := by
  have hpoint (y : ℝ) :
      ‖initializationAmplitudeFieldToRenewalFiber f y‖ ^ 2 =
        f none y ^ 2 + ∑ i, f (some i) y ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [initializationAmplitudeFieldToRenewalFiber,
      deterministicTubeRenewalDirectSumValue, Fintype.sum_sum_type,
      PiLp.toLp_apply]
  have hcoord (q : Option (Fin r)) :
      Integrable (fun y ↦ f q y ^ 2) normalizedIntervalMeasure :=
    (Lp.memLp (f q)).integrable_sq
  have hhidden : Integrable
      (fun y ↦ ∑ i : Fin r, f (some i) y ^ 2) normalizedIntervalMeasure := by
    apply integrable_finsetSum
    intro i hi
    exact hcoord (some i)
  have hnormsq :
      ‖(memLp_initializationAmplitudeFieldToRenewalFiber f).toLp
          (initializationAmplitudeFieldToRenewalFiber f)‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [norm_sq_memLp_toLp_eq_integral_norm_sq]
    calc
      ∫ y, ‖initializationAmplitudeFieldToRenewalFiber f y‖ ^ 2
          ∂normalizedIntervalMeasure =
          ∫ y, (f none y ^ 2 + ∑ i, f (some i) y ^ 2)
            ∂normalizedIntervalMeasure := by
              apply integral_congr_ae
              exact Filter.Eventually.of_forall hpoint
      _ = (∫ y, f none y ^ 2 ∂normalizedIntervalMeasure) +
          ∑ i, ∫ y, f (some i) y ^ 2 ∂normalizedIntervalMeasure := by
            rw [integral_add (hcoord none) hhidden,
              integral_finsetSum Finset.univ fun i _ ↦ hcoord (some i)]
      _ = ‖f‖ ^ 2 := by
            simp_rw [← norm_sq_l2_scalar_eq_integral_sq]
            rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_option]
  have hfNonneg : 0 ≤ ‖f‖ := norm_nonneg _
  have hEmbedNonneg : 0 ≤
      ‖(memLp_initializationAmplitudeFieldToRenewalFiber f).toLp
        (initializationAmplitudeFieldToRenewalFiber f)‖ := norm_nonneg _
  nlinarith

/-- The empirical three-block kernel before its paper normalization by `n`. -/
def deterministicTubeRenewalSummedKernel {n r : ℕ}
    (Theta Psi : ℝ → Fin r → ℝ) (rows : Fin n → ℝ × (Fin r → ℝ))
    (xy : ℝ × ℝ) : deterministicTubeRenewalFiber r :=
  ∑ k, deterministicTubeRenewalThreeBlockRowValue Theta Psi (rows k) xy.1 xy.2

private theorem continuous_deterministicTubeRenewalSummedKernel
    {n r : ℕ} (Theta Psi : ℝ → Fin r → ℝ)
    (rows : Fin n → ℝ × (Fin r → ℝ))
    (hTheta : Continuous Theta) (hPsi : Continuous Psi) :
    Continuous (deterministicTubeRenewalSummedKernel Theta Psi rows) := by
  unfold deterministicTubeRenewalSummedKernel
  apply continuous_finsetSum
  intro k hk
  exact continuous_deterministicTubeRenewalThreeBlockRowValue Theta Psi (rows k)
    hTheta hPsi

private theorem memLp_deterministicTubeRenewalSummedKernel
    {n r : ℕ} (Theta Psi : ℝ → Fin r → ℝ)
    (rows : Fin n → ℝ × (Fin r → ℝ))
    (hTheta : Continuous Theta) (hPsi : Continuous Psi) :
    MemLp (deterministicTubeRenewalSummedKernel Theta Psi rows) 2
      (normalizedIntervalMeasure.prod normalizedIntervalMeasure) := by
  let B : ℝ := ∑ k, (1 + 2 * ‖(WithLp.toLp 2 (rows k).2 :
    EuclideanSpace ℝ (Fin r))‖)
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  have hbound (xy : ℝ × ℝ) :
      ‖deterministicTubeRenewalSummedKernel Theta Psi rows xy‖ ≤ B := by
    calc
      _ ≤ ∑ k, ‖deterministicTubeRenewalThreeBlockRowValue Theta Psi
          (rows k) xy.1 xy.2‖ := norm_sum_le _ _
      _ ≤ B := by
        dsimp [B]
        apply Finset.sum_le_sum
        intro k hk
        exact norm_deterministicTubeRenewalThreeBlockRowValue_le Theta Psi
          (rows k) xy.1 xy.2
  apply MemLp.of_bound
    (continuous_deterministicTubeRenewalSummedKernel Theta Psi rows hTheta hPsi
      |>.aestronglyMeasurable) B
  filter_upwards with xy
  exact hbound xy

private theorem memLp_deterministicTubeRenewalRowValue_local
    {r : ℕ} (Theta Psi : ℝ → Fin r → ℝ)
    (p : ℝ × (Fin r → ℝ)) (hTheta : Continuous Theta) (hPsi : Continuous Psi) :
    MemLp (fun xy : ℝ × ℝ ↦
      deterministicTubeRenewalThreeBlockRowValue Theta Psi p xy.1 xy.2) 2
      (normalizedIntervalMeasure.prod normalizedIntervalMeasure) := by
  apply MemLp.of_bound
    (continuous_deterministicTubeRenewalThreeBlockRowValue Theta Psi p hTheta hPsi
      |>.aestronglyMeasurable)
    (1 + 2 * ‖(WithLp.toLp 2 p.2 : EuclideanSpace ℝ (Fin r))‖)
  filter_upwards with xy
  exact norm_deterministicTubeRenewalThreeBlockRowValue_le Theta Psi p xy.1 xy.2

private theorem deterministicTubeRenewalSummedKernel_toLp_eq_rowSum
    {n r : ℕ} (Theta Psi : ℝ → Fin r → ℝ)
    (rows : Fin n → ℝ × (Fin r → ℝ))
    (hTheta : Continuous Theta) (hPsi : Continuous Psi) :
    (memLp_deterministicTubeRenewalSummedKernel Theta Psi rows hTheta hPsi).toLp
      (deterministicTubeRenewalSummedKernel Theta Psi rows) =
        ∑ k, deterministicTubeRenewalThreeBlockRowL2 Theta Psi (rows k) hTheta hPsi := by
  apply Lp.ext
  have hrowAE (k : Fin n) :
      deterministicTubeRenewalThreeBlockRowL2 Theta Psi (rows k) hTheta hPsi =ᵐ[
        normalizedIntervalMeasure.prod normalizedIntervalMeasure]
          fun xy : ℝ × ℝ ↦
          deterministicTubeRenewalThreeBlockRowValue Theta Psi (rows k) xy.1 xy.2 := by
    simpa [deterministicTubeRenewalThreeBlockRowL2] using
      (memLp_deterministicTubeRenewalRowValue_local Theta Psi (rows k)
        hTheta hPsi).coeFn_toLp
  have hrowsAE : ∀ᶠ xy : ℝ × ℝ in
      ae (normalizedIntervalMeasure.prod normalizedIntervalMeasure),
      ∀ k ∈ Finset.univ,
        deterministicTubeRenewalThreeBlockRowL2 Theta Psi (rows k) hTheta hPsi xy =
          deterministicTubeRenewalThreeBlockRowValue Theta Psi (rows k) xy.1 xy.2 := by
    rw [Finset.eventually_all]
    intro k hk
    exact hrowAE k
  filter_upwards [
    (memLp_deterministicTubeRenewalSummedKernel Theta Psi rows hTheta hPsi).coeFn_toLp,
    hrowsAE, Lp.coeFn_finsetSum Finset.univ
      (fun k ↦ deterministicTubeRenewalThreeBlockRowL2 Theta Psi (rows k) hTheta hPsi)]
      with xy hkernel hrows hsum
  calc
    (memLp_deterministicTubeRenewalSummedKernel Theta Psi rows hTheta hPsi).toLp
        (deterministicTubeRenewalSummedKernel Theta Psi rows) xy =
        deterministicTubeRenewalSummedKernel Theta Psi rows xy := hkernel
    _ = ∑ k, deterministicTubeRenewalThreeBlockRowValue Theta Psi (rows k) xy.1 xy.2 := rfl
    _ = ∑ k, deterministicTubeRenewalThreeBlockRowL2 Theta Psi
        (rows k) hTheta hPsi xy := by
        apply Finset.sum_congr rfl
        intro k hk
        exact (hrows k hk).symm
    _ = (∑ k, deterministicTubeRenewalThreeBlockRowL2 Theta Psi
        (rows k) hTheta hPsi) xy := by
          simpa only [Finset.sum_apply] using hsum.symm

private theorem memLp_deterministicTubeRenewalRowSection
    {r : ℕ} (Theta Psi : ℝ → Fin r → ℝ)
    (p : ℝ × (Fin r → ℝ)) (hTheta : Continuous Theta) (hPsi : Continuous Psi)
    (x : ℝ) :
    MemLp (fun y : ℝ ↦ deterministicTubeRenewalThreeBlockRowValue
      Theta Psi p x y) 2 normalizedIntervalMeasure := by
  apply MemLp.of_bound
    ((continuous_deterministicTubeRenewalThreeBlockRowValue Theta Psi p hTheta hPsi).comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (1 + 2 * ‖(WithLp.toLp 2 p.2 : EuclideanSpace ℝ (Fin r))‖)
  filter_upwards with y
  exact norm_deterministicTubeRenewalThreeBlockRowValue_le Theta Psi p x y

private theorem integrable_deterministicTubeRenewalRowCoordinate_mul_input
    {r : ℕ} (Theta Psi : ℝ → Fin r → ℝ)
    (p : ℝ × (Fin r → ℝ)) (hTheta : Continuous Theta) (hPsi : Continuous Psi)
    (f : InitialAmplitudeL2HilbertField r) (x : ℝ)
    (q : Fin 1 ⊕ (Fin r ⊕ Fin r)) :
    Integrable (fun y ↦
      (deterministicTubeRenewalThreeBlockRowValue Theta Psi p x y).ofLp q *
        (initializationAmplitudeFieldToRenewalFiber f y).ofLp q)
      normalizedIntervalMeasure := by
  let row := fun y : ℝ ↦ deterministicTubeRenewalThreeBlockRowValue Theta Psi p x y
  let input := initializationAmplitudeFieldToRenewalFiber f
  have hrow := memLp_deterministicTubeRenewalRowSection Theta Psi p hTheta hPsi x
  have hinput := memLp_initializationAmplitudeFieldToRenewalFiber f
  have hrowCoord := hrow.eval_piLp q
  have hinputCoord := hinput.eval_piLp q
  let rowCoord : Lp ℝ 2 normalizedIntervalMeasure :=
    hrowCoord.toLp fun y ↦ (row y).ofLp q
  let inputCoord : Lp ℝ 2 normalizedIntervalMeasure :=
    hinputCoord.toLp fun y ↦ (input y).ofLp q
  have hinner : Integrable (fun y ↦ inner ℝ (rowCoord y) (inputCoord y))
      normalizedIntervalMeasure := L2.integrable_inner rowCoord inputCoord
  have hAE : (fun y ↦ (row y).ofLp q * (input y).ofLp q) =ᵐ[
      normalizedIntervalMeasure] fun y ↦ inner ℝ (rowCoord y) (inputCoord y) := by
    filter_upwards [hrowCoord.coeFn_toLp, hinputCoord.coeFn_toLp] with y hyRow hyInput
    rw [hyRow, hyInput, Real.inner_apply]
  exact hinner.congr hAE.symm

private theorem integral_deterministicTubeRenewalRowSection_inner_input_eq_componentIntegrals
    {r : ℕ} (Theta Psi : ℝ → Fin r → ℝ)
    (p : ℝ × (Fin r → ℝ)) (hTheta : Continuous Theta) (hPsi : Continuous Psi)
    (f : InitialAmplitudeL2HilbertField r) (x : ℝ) :
    (∫ y, inner ℝ (deterministicTubeRenewalThreeBlockRowValue Theta Psi p x y)
      (initializationAmplitudeFieldToRenewalFiber f y) ∂normalizedIntervalMeasure) =
      (∫ y, (deterministicTubeRenewalThreeBlockRowValue Theta Psi p x y)
          (Sum.inl (0 : Fin 1)) * f none y ∂normalizedIntervalMeasure) +
        ∑ i, ∫ y, (deterministicTubeRenewalThreeBlockRowValue Theta Psi p x y)
          (Sum.inr (Sum.inr i)) * f (some i) y ∂normalizedIntervalMeasure := by
  let row := fun y : ℝ ↦ deterministicTubeRenewalThreeBlockRowValue Theta Psi p x y
  let input := initializationAmplitudeFieldToRenewalFiber f
  have hrow := memLp_deterministicTubeRenewalRowSection Theta Psi p hTheta hPsi x
  have hinput := memLp_initializationAmplitudeFieldToRenewalFiber f
  have hscalar : Integrable (fun y ↦ row y (Sum.inl (0 : Fin 1)) * f none y)
      normalizedIntervalMeasure :=
    integrable_deterministicTubeRenewalRowCoordinate_mul_input
      Theta Psi p hTheta hPsi f x (Sum.inl 0)
  have hhiddenEach (i : Fin r) :
      Integrable (fun y ↦ row y (Sum.inr (Sum.inr i)) * f (some i) y)
        normalizedIntervalMeasure := by
    simpa [initializationAmplitudeFieldToRenewalFiber,
      deterministicTubeRenewalDirectSumValue, PiLp.toLp_apply] using
      integrable_deterministicTubeRenewalRowCoordinate_mul_input
        Theta Psi p hTheta hPsi f x (Sum.inr (Sum.inr i))
  have hhidden : Integrable (fun y ↦ ∑ i : Fin r,
      row y (Sum.inr (Sum.inr i)) * f (some i) y) normalizedIntervalMeasure := by
    apply integrable_finsetSum
    intro i hi
    exact hhiddenEach i
  calc
    (∫ y, inner ℝ (row y) (input y) ∂normalizedIntervalMeasure) =
      ∫ y, row y (Sum.inl (0 : Fin 1)) * f none y +
        ∑ i, row y (Sum.inr (Sum.inr i)) * f (some i) y
          ∂normalizedIntervalMeasure := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun y ↦
          inner_deterministicTubeRenewalThreeBlockRowValue_initializationAmplitudeField
            Theta Psi p f x y
    _ = (∫ y, row y (Sum.inl (0 : Fin 1)) * f none y
          ∂normalizedIntervalMeasure) +
        ∑ i, ∫ y, row y (Sum.inr (Sum.inr i)) * f (some i) y
          ∂normalizedIntervalMeasure := by
        rw [integral_add hscalar hhidden,
          integral_finsetSum Finset.univ (fun i _ ↦ hhiddenEach i)]

private theorem integrable_deterministicTubeRenewalRowSection_inner_input
    {r : ℕ} (Theta Psi : ℝ → Fin r → ℝ)
    (p : ℝ × (Fin r → ℝ)) (hTheta : Continuous Theta) (hPsi : Continuous Psi)
    (f : InitialAmplitudeL2HilbertField r) (x : ℝ) :
    Integrable (fun y ↦ inner ℝ
      (deterministicTubeRenewalThreeBlockRowValue Theta Psi p x y)
      (initializationAmplitudeFieldToRenewalFiber f y)) normalizedIntervalMeasure := by
  let row := fun y : ℝ ↦ deterministicTubeRenewalThreeBlockRowValue Theta Psi p x y
  let input := initializationAmplitudeFieldToRenewalFiber f
  have hrow := memLp_deterministicTubeRenewalRowSection Theta Psi p hTheta hPsi x
  have hinput := memLp_initializationAmplitudeFieldToRenewalFiber f
  let rowL2 := hrow.toLp row
  let inputL2 := hinput.toLp input
  have hinner : Integrable (fun y ↦ inner ℝ (rowL2 y) (inputL2 y))
      normalizedIntervalMeasure := L2.integrable_inner rowL2 inputL2
  have hAE : (fun y ↦ inner ℝ (row y) (input y)) =ᵐ[normalizedIntervalMeasure]
      fun y ↦ inner ℝ (rowL2 y) (inputL2 y) := by
    filter_upwards [hrow.coeFn_toLp, hinput.coeFn_toLp] with y hyRow hyInput
    rw [hyRow, hyInput]
  exact hinner.congr hAE.symm

private theorem integral_deterministicTubeRenewalSummedKernel_inner_embedding_eq
    {n r : ℕ} (Theta Psi : ℝ → Fin r → ℝ)
    (rows : Fin n → ℝ × (Fin r → ℝ))
    (hTheta : Continuous Theta) (hPsi : Continuous Psi)
    (f : InitialAmplitudeL2HilbertField r) (x : ℝ) :
    (∫ y, inner ℝ (deterministicTubeRenewalSummedKernel Theta Psi rows (x, y))
        (initializationAmplitudeFieldToRenewalFiber f y) ∂normalizedIntervalMeasure) =
      ∑ k, ((∫ y, deterministicTubeRenewalThreeBlockRowValue
          Theta Psi (rows k) x y (Sum.inl (0 : Fin 1)) * f none y
          ∂normalizedIntervalMeasure) +
        ∑ i, ∫ y, deterministicTubeRenewalThreeBlockRowValue
          Theta Psi (rows k) x y (Sum.inr (Sum.inr i)) * f (some i) y
          ∂normalizedIntervalMeasure) := by
  let input := initializationAmplitudeFieldToRenewalFiber f
  have hrowIntegrable (k : Fin n) : Integrable
      (fun y ↦ inner ℝ
        (deterministicTubeRenewalThreeBlockRowValue Theta Psi (rows k) x y)
        (input y)) normalizedIntervalMeasure :=
    integrable_deterministicTubeRenewalRowSection_inner_input
      Theta Psi (rows k) hTheta hPsi f x
  calc
    _ = ∫ y, ∑ k, inner ℝ
        (deterministicTubeRenewalThreeBlockRowValue Theta Psi (rows k) x y) (input y)
          ∂normalizedIntervalMeasure := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun y ↦ by
            simp [deterministicTubeRenewalSummedKernel, input, sum_inner]
    _ = ∑ k, ∫ y, inner ℝ
        (deterministicTubeRenewalThreeBlockRowValue Theta Psi (rows k) x y) (input y)
          ∂normalizedIntervalMeasure := by
          rw [integral_finsetSum Finset.univ (fun k _ ↦ hrowIntegrable k)]
    _ = ∑ k, ((∫ y, deterministicTubeRenewalThreeBlockRowValue
          Theta Psi (rows k) x y (Sum.inl (0 : Fin 1)) * f none y
          ∂normalizedIntervalMeasure) +
        ∑ i, ∫ y, deterministicTubeRenewalThreeBlockRowValue
          Theta Psi (rows k) x y (Sum.inr (Sum.inr i)) * f (some i) y
          ∂normalizedIntervalMeasure) := by
          apply Finset.sum_congr rfl
          intro k hk
          exact integral_deterministicTubeRenewalRowSection_inner_input_eq_componentIntegrals
            Theta Psi (rows k) hTheta hPsi f x

/-- The actual post-first-kick synthesis followed by the full source adjoint
has operator norm at most the empirical three-block renewal row norm divided
by the width. -/
theorem norm_initializationActualRenewalCrossOperator_le
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0)
    (expansion : ℝ) (z : InitializationCoordinate n r → ℝ) :
    ‖(initializationPostFirstKickOutputFeatureEuclideanSynthesis target
        (etaKick n r expansion) z).comp
      (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
        (nonAmplitudeEnvironmentTuple n r z)).adjoint‖ ≤
      ‖∑ k, deterministicTubeRenewalThreeBlockRowL2
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)
        (initializationInitialHiddenCurveContinuousMap z)
        (initializationOuterFeatureMatrix n r z k)
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion z).continuous_toFun
        (initializationInitialHiddenCurveContinuousMap z).continuous_toFun‖ / (n : ℝ) := by
  let Theta := initializationPostFirstKickHiddenCurveContinuousMap target expansion z
  let Psi := initializationInitialHiddenCurveContinuousMap z
  let rows := initializationOuterFeatureMatrix n r z
  let e := nonAmplitudeEnvironmentTuple n r z
  let T := initializationPostFirstKickOutputFeatureEuclideanSynthesis target
    (etaKick n r expansion) z
  let U := sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
  let V := T.comp U.adjoint
  let K := deterministicTubeRenewalSummedKernel Theta Psi rows
  let μ := normalizedIntervalMeasure
  let μ₂ := normalizedIntervalMeasure.prod normalizedIntervalMeasure
  have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hTheta : Continuous Theta := Theta.continuous_toFun
  have hPsi : Continuous Psi := Psi.continuous_toFun
  have hKmeas : Measurable K :=
    (continuous_deterministicTubeRenewalSummedKernel Theta Psi rows hTheta hPsi).measurable
  have hK : MemLp K 2 μ₂ :=
    memLp_deterministicTubeRenewalSummedKernel Theta Psi rows hTheta hPsi
  have hKtoLp : (memLp_deterministicTubeRenewalSummedKernel
      Theta Psi rows hTheta hPsi).toLp K =
      ∑ k, deterministicTubeRenewalThreeBlockRowL2 Theta Psi (rows k) hTheta hPsi :=
    deterministicTubeRenewalSummedKernel_toLp_eq_rowSum Theta Psi rows hTheta hPsi
  have hrowNorm :
      ‖(memLp_deterministicTubeRenewalSummedKernel Theta Psi rows hTheta hPsi).toLp K‖ =
        ‖∑ k, deterministicTubeRenewalThreeBlockRowL2 Theta Psi
          (rows k) hTheta hPsi‖ := by rw [hKtoLp]
  have hEmbed : ∀ f : InitialAmplitudeL2HilbertField r,
      MemLp (initializationAmplitudeFieldToRenewalFiber f) 2 μ := by
    intro f
    exact memLp_initializationAmplitudeFieldToRenewalFiber f
  have hEmbedNorm : ∀ f : InitialAmplitudeL2HilbertField r,
      ‖(hEmbed f).toLp (initializationAmplitudeFieldToRenewalFiber f)‖ = ‖f‖ := by
    intro f
    exact norm_initializationAmplitudeFieldToRenewalFiber_toLp f
  apply ContinuousLinearMap.opNorm_le_bound V (by positivity)
  intro f
  let Jf := initializationAmplitudeFieldToRenewalFiber f
  have hV : V f =ᵐ[μ] fun x ↦ (n : ℝ)⁻¹ * ∑ k,
      ((∫ y, deterministicTubeRenewalThreeBlockRowValue Theta Psi (rows k) x y
          (Sum.inl (0 : Fin 1)) * f none y ∂μ) +
        ∑ i, ∫ y, deterministicTubeRenewalThreeBlockRowValue Theta Psi
          (rows k) x y (Sum.inr (Sum.inr i)) * f (some i) y ∂μ) := by
    simpa [V, T, U, e, Theta, Psi, rows,
      initializationPostFirstKickHiddenCurveContinuousMap,
      initializationInitialHiddenCurveContinuousMap] using
      initializationActualRenewalCrossOperatorAction target hn expansion z f
  have hKernelAction (x : ℝ) :
      (∫ y, inner ℝ (K (x, y)) (Jf y) ∂μ) =
        ∑ k, ((∫ y, deterministicTubeRenewalThreeBlockRowValue
            Theta Psi (rows k) x y (Sum.inl (0 : Fin 1)) * f none y ∂μ) +
          ∑ i, ∫ y, deterministicTubeRenewalThreeBlockRowValue Theta Psi
            (rows k) x y (Sum.inr (Sum.inr i)) * f (some i) y ∂μ) :=
    integral_deterministicTubeRenewalSummedKernel_inner_embedding_eq
      Theta Psi rows hTheta hPsi f x
  have hAction : (n : ℝ) • V f =ᵐ[μ] fun x ↦
      ∫ y, inner ℝ (K (x, y)) (Jf y) ∂μ := by
    filter_upwards [Lp.coeFn_smul (n : ℝ) (V f), hV] with x hsmul hVx
    calc
      ((n : ℝ) • V f) x = (n : ℝ) * V f x := by
        simpa only [Pi.smul_apply, smul_eq_mul] using hsmul
      _ = (n : ℝ) * ((n : ℝ)⁻¹ * ∑ k,
          ((∫ y, deterministicTubeRenewalThreeBlockRowValue Theta Psi
              (rows k) x y (Sum.inl (0 : Fin 1)) * f none y ∂μ) +
            ∑ i, ∫ y, deterministicTubeRenewalThreeBlockRowValue Theta Psi
              (rows k) x y (Sum.inr (Sum.inr i)) * f (some i) y ∂μ)) := by rw [hVx]
      _ = ∑ k, ((∫ y, deterministicTubeRenewalThreeBlockRowValue
            Theta Psi (rows k) x y (Sum.inl (0 : Fin 1)) * f none y ∂μ) +
          ∑ i, ∫ y, deterministicTubeRenewalThreeBlockRowValue Theta Psi
            (rows k) x y (Sum.inr (Sum.inr i)) * f (some i) y ∂μ) := by
        field_simp [hnR.ne']
      _ = ∫ y, inner ℝ (K (x, y)) (Jf y) ∂μ := (hKernelAction x).symm
  have hkernel := norm_L2_integral_inner_kernel_le K hKmeas hK Jf
    (hEmbed f) ((n : ℝ) • V f) hAction
  have hnorm : (n : ℝ) * ‖V f‖ ≤
      ‖∑ k, deterministicTubeRenewalThreeBlockRowL2 Theta Psi
        (rows k) hTheta hPsi‖ * ‖f‖ := by
    calc
      (n : ℝ) * ‖V f‖ = ‖(n : ℝ) • V f‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hnR.le]
      _ ≤ ‖(memLp_deterministicTubeRenewalSummedKernel
          Theta Psi rows hTheta hPsi).toLp K‖ *
            ‖(hEmbed f).toLp (initializationAmplitudeFieldToRenewalFiber f)‖ := hkernel
      _ = _ := by rw [hrowNorm, hEmbedNorm]
  calc
    ‖V f‖ ≤
        (‖∑ k, deterministicTubeRenewalThreeBlockRowL2 Theta Psi
          (rows k) hTheta hPsi‖ * ‖f‖) / (n : ℝ) :=
      (le_div_iff₀ hnR).2 (by nlinarith [hnorm])
    _ = (‖∑ k, deterministicTubeRenewalThreeBlockRowL2 Theta Psi
        (rows k) hTheta hPsi‖ / (n : ℝ)) * ‖f‖ := by ring

/-- The same row estimate holds after finite shifted-Legendre source
compression, since the compression is an orthogonal projection. -/
theorem norm_initializationActualRenewalCrossOperator_compressed_le
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0)
    (expansion : ℝ) (z : InitializationCoordinate n r → ℝ) :
    ‖(initializationPostFirstKickOutputFeatureEuclideanSynthesis target
        (etaKick n r expansion) z).comp
      (sourceShiftedLegendreL2HilbertEuclideanCompression
        (nonAmplitudeEnvironmentTuple n r z) M).adjoint‖ ≤
      ‖∑ k, deterministicTubeRenewalThreeBlockRowL2
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)
        (initializationInitialHiddenCurveContinuousMap z)
        (initializationOuterFeatureMatrix n r z k)
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion z).continuous_toFun
        (initializationInitialHiddenCurveContinuousMap z).continuous_toFun‖ / (n : ℝ) := by
  calc
    _ ≤ ‖(initializationPostFirstKickOutputFeatureEuclideanSynthesis target
        (etaKick n r expansion) z).comp
          (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
            (nonAmplitudeEnvironmentTuple n r z)).adjoint‖ :=
      norm_comp_sourceShiftedLegendreCompression_adjoint_le_fullSource_adjoint
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationPostFirstKickOutputFeatureEuclideanSynthesis target
          (etaKick n r expansion) z)
    _ ≤ _ := norm_initializationActualRenewalCrossOperator_le
      target hn expansion z

/-- The existing Hilbert renewal event and literal point-score condition
give the explicit mixed-operator bound needed by the strict-high tail. -/
theorem
    norm_initializationActualRenewalCrossOperator_compressed_le_of_hilbertRenewalGoodEvent_of_score_and_fullEntry
    (target : RealTrigPolynomial) {n r d Lgrid M : ℕ}
    (hn : 1 ≤ n) (hr : r ≠ 0)
    (B A W H expansion step x q Lambda s : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hstep : 0 < step) (hx : 0 ≤ x)
    (hnewReach :
      2 * initializationPostFirstKickAnalyticTaylorCoefficientRadius
        n r B A W H target expansion ≤ step * Lgrid)
    (holdReach : 2 * initializationInitialAnalyticTaylorCoefficientRadius n r H ≤
      step * Lgrid)
    {z : InitializationCoordinate n r → ℝ}
    (hgood : z ∈ initializationPostKickHilbertRenewalGoodEvent
      n r d Lgrid B A W H
      (initializationPostFirstKickAnalyticTaylorCoefficientRadius
        n r B A W H target expansion)
      (initializationInitialAnalyticTaylorCoefficientRadius n r H) step x)
    (hq : 0 ≤ q)
    (hscore : ∀ a ∈ Set.Icc (-1 : ℝ) 1,
      initialHiddenKickPointScoreEnergyAtLeast
        (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 a q)
    (hs : 2 ≤ s) (hLambda : 8 * s ^ 2 ≤ Lambda)
    (hkick : Lambda / s ≤
      Real.sqrt ((r : ℝ) * expansion ^ 2 * q) / Real.sqrt (r : ℝ))
    (hold : Real.sqrt ((r : ℝ) * (((n : ℝ) + 1) * H) ^ 2) /
      Real.sqrt (r : ℝ) ≤ s)
    (hprefactor :
      (((n : ℝ) + 1) *
        (postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion + H)) /
        (6 * Real.sqrt (r : ℝ)) ≤ (n : ℝ) ^ 2)
    (hmargin : 5000 * Real.log n ≤ 36 * (Lambda / (2 * s ^ 2)) ^ 2) :
    ‖(initializationPostFirstKickOutputFeatureEuclideanSynthesis target
        (etaKick n r expansion) z).comp
      (sourceShiftedLegendreL2HilbertEuclideanCompression
        (nonAmplitudeEnvironmentTuple n r z) M).adjoint‖ ≤
      (hilbertBernsteinRadius
          ((n : ℝ) * (128 * (2 * Real.exp (7 / 4)))) 8 x +
        32 * (n : ℝ) * (r : ℝ) *
          postKickMixedAnalyticCurveCommonApproximationError
            target n r d B A W H step expansion +
        3 * (n : ℝ) * Real.exp (-21 * Real.log n)) / (n : ℝ) := by
  let C := hilbertBernsteinRadius
      ((n : ℝ) * (128 * (2 * Real.exp (7 / 4)))) 8 x +
    32 * (n : ℝ) * (r : ℝ) *
      postKickMixedAnalyticCurveCommonApproximationError
        target n r d B A W H step expansion +
    3 * (n : ℝ) * Real.exp (-21 * Real.log n)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hn)
  have hP : 0 ≤ postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion :=
    postFirstKickHiddenWeightCoordinateUpper_nonneg n r B A W H target expansion
      hB hA hW hH
  have herror : 0 ≤ postKickMixedAnalyticCurveCommonApproximationError
      target n r d B A W H step expansion := by
    dsimp [postKickMixedAnalyticCurveCommonApproximationError,
      postKickAnalyticCurveGridApproximationError]
    positivity
  have hC : 0 ≤ C := by
    dsimp [C, hilbertBernsteinRadius]
    positivity
  have hrows :=
    norm_sum_initializationPostFirstKickThreeBlockRowL2_le_of_hilbertRenewalGoodEvent_of_score_and_fullEntry
      target hn hr B A W H expansion step x q Lambda s
      hB hA hW hH hstep hnewReach holdReach hgood hq hscore hs hLambda hkick hold
      hprefactor hmargin
  calc
    _ ≤ ‖∑ k, deterministicTubeRenewalThreeBlockRowL2
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)
        (initializationInitialHiddenCurveContinuousMap z)
        (initializationOuterFeatureMatrix n r z k)
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion z).continuous_toFun
        (initializationInitialHiddenCurveContinuousMap z).continuous_toFun‖ / (n : ℝ) :=
      norm_initializationActualRenewalCrossOperator_compressed_le target
        (by omega) expansion z
    _ ≤ C / (n : ℝ) := by
      exact (div_le_div_of_nonneg_right hrows hnR.le)
    _ = _ := by rfl

/-- The actual compressed renewal operator also admits the initialized
order-zero envelope route to old/new separation. The old-curve norm is
derived from `henvelope`; no full-entry `(n+1)H` lower-separation premise is
retained. -/
theorem
    norm_initializationActualRenewalCrossOperator_compressed_le_of_hilbertRenewalGoodEvent_of_score_and_initialCurveEnvelope
    (target : RealTrigPolynomial) {n r d Lgrid M N : ℕ}
    (hn : 1 ≤ n) (hr : r ≠ 0)
    (B A W H expansion step x q Lambda s : ℝ)
    {nodeBound energyBound anchorBound : ℝ}
    (hN : 0 < N) (hτ : 0 ≤ energyBound)
    (hanchor : 0 ≤ anchorBound) (hnode : 0 ≤ nodeBound)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hstep : 0 < step) (hx : 0 ≤ x)
    (hnewReach :
      2 * initializationPostFirstKickAnalyticTaylorCoefficientRadius
        n r B A W H target expansion ≤ step * Lgrid)
    (holdReach : 2 * initializationInitialAnalyticTaylorCoefficientRadius n r H ≤
      step * Lgrid)
    {z : InitializationCoordinate n r → ℝ}
    (hgood : z ∈ initializationPostKickHilbertRenewalGoodEvent
      n r d Lgrid B A W H
      (initializationPostFirstKickAnalyticTaylorCoefficientRadius
        n r B A W H target expansion)
      (initializationInitialAnalyticTaylorCoefficientRadius n r H) step x)
    (henvelope : z ∈ initializationInitialCurveEnvelopeGoodEvent
      n r N nodeBound energyBound anchorBound)
    (hq : 0 ≤ q)
    (hscore : ∀ a ∈ Set.Icc (-1 : ℝ) 1,
      initialHiddenKickPointScoreEnergyAtLeast
        (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 a q)
    (hs : 2 ≤ s) (hLambda : 8 * s ^ 2 ≤ Lambda)
    (hkick : Lambda / s ≤
      Real.sqrt ((r : ℝ) * expansion ^ 2 * q) / Real.sqrt (r : ℝ))
    (hEnvelopeScale : anchorBound + nodeBound +
      (Real.sqrt energyBound * Real.sqrt ((n : ℝ) * (4 : ℝ) ^ 11)) * (1 / N) ≤ s)
    (hprefactor :
      (((n : ℝ) + 1) *
        (postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion + H)) /
        (6 * Real.sqrt (r : ℝ)) ≤ (n : ℝ) ^ 2)
    (hmargin : 5000 * Real.log n ≤ 36 * (Lambda / (2 * s ^ 2)) ^ 2) :
    ‖(initializationPostFirstKickOutputFeatureEuclideanSynthesis target
        (etaKick n r expansion) z).comp
      (sourceShiftedLegendreL2HilbertEuclideanCompression
        (nonAmplitudeEnvironmentTuple n r z) M).adjoint‖ ≤
      (hilbertBernsteinRadius
          ((n : ℝ) * (128 * (2 * Real.exp (7 / 4)))) 8 x +
        32 * (n : ℝ) * (r : ℝ) *
          postKickMixedAnalyticCurveCommonApproximationError
            target n r d B A W H step expansion +
        3 * (n : ℝ) * Real.exp (-21 * Real.log n)) / (n : ℝ) := by
  let C := hilbertBernsteinRadius
      ((n : ℝ) * (128 * (2 * Real.exp (7 / 4)))) 8 x +
    32 * (n : ℝ) * (r : ℝ) *
      postKickMixedAnalyticCurveCommonApproximationError
        target n r d B A W H step expansion +
    3 * (n : ℝ) * Real.exp (-21 * Real.log n)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hn)
  have hrows :=
    norm_sum_initializationPostFirstKickThreeBlockRowL2_le_of_hilbertRenewalGoodEvent_of_score_and_initialCurveEnvelope
      target hn hr B A W H expansion step x q Lambda s
      hN hτ hanchor hnode hB hA hW hH hstep hnewReach holdReach hgood henvelope
      hq hscore hs hLambda hkick hEnvelopeScale hprefactor hmargin
  calc
    _ ≤ ‖∑ k, deterministicTubeRenewalThreeBlockRowL2
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)
        (initializationInitialHiddenCurveContinuousMap z)
        (initializationOuterFeatureMatrix n r z k)
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion z).continuous_toFun
        (initializationInitialHiddenCurveContinuousMap z).continuous_toFun‖ / (n : ℝ) :=
      norm_initializationActualRenewalCrossOperator_compressed_le target
        (by omega) expansion z
    _ ≤ C / (n : ℝ) := by
      exact (div_le_div_of_nonneg_right hrows hnR.le)
    _ = _ := by rfl


end

end MMNNTrain
