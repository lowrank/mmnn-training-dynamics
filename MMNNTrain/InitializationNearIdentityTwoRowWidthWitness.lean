import MMNNTrain.InitializationNearIdentityFiveActualWitness
import MMNNTrain.InitializationRawSupport

/-!
The two-row near-identity raw initialization witness at every width `2 + m`
and rank `1 + s`.

The first output row is exactly the constant feature one.  The second is a
near-identity realization of either the sine or cosine mode of index `k`.
All remaining output rows and hidden coordinates vanish.  For the raw-support
interface, the precise compact-coordinate hypotheses are `0 < epsilon < 1`;
the Gaussian outer weights and all other Gaussian coordinates need no bounds.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The nonconstant real Fourier mode selected by the second witness row. -/
inductive NearIdentityTwoRowMode where
  | cosine
  | sine
deriving DecidableEq

/-- The outer phase selecting the indicated real Fourier mode. -/
def nearIdentityTwoRowModePhase : NearIdentityTwoRowMode → ℝ
  | .cosine => Real.pi / 2
  | .sine => 0

/-- The `k`th positive Fourier frequency in the source normalization. -/
def nearIdentityTwoRowOuterFrequency (k : ℕ) : ℝ :=
  Real.pi * (k + 1)

/-- The limiting nonconstant outer feature selected by the second row. -/
def nearIdentityTwoRowModeIdealFeature (mode : NearIdentityTwoRowMode) (k : ℕ) (x : ℝ) : ℝ :=
  match mode with
  | .cosine => Real.cos (nearIdentityTwoRowOuterFrequency k * x)
  | .sine => Real.sin (nearIdentityTwoRowOuterFrequency k * x)

/-- At width `2 + m` and rank `1 + s`, retain two nonzero output rows:
the constant row and one near-identity Fourier row. -/
def nearIdentityTwoRowWidthWitnessSample (m s : ℕ) (mode : NearIdentityTwoRowMode)
    (k : ℕ) (epsilon : ℝ) :
    InitializationCoordinate (2 + m) (1 + s) → ℝ
  | .innerFrequency _ => epsilon
  | .innerPhase _ => 0
  | .outerWeight row hidden =>
      Fin.addCases
        (fun row' ↦ Fin.addCases
          (fun _ ↦ Fin.cases 0 (fun _ ↦ nearIdentityTwoRowOuterFrequency k) row')
          (fun _ ↦ 0) hidden)
        (fun _ ↦ 0) row
  | .outerBias row =>
      Fin.addCases
        (fun row' ↦ Fin.cases (Real.pi / 2) (fun _ ↦ nearIdentityTwoRowModePhase mode) row')
        (fun _ ↦ 0) row
  | .outputBias => 0
  | .outputAmplitude _ => 0
  | .hiddenBias _ => 0
  | .hiddenWeight hidden input =>
      Fin.addCases
        (fun _ ↦ Fin.addCases
          (fun input' ↦ Fin.cases epsilon⁻¹ (fun _ ↦ 0) input')
          (fun _ ↦ 0) input)
        (fun _ ↦ 0) hidden

/-- The active hidden coordinate is the sine-normalized near-identity curve. -/
theorem initialHiddenCoordinate_nearIdentityTwoRowWidthWitnessSample_zero
    (m s : ℕ) (mode : NearIdentityTwoRowMode) (k : ℕ) (epsilon x : ℝ) :
    initialHiddenCoordinateFromEnvironment
        (nonAmplitudeEnvironmentTuple (2 + m) (1 + s)
          (nearIdentityTwoRowWidthWitnessSample m s mode k epsilon))
        (Fin.castAdd s (0 : Fin 1)) x = nearIdentityHidden epsilon x := by
  rw [initialHiddenCoordinateFromEnvironment_nonAmplitudeEnvironmentTuple]
  unfold hiddenCoordinate innerFeature
  simp [decodeInitialization, nearIdentityTwoRowWidthWitnessSample,
    nearIdentityHidden, Fin.sum_univ_succ, Fin.sum_univ_add, div_eq_mul_inv]
  ring

/-- Every added hidden coordinate is exactly zero. -/
theorem initialHiddenCoordinate_nearIdentityTwoRowWidthWitnessSample_extra
    (m s : ℕ) (mode : NearIdentityTwoRowMode) (k : ℕ) (epsilon : ℝ)
    (hidden : Fin s) (x : ℝ) :
    initialHiddenCoordinateFromEnvironment
        (nonAmplitudeEnvironmentTuple (2 + m) (1 + s)
          (nearIdentityTwoRowWidthWitnessSample m s mode k epsilon))
        (Fin.natAdd 1 hidden) x = 0 := by
  rw [initialHiddenCoordinateFromEnvironment_nonAmplitudeEnvironmentTuple]
  unfold hiddenCoordinate innerFeature
  simp [decodeInitialization, nearIdentityTwoRowWidthWitnessSample]

/-- The first output row decodes to the constant feature one. -/
theorem initialOuterFeature_nearIdentityTwoRowWidthWitnessSample_zero
    (m s : ℕ) (mode : NearIdentityTwoRowMode) (k : ℕ) (epsilon x : ℝ) :
    initialOuterFeatureFromEnvironment
        (nonAmplitudeEnvironmentTuple (2 + m) (1 + s)
          (nearIdentityTwoRowWidthWitnessSample m s mode k epsilon))
        (Fin.castAdd m (0 : Fin 2)) x = 1 := by
  rw [initialOuterFeatureFromEnvironment_nonAmplitudeEnvironmentTuple]
  unfold outerFeature outerPhase hiddenCurve hiddenCoordinate innerFeature
  simp [decodeInitialization, nearIdentityTwoRowWidthWitnessSample,
    Fin.sum_univ_succ, Fin.sum_univ_add, Real.sin_pi_div_two]

/-- The second output row decodes to the selected near-identity Fourier feature. -/
theorem initialOuterFeature_nearIdentityTwoRowWidthWitnessSample_one
    (m s : ℕ) (mode : NearIdentityTwoRowMode) (k : ℕ) (epsilon x : ℝ) :
    initialOuterFeatureFromEnvironment
        (nonAmplitudeEnvironmentTuple (2 + m) (1 + s)
          (nearIdentityTwoRowWidthWitnessSample m s mode k epsilon))
        (Fin.castAdd m (1 : Fin 2)) x =
      nearIdentityOuterFeature (nearIdentityTwoRowModePhase mode)
        (nearIdentityTwoRowOuterFrequency k) epsilon x := by
  rw [initialOuterFeatureFromEnvironment_nonAmplitudeEnvironmentTuple]
  unfold outerFeature outerPhase hiddenCurve hiddenCoordinate innerFeature
  simp [decodeInitialization, nearIdentityTwoRowWidthWitnessSample,
    nearIdentityOuterFeature, nearIdentityHidden, Fin.sum_univ_succ,
    Fin.sum_univ_add, div_eq_mul_inv]
  have hOne : (1 : Fin 2) = Fin.succ (0 : Fin 1) := by
    apply Fin.ext
    norm_num
  rw [hOne, Fin.cases_succ, Fin.cases_succ]
  ring

/-- Every added output row decodes to the zero feature. -/
theorem initialOuterFeature_nearIdentityTwoRowWidthWitnessSample_extra
    (m s : ℕ) (mode : NearIdentityTwoRowMode) (k : ℕ) (epsilon : ℝ)
    (row : Fin m) (x : ℝ) :
    initialOuterFeatureFromEnvironment
        (nonAmplitudeEnvironmentTuple (2 + m) (1 + s)
          (nearIdentityTwoRowWidthWitnessSample m s mode k epsilon))
        (Fin.natAdd 2 row) x = 0 := by
  rw [initialOuterFeatureFromEnvironment_nonAmplitudeEnvironmentTuple]
  unfold outerFeature outerPhase hiddenCurve hiddenCoordinate innerFeature
  simp [decodeInitialization, nearIdentityTwoRowWidthWitnessSample,
    Fin.sum_univ_succ, Fin.sum_univ_add]

/-- The selected second row has the pointwise near-identity Fourier error. -/
theorem abs_initialOuterFeature_nearIdentityTwoRowWidthWitnessSample_one_sub_ideal
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (m s : ℕ) (mode : NearIdentityTwoRowMode)
    (k : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |initialOuterFeatureFromEnvironment
        (nonAmplitudeEnvironmentTuple (2 + m) (1 + s)
          (nearIdentityTwoRowWidthWitnessSample m s mode k epsilon))
        (Fin.castAdd m (1 : Fin 2)) x - nearIdentityTwoRowModeIdealFeature mode k x| ≤
      |nearIdentityTwoRowOuterFrequency k| * (epsilon ^ 2 / 6) := by
  rw [initialOuterFeature_nearIdentityTwoRowWidthWitnessSample_one]
  cases mode
  · exact abs_nearIdentityOuterFeature_sub_cos_le hepsilon hx
  · exact abs_nearIdentityOuterFeature_sub_sin_le hepsilon hx

/-- The mode-selecting phase always lies in the interior of the outer-bias support. -/
theorem nearIdentityTwoRowModePhase_mem_Ioo (mode : NearIdentityTwoRowMode) :
    nearIdentityTwoRowModePhase mode ∈ Set.Ioo (-Real.pi) Real.pi := by
  cases mode
  · change -Real.pi < Real.pi / 2 ∧ Real.pi / 2 < Real.pi
    constructor <;> nlinarith [Real.pi_pos]
  · change -Real.pi < 0 ∧ 0 < Real.pi
    constructor <;> linarith [Real.pi_pos]

/-- The compact inner-frequency coordinates satisfy their support condition
whenever the near-identity scale is in `(0, 1)`. -/
theorem nearIdentityTwoRowWidthWitnessSample_innerFrequency_mem_Ioo
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hepsilon_one : epsilon < 1)
    (m s : ℕ) (mode : NearIdentityTwoRowMode) (k : ℕ) :
    ∀ input, nearIdentityTwoRowWidthWitnessSample m s mode k epsilon (.innerFrequency input) ∈
      Set.Ioo (-1 : ℝ) 1 := by
  intro input
  simpa [nearIdentityTwoRowWidthWitnessSample] using
    (show (-1 : ℝ) < epsilon ∧ epsilon < 1 from ⟨by linarith, hepsilon_one⟩)

/-- The compact inner-phase coordinates are all the supported value zero. -/
theorem nearIdentityTwoRowWidthWitnessSample_innerPhase_mem_Ioo
    (m s : ℕ) (mode : NearIdentityTwoRowMode) (k : ℕ) (epsilon : ℝ) :
    ∀ input, nearIdentityTwoRowWidthWitnessSample m s mode k epsilon (.innerPhase input) ∈
      Set.Ioo (-1 : ℝ) 1 := by
  intro input
  norm_num [nearIdentityTwoRowWidthWitnessSample]

/-- Every outer bias of the two-row witness lies in the full-period support interior. -/
theorem nearIdentityTwoRowWidthWitnessSample_outerBias_mem_Ioo
    (m s : ℕ) (mode : NearIdentityTwoRowMode) (k : ℕ) (epsilon : ℝ) :
    ∀ row, nearIdentityTwoRowWidthWitnessSample m s mode k epsilon (.outerBias row) ∈
      Set.Ioo (-Real.pi) Real.pi := by
  intro row
  refine Fin.addCases ?_ ?_ row
  · intro row'
    refine Fin.cases ?_ ?_ row'
    · simp [nearIdentityTwoRowWidthWitnessSample]
      constructor <;> nlinarith [Real.pi_pos]
    · intro _
      simpa [nearIdentityTwoRowWidthWitnessSample] using
        nearIdentityTwoRowModePhase_mem_Ioo mode
  · intro _
    simp [nearIdentityTwoRowWidthWitnessSample]
    exact Real.pi_pos

/-- The two-row witness is a supported point of the complete initialization law
at every positive near-identity scale below one. -/
theorem mem_support_nearIdentityTwoRowWidthWitnessSample
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hepsilon_one : epsilon < 1)
    (m s : ℕ) (mode : NearIdentityTwoRowMode) (k : ℕ) :
    nearIdentityTwoRowWidthWitnessSample m s mode k epsilon ∈
      (initializationProbabilitySpace (2 + m) (1 + s) :
        Measure (InitializationCoordinate (2 + m) (1 + s) → ℝ)).support := by
  apply mem_support_initializationProbabilitySpace
  · omega
  · omega
  · exact nearIdentityTwoRowWidthWitnessSample_innerFrequency_mem_Ioo
      hepsilon hepsilon_one m s mode k
  · exact nearIdentityTwoRowWidthWitnessSample_innerPhase_mem_Ioo m s mode k epsilon
  · exact nearIdentityTwoRowWidthWitnessSample_outerBias_mem_Ioo m s mode k epsilon

end

end MMNNTrain
