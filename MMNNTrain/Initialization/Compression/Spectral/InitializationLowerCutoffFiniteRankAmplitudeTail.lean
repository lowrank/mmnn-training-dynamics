import MMNNTrain.Initialization.Reference.InitializationActualStrictHighProjectedGaussianGlobalTail
import MMNNTrain.Initialization.Compression.Spectral.InitializationAdaptiveCutoffBandInitialBoundsGlobalTail
import MMNNTrain.Initialization.Reference.InitializationActualStrictHighSourceFiniteRankTail
import MMNNTrain.Initialization.Reference.InitializationPositiveStrictLocalizedDegreeSubpower

/-!
# Finite-rank tail for the exposed lower-cutoff amplitude

The lower continuous cutoff is the same finite-rank projector as the strict
high projector at its lower threshold.  Its Gaussian radius is therefore
controlled by the shifted-Legendre rank, not the ambient output width.
-/

namespace MMNNTrain

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- A rank-sized Gaussian radius with one unit of slack. -/
noncomputable def initializationLowerCutoffFiniteRankGaussianRadius
    (r M : ℕ) (delta : ℝ) : ℝ :=
  Real.sqrt ((4 * (((r + 1) * (M + 1) : ℕ) : ℝ) / 3) *
    (Real.log delta⁻¹ + 1 / 2)) + 1

/-- The lower-cutoff amplitude radius is no larger than the already scheduled
finite-rank high-source radius, whose extra factor is at least one. -/
theorem initializationLowerCutoffFiniteRankGaussianRadius_le_highSourceRadius
    (r M : ℕ) (W delta : ℝ) :
    initializationLowerCutoffFiniteRankGaussianRadius r M delta ≤
      initializationStrictHighFiniteRankGaussianSourceRadius r M W delta := by
  have hone : (1 : ℝ) ≤ Real.sqrt (1 + (r : ℝ) * W ^ 2) := by
    have hbase : (1 : ℝ) ≤ 1 + (r : ℝ) * W ^ 2 := by
      nlinarith [mul_nonneg (Nat.cast_nonneg r) (sq_nonneg W)]
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hbase
  have hR : 0 ≤ initializationStrictHighFiniteRankGaussianAmplitudeRadius r M delta :=
    Real.sqrt_nonneg _
  change initializationStrictHighFiniteRankGaussianAmplitudeRadius r M delta + 1 ≤
    Real.sqrt (1 + (r : ℝ) * W ^ 2) *
      initializationStrictHighFiniteRankGaussianAmplitudeRadius r M delta + 1
  have hmul : initializationStrictHighFiniteRankGaussianAmplitudeRadius r M delta ≤
      Real.sqrt (1 + (r : ℝ) * W ^ 2) *
        initializationStrictHighFiniteRankGaussianAmplitudeRadius r M delta := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hone hR
  exact add_le_add_left hmul 1

/-- The exposed lower-cutoff amplitude has a finite-rank, rather than a
full-width, Gaussian norm tail. -/
theorem measure_initializationLowerCutoffAmplitude_ge_finiteRankRadius_le
    {n r M : ℕ} (hn : n ≠ 0) (sigma : ℝ)
    {delta : ℝ} (hdelta : 0 < delta) (hdeltaOne : delta ≤ 1) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | initializationLowerCutoffFiniteRankGaussianRadius r M delta ≤
        ‖(sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
          (M := M) (nonAmplitudeEnvironmentTuple n r z) (sigma ^ 2)).toEuclideanLin
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖} ≤
      ENNReal.ofReal delta := by
  let q : ℝ := (4 * (((r + 1) * (M + 1) : ℕ) : ℝ) / 3) *
    (Real.log delta⁻¹ + 1 / 2)
  let radius : ℝ := initializationLowerCutoffFiniteRankGaussianRadius r M delta
  have hinv : (1 : ℝ) ≤ delta⁻¹ := (one_le_inv₀ hdelta).2 hdeltaOne
  have hq : 0 ≤ q := by
    dsimp only [q]
    have hlog : 0 ≤ Real.log delta⁻¹ := Real.log_nonneg hinv
    positivity
  have hradius : 0 ≤ radius := by
    dsimp only [radius, initializationLowerCutoffFiniteRankGaussianRadius]
    positivity
  have hqrad : q ≤ radius ^ 2 := by
    dsimp only [radius, initializationLowerCutoffFiniteRankGaussianRadius]
    have hsqrt := Real.sq_sqrt hq
    nlinarith [Real.sqrt_nonneg q]
  have hsubset :
      {z : InitializationCoordinate n r → ℝ | radius ≤
        ‖(sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
          (M := M) (nonAmplitudeEnvironmentTuple n r z) (sigma ^ 2)).toEuclideanLin
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖} ⊆
      {z | q ≤
        ‖(sourceActualCompressionStrictHighProjectionMatrix
          (M := M) (nonAmplitudeEnvironmentTuple n r z) sigma).toEuclideanLin
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ^ 2} := by
    intro z hz
    have hnorm : 0 ≤
        ‖(sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
          (M := M) (nonAmplitudeEnvironmentTuple n r z) (sigma ^ 2)).toEuclideanLin
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ := norm_nonneg _
    have hsquare : radius ^ 2 ≤
        ‖(sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
          (M := M) (nonAmplitudeEnvironmentTuple n r z) (sigma ^ 2)).toEuclideanLin
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ^ 2 := by
      exact (sq_le_sq₀ hradius hnorm).2 hz
    change q ≤
      ‖(sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
        (M := M) (nonAmplitudeEnvironmentTuple n r z) (sigma ^ 2)).toEuclideanLin
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ^ 2
    exact hqrad.trans hsquare
  have htail := measure_initializationActualStrictHighAmplitude_norm_sq_ge_of_failureBudget
    (r := r) (M := M) hn sigma hdelta
  exact (measure_mono hsubset).trans (by simpa only [q] using htail)

/-- The same rank-sized estimate applies to the exposed lower-cutoff event
used by the adaptive cutoff-band conditional Gaussian ledger. -/
theorem measure_map_initializationAdaptiveCutoffBandLowerRadiusBoundEvent_compl_le_finiteRank
    {n r M : ℕ} (hn : n ≠ 0) (sigma : ℝ)
    {delta : ℝ} (hdelta : 0 < delta) (hdeltaOne : delta ≤ 1) :
    ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M sigma))
      (initializationAdaptiveCutoffBandLowerRadiusBoundEvent n r
        (initializationLowerCutoffFiniteRankGaussianRadius r M delta))ᶜ ≤
      ENNReal.ofReal delta := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := initializationActualStrictEnvironmentHigh (n := n) (r := r) M sigma
  let radius := initializationLowerCutoffFiniteRankGaussianRadius r M delta
  let E := initializationAdaptiveCutoffBandLowerRadiusBoundEvent n r radius
  have hE : MeasurableSet E :=
    measurableSet_initializationAdaptiveCutoffBandLowerRadiusBoundEvent n r radius
  have hX : Measurable X := measurable_initializationActualStrictEnvironmentHigh n r M sigma
  have hsubset : X ⁻¹' Eᶜ ⊆
      {z | radius ≤
        ‖(sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
          (M := M) (nonAmplitudeEnvironmentTuple n r z) (sigma ^ 2)).toEuclideanLin
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖} := by
    intro z hz
    change ¬ ‖(sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
      (M := M) (nonAmplitudeEnvironmentTuple n r z) (sigma ^ 2)).toEuclideanLin
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ≤ radius at hz
    exact (lt_of_not_ge hz).le
  calc
    (μ.map X) Eᶜ = μ (X ⁻¹' Eᶜ) := Measure.map_apply hX hE.compl
    _ ≤ μ {z | radius ≤
      ‖(sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
        (M := M) (nonAmplitudeEnvironmentTuple n r z) (sigma ^ 2)).toEuclideanLin
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖} :=
      measure_mono hsubset
    _ ≤ ENNReal.ofReal delta :=
      measure_initializationLowerCutoffAmplitude_ge_finiteRankRadius_le hn sigma
        hdelta hdeltaOne

/-- On the actual positive-cutoff logarithmic schedule, the lower-cutoff
Gaussian amplitude radius inherits the proved subpower high-source cap. -/
theorem eventually_positiveFineLowerCutoffFiniteRankRadius_le_fortiethPower
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let M := generalDeltaStrictTailDegree n r (q / 4) 1 (1 / (n : ℝ) ^ 20)
      initializationLowerCutoffFiniteRankGaussianRadius r M (q / 4) ≤
        (n : ℝ) ^ ((1 : ℝ) / 40) := by
  have hcap := eventually_positiveStrictLocalizedHighSourceRadius_le_fortiethPower hR hD
  filter_upwards [hcap] with n hcap
  dsimp only at hcap ⊢
  exact (initializationLowerCutoffFiniteRankGaussianRadius_le_highSourceRadius
    (logarithmicHiddenRank R n)
    (generalDeltaStrictTailDegree n (logarithmicHiddenRank R n)
      (logarithmicTailTolerance n (D + 5) / 4) 1 (1 / (n : ℝ) ^ 20))
    (fullEntryGaussianOuterThreshold n (logarithmicHiddenRank R n)
      (logarithmicTailTolerance n (D + 5)))
    (logarithmicTailTolerance n (D + 5) / 4)).trans hcap

#print axioms measure_initializationLowerCutoffAmplitude_ge_finiteRankRadius_le
#print axioms measure_map_initializationAdaptiveCutoffBandLowerRadiusBoundEvent_compl_le_finiteRank
#print axioms initializationLowerCutoffFiniteRankGaussianRadius_le_highSourceRadius
#print axioms eventually_positiveFineLowerCutoffFiniteRankRadius_le_fortiethPower

end

end MMNNTrain
