import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationAmplitudeEnvironment
import Mathlib.MeasureTheory.Measure.Support

/-!
Support facts for the finite-coordinate initialization law.

The raw five-row Gram argument only needs positive measure near a concrete
environment.  This module reduces that condition to the elementary interior
support conditions of the initialization coordinates.  It deliberately does
not assert that any particular environment has a positive Gram determinant.
-/

namespace MMNNTrain

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

noncomputable section

/-- A finite product has every coordinatewise supported point in its support. -/
theorem mem_support_pi_of_mem_support {ι : Type*} {α : ι → Type*}
    [Fintype ι] [∀ i, TopologicalSpace (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, BorelSpace (α i)] {μ : ∀ i, Measure (α i)} [∀ i, SigmaFinite (μ i)]
    {x : ∀ i, α i} (hx : ∀ i, x i ∈ (μ i).support) :
    x ∈ (Measure.pi μ).support := by
  rw [Measure.support_eq_forall_isOpen]
  intro U hxU hU
  obtain ⟨s, ⟨hs, hsU⟩⟩ := isOpen_pi_iff'.mp hU x hxU
  apply lt_of_lt_of_le ?_ (measure_mono hsU)
  rw [Measure.pi_pi]
  rw [CanonicallyOrderedAdd.prod_pos]
  intro i _
  have hxi := hx i
  rw [Measure.support_eq_forall_isOpen] at hxi
  exact hxi (s i) (hs i).2 (hs i).1

/-- A continuous image of a supported point is supported by the image law. -/
theorem mem_support_map_of_mem_support {X Y : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {μ : Measure X} {f : X → Y} (hf : Continuous f) {x : X}
    (hx : x ∈ μ.support) : f x ∈ (μ.map f).support := by
  rw [Measure.support_eq_forall_isOpen] at hx ⊢
  intro U hfxU hU
  rw [Measure.map_apply hf.measurable hU.measurableSet]
  exact hx (f ⁻¹' U) hfxU (hU.preimage hf)

/-- Every interior point of the compact source-uniform law lies in its
measure-theoretic support. -/
theorem mem_support_normalizedIntervalMeasure {x : ℝ}
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    x ∈ normalizedIntervalMeasure.support := by
  rw [Measure.support_eq_forall_isOpen]
  intro U hxU hU
  rw [normalizedIntervalMeasure, Measure.smul_apply,
    Measure.restrict_apply hU.measurableSet]
  refine ENNReal.mul_pos (by norm_num) ?_
  let V : Set ℝ := U ∩ Set.Ioo (-1 : ℝ) 1
  have hVopen : IsOpen V := hU.inter isOpen_Ioo
  have hxV : x ∈ V := ⟨hxU, hx⟩
  have hVpos : 0 < volume V := hVopen.measure_pos volume ⟨x, hxV⟩
  exact ne_of_gt (hVpos.trans_le (measure_mono fun y hy ↦
    ⟨hy.1, ⟨hy.2.1.le, hy.2.2.le⟩⟩))

/-- Every interior point of the outer-bias full-period law lies in its
measure-theoretic support. -/
theorem mem_support_fullPeriodUniformMeasure {x : ℝ}
    (hx : x ∈ Set.Ioo (-Real.pi) Real.pi) :
    x ∈ fullPeriodUniformMeasure.support := by
  rw [Measure.support_eq_forall_isOpen]
  intro U hxU hU
  rw [fullPeriodUniformMeasure, Measure.smul_apply,
    Measure.restrict_apply hU.measurableSet]
  refine ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top) ?_
  let V : Set ℝ := U ∩ Set.Ioo (-Real.pi) Real.pi
  have hVopen : IsOpen V := hU.inter isOpen_Ioo
  have hxV : x ∈ V := ⟨hxU, hx⟩
  have hVpos : 0 < volume V := hVopen.measure_pos volume ⟨x, hxV⟩
  exact ne_of_gt (hVpos.trans_le (measure_mono fun y hy ↦
    ⟨hy.1, ⟨hy.2.1.le, hy.2.2.le⟩⟩))

/-- A nondegenerate real Gaussian has full topological support. -/
theorem mem_support_gaussianReal {mean : ℝ} {variance : ℝ≥0} (hvariance : variance ≠ 0)
    (x : ℝ) : x ∈ (gaussianReal mean variance).support := by
  let _ : Measure.IsOpenPosMeasure (gaussianReal mean variance) :=
    (gaussianReal_absolutelyContinuous' mean hvariance).isOpenPosMeasure
  rw [Measure.support_eq_univ]
  simp

/-- The outer-weight variance is nonzero at positive rank. -/
theorem outerWeightVariance_ne_zero {r : ℕ} (hr : r ≠ 0) : outerWeightVariance r ≠ 0 := by
  simp [outerWeightVariance, hr]

/-- The initially trainable Gaussian variance is nonzero at positive width. -/
theorem trainableVariance_ne_zero {n : ℕ} (hn : n ≠ 0) : trainableVariance n ≠ 0 := by
  simp [trainableVariance, hn]

/-- An initialization tuple with compact coordinates in their interiors is a
supported point of the complete finite product law. -/
theorem mem_support_initializationProbabilitySpace {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0)
    {z : InitializationCoordinate n r → ℝ}
    (hfrequency : ∀ j, z (.innerFrequency j) ∈ Set.Ioo (-1 : ℝ) 1)
    (hphase : ∀ j, z (.innerPhase j) ∈ Set.Ioo (-1 : ℝ) 1)
    (houterBias : ∀ k, z (.outerBias k) ∈ Set.Ioo (-Real.pi) Real.pi) :
    z ∈ (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).support := by
  change z ∈ (Measure.pi (fun i ↦ initializationMarginal n r i :
    InitializationCoordinate n r → Measure ℝ)).support
  apply mem_support_pi_of_mem_support
  intro i
  cases i with
  | innerFrequency j => exact mem_support_normalizedIntervalMeasure (hfrequency j)
  | innerPhase j => exact mem_support_normalizedIntervalMeasure (hphase j)
  | outerWeight k i =>
      exact mem_support_gaussianReal (outerWeightVariance_ne_zero hr) (z (.outerWeight k i))
  | outerBias k => exact mem_support_fullPeriodUniformMeasure (houterBias k)
  | outputBias =>
      exact mem_support_gaussianReal (trainableVariance_ne_zero hn) (z .outputBias)
  | outputAmplitude k =>
      exact mem_support_gaussianReal (trainableVariance_ne_zero hn) (z (.outputAmplitude k))
  | hiddenBias i =>
      exact mem_support_gaussianReal (trainableVariance_ne_zero hn) (z (.hiddenBias i))
  | hiddenWeight i j =>
      exact mem_support_gaussianReal (trainableVariance_ne_zero hn) (z (.hiddenWeight i j))

/-- The non-amplitude coordinate projection is continuous. -/
theorem continuous_nonAmplitudeEnvironmentTuple (n r : ℕ) :
    Continuous (nonAmplitudeEnvironmentTuple n r) := by
  unfold nonAmplitudeEnvironmentTuple
  exact continuous_pi fun j ↦ continuous_apply (j : InitializationCoordinate n r)

/-- The complementary environment of any interior initialization tuple is
supported by its exact mapped law. -/
theorem mem_support_nonAmplitudeEnvironmentTuple {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0)
    {z : InitializationCoordinate n r → ℝ}
    (hfrequency : ∀ j, z (.innerFrequency j) ∈ Set.Ioo (-1 : ℝ) 1)
    (hphase : ∀ j, z (.innerPhase j) ∈ Set.Ioo (-1 : ℝ) 1)
    (houterBias : ∀ k, z (.outerBias k) ∈ Set.Ioo (-Real.pi) Real.pi) :
    nonAmplitudeEnvironmentTuple n r z ∈
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r)).support := by
  exact mem_support_map_of_mem_support (continuous_nonAmplitudeEnvironmentTuple n r)
    (mem_support_initializationProbabilitySpace hn hr hfrequency hphase houterBias)

end

end MMNNTrain
