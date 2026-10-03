import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureCompactFunctional
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
Relative full support of the transported normalized source measure.

Although the normalized interval measure is not positive on every open subset
of the ambient real line, its transport to the compact interval subtype is
positive on every nonempty relative open.  This is the exact support property
used by the compact sine-feature moment argument.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The interior source points, regarded as a set of the compact interval
subtype. -/
def uniformSineFeatureCompactInterior : Set (Set.Icc (-1 : ℝ) 1) :=
  {x | (x : ℝ) ∈ Set.Ioo (-1 : ℝ) 1}

/-- Interior points are dense in the compact source interval. -/
theorem dense_uniformSineFeatureCompactInterior :
    Dense uniformSineFeatureCompactInterior := by
  rw [Subtype.dense_iff]
  rw [show ((↑) '' uniformSineFeatureCompactInterior : Set ℝ) = Set.Ioo (-1 : ℝ) 1 by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, ⟨hx.1.le, hx.2.le⟩⟩, hx, rfl⟩]
  rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]

/-- The transported normalized source law has positive mass on every
nonempty relative open subset of the compact interval. -/
theorem isOpenPosMeasure_uniformSineFeatureCompactMeasure :
    Measure.IsOpenPosMeasure uniformSineFeatureCompactMeasure where
  open_pos U hU hUne := by
    obtain ⟨y, hyU, hyInterior⟩ :=
      dense_uniformSineFeatureCompactInterior.inter_open_nonempty U hU hUne
    obtain ⟨V, hV, rfl⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.mp hU
    have hyV : (y : ℝ) ∈ V := by exact hyU
    change (y : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 at hyInterior
    have hVinterior_pos : 0 < volume (V ∩ Set.Ioo (-1 : ℝ) 1) :=
      (hV.inter isOpen_Ioo).measure_pos volume ⟨y, hyV, hyInterior⟩
    have hvolume : volume (V ∩ Set.Icc (-1 : ℝ) 1) ≠ 0 := by
      apply ne_of_gt
      exact hVinterior_pos.trans_le (measure_mono fun x hx ↦
        ⟨hx.1, ⟨hx.2.1.le, hx.2.2.le⟩⟩)
    rw [uniformSineFeatureCompactMeasure,
      (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply,
      Subtype.image_preimage_coe, normalizedIntervalMeasure, Measure.smul_apply,
      Measure.restrict_apply (isClosed_Icc.measurableSet.inter hV.measurableSet)]
    simp only [smul_eq_mul]
    rw [show Set.Icc (-1 : ℝ) 1 ∩ V = V ∩ Set.Icc (-1 : ℝ) 1 by ac_rfl]
    apply mul_ne_zero (by norm_num)
    simpa only [inter_assoc, inter_self] using hvolume

end

end MMNNTrain
