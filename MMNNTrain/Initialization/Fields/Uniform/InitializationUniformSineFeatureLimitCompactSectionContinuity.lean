import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureLimitCompactifiedJoint
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureSeriesControl
import Mathlib.Topology.CompactOpen

/-!
Continuity of the limiting point and compactified-chord families as compact continuous maps.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- The limiting point sections vary continuously in the compact-open (equivalently here,
uniform) topology. -/
theorem continuous_uniformSineFeatureLimitPointCompactSection :
    Continuous uniformSineFeatureLimitPointCompactSection := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ℝ × Set.Icc (-1 : ℝ) 1 ↦
    uniformSineFeatureInner p.1 p.2)
  rw [show (fun p : ℝ × Set.Icc (-1 : ℝ) 1 ↦
      uniformSineFeatureInner p.1 p.2) =
      fun p ↦ (1 / 2 : ℝ) * Real.sinc (p.1 - p.2) -
        (Real.sin 2 / 4) * Real.sinc (p.1 + p.2) by
    funext p
    exact uniformSineFeatureInner_eq_sinc p.1 p.2]
  fun_prop

/-- The full limiting compactified chord family varies continuously across the diagonal as a
family of compact continuous functions. -/
theorem continuous_uniformSineFeatureLimitCompactifiedChordCompactSection :
    Continuous (fun xy : ℝ × ℝ ↦
      uniformSineFeatureLimitCompactifiedChordCompactSection xy.1 xy.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have htriple : Continuous (fun p : (ℝ × ℝ) × Set.Icc (-1 : ℝ) 1 ↦
      (p.1.1, p.1.2, (p.2 : ℝ))) :=
    (continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
  have hjoint := continuous_uniformSineFeatureLimitCompactifiedChordSection_joint.comp htriple
  rw [show Function.uncurry (fun xy : ℝ × ℝ ↦
      fun z : Set.Icc (-1 : ℝ) 1 ↦
        uniformSineFeatureLimitCompactifiedChordCompactSection xy.1 xy.2 z) =
      fun p ↦ uniformSineFeatureLimitCompactifiedChordSection p.1.1 p.1.2 p.2 by
    funext p
    exact uniformSineFeatureLimitCompactifiedChordCompactSection_apply p.1.1 p.1.2 p.2]
  exact hjoint

end

end MMNNTrain
