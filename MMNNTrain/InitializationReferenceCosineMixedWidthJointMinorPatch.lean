import MMNNTrain.InitializationReferenceCosineMixedWidthWitness
import MMNNTrain.InitializationFrozenHiddenTaylorConditionalReferenceCosineFiveRowMinorJointMargin

/-!
Joint local stability of the padded mixed reference-cosine witness.

The explicit mixed witness is already known to have a positive literal
five-row Gram determinant at the chord endpoint `(1, -1)`.  Joint continuity
upgrades that pointwise certificate to one positive determinant floor on an
open neighbourhood in the environment and endpoint variables.  This is a
genuine local chart margin; covering the whole point/chord chart by such
source-specific witnesses remains a separate analytic step.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- At every width at least five and every positive hidden rank, the explicit
padded mixed witness has a uniform positive selected-minor floor on one joint
open environment/chord patch. -/
theorem exists_mixedReferenceCosineFiveWidth_joint_open_minor_patch (m s : ℕ) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ epsilon < Real.pi / 4 ∧
      epsilon + Real.pi / 4 < 1 ∧
      ∃ delta > 0,
        ∃ U : Set (NonAmplitudeEnvironment (5 + m) (1 + s) × (ℝ × ℝ)),
          IsOpen U ∧
          (nonAmplitudeEnvironmentTuple (5 + m) (1 + s)
              (mixedReferenceCosineFiveWidthWitnessSample m s epsilon), (1, -1)) ∈ U ∧
          ∀ exy ∈ U,
            delta ≤
              (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
                (n := 5 + m) (r := 1 + s) (M := 1) exy.1
                (nonAmplitudeEnvironmentCompactifiedChordSection
                  (5 + m) (1 + s) exy.2.1 exy.2.2 exy.1)
                (continuous_nonAmplitudeEnvironmentCompactifiedChordSection
                  (5 + m) (1 + s) exy.2.1 exy.2.2 exy.1)
                (Fin.castAdd m)).det := by
  obtain ⟨epsilon, hepsilon, hepsilonSmall, hepsilonPhase, hdet⟩ :=
    exists_mixedReferenceCosineFiveWidthWitness_positive_literal_minor m s
  let p : NonAmplitudeEnvironment (5 + m) (1 + s) × (ℝ × ℝ) :=
    (nonAmplitudeEnvironmentTuple (5 + m) (1 + s)
      (mixedReferenceCosineFiveWidthWitnessSample m s epsilon), (1, -1))
  let D : NonAmplitudeEnvironment (5 + m) (1 + s) × (ℝ × ℝ) → ℝ :=
    fun exy ↦
      (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
        (n := 5 + m) (r := 1 + s) (M := 1) exy.1
        (nonAmplitudeEnvironmentCompactifiedChordSection
          (5 + m) (1 + s) exy.2.1 exy.2.2 exy.1)
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection
          (5 + m) (1 + s) exy.2.1 exy.2.2 exy.1)
        (Fin.castAdd m)).det
  let delta := D p / 2
  let U := {exy | delta < D exy}
  have hDcontinuous : Continuous D := by
    simpa only [D] using
      continuous_frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram_det_joint
        (n := 5 + m) (r := 1 + s) (M := 1) (Fin.castAdd m)
  have hDp : 0 < D p := by
    simpa only [D, p] using hdet
  refine ⟨epsilon, hepsilon, hepsilonSmall, hepsilonPhase, delta, ?_, U, ?_, ?_, ?_⟩
  · simpa only [delta] using half_pos hDp
  · exact isOpen_lt continuous_const hDcontinuous
  · change delta < D p
    simpa only [delta] using half_lt_self hDp
  · intro exy hexy
    exact hexy.le

end

end MMNNTrain
