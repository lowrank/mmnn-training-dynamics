import MMNNTrain.OuterFeatureL2

/-!
Finite `L²` synthesis from the MMNN outer features.  The sole result here is
the almost-everywhere pointwise expansion of that finite linear combination.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- Synthesis of a finite outer-feature coefficient vector in the normalized
source `L²` space. -/
def outerFeatureSynthesis {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) (a : Fin n → ℝ) :
    Lp ℝ 2 normalizedIntervalMeasure :=
  ∑ k, a k • outerFeatureL2 fixed parameters k

/-- The finite outer-feature synthesis agrees almost everywhere with its
pointwise linear combination. -/
theorem outerFeatureSynthesis_coeFn_ae {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) (a : Fin n → ℝ) :
    outerFeatureSynthesis fixed parameters a =ᵐ[normalizedIntervalMeasure]
      fun x => ∑ k, a k * outerFeature fixed parameters k x := by
  unfold outerFeatureSynthesis
  refine (Lp.coeFn_fun_finsetSum Finset.univ _).trans ?_
  have hterms : ∀ᵐ x ∂normalizedIntervalMeasure, ∀ k : Fin n,
      (a k • outerFeatureL2 fixed parameters k) x =
        a k * outerFeature fixed parameters k x := by
    rw [ae_all_iff]
    intro k
    change (↑(a k • outerFeatureL2 fixed parameters k) : ℝ → ℝ) =ᵐ[normalizedIntervalMeasure]
      fun x => a k * outerFeature fixed parameters k x
    simpa only [Pi.smul_def, smul_eq_mul] using
      (Lp.coeFn_smul (a k) (outerFeatureL2 fixed parameters k)).trans
        ((outerFeatureL2_coeFn_ae fixed parameters k).const_smul (a k))
  filter_upwards [hterms] with x hx
  exact Finset.sum_congr rfl fun k _ => hx k

end

end MMNNTrain
