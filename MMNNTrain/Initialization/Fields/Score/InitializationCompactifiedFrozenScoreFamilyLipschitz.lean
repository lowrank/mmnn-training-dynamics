import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedChordFrozenCoefficientLipschitz
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorParametricScoreFamily

/-!
# Full frozen-score family modulus on the compactified chart

The full frozen score, including its tangential response, is a fixed linear
map of the exposed coefficient vector along the endpoint chart.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The full frozen candidate family at one endpoint uses the same fixed
normal-response operator, with the entire outer matrix as its row argument. -/
theorem frozenHiddenTaylorScoreFamily_compactified_eq_coefficientResponseMap
    (n r M q : ℕ) (e : OuterWeightMatrixEnvironment n r)
    (A : Fin n → Fin r → ℝ) {target : ℝ → ℝ} (htarget : Continuous target)
    (u : Fin q → Fin r → ℝ) (p : CompactifiedChordEndpoint) :
    (fun j ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorScore n r M e A target
      (outerWeightMatrixEnvironmentCompactifiedChordSection n r p.1.1 p.1.2 e) (u j)) =
    frozenNormalCoefficientFamilyResponseMap n r q A u
      (outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A target
        (outerWeightMatrixEnvironmentCompactifiedChordSection n r p.1.1 p.1.2 e)) := by
  funext j
  change outerWeightMatrixEnvironmentFrozenHiddenTaylorNormalScore n r M e A A target
      (outerWeightMatrixEnvironmentCompactifiedChordSection n r p.1.1 p.1.2 e) (u j) =
    frozenNormalCoefficientResponseMap n r A (u j)
      (outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A target
        (outerWeightMatrixEnvironmentCompactifiedChordSection n r p.1.1 p.1.2 e))
  exact frozenHiddenTaylorNormalScore_eq_coefficientResponseMap n r M e A A htarget
    (continuous_outerWeightMatrixEnvironmentCompactifiedChordSection n r p.1.1 p.1.2 e) (u j)

/-- Unit frequency support and the three finite caps give the full frozen
five-score field a chart Lipschitz constant `U * B * R`. -/
theorem norm_sub_frozenHiddenTaylorScoreFamily_compactifiedChord_le
    {n r M q : ℕ} (hn : 0 < n) (e : OuterWeightMatrixEnvironment n r)
    (A : Fin n → Fin r → ℝ) {target : ℝ → ℝ} (htarget : Continuous target)
    (u : Fin q → Fin r → ℝ)
    (hfrequency : ∀ j,
      |(fixedParametersOfUniformFixedBlock (r := r)
        (uniformFixedBlockFromOuterWeightMatrixEnvironment n r e)).innerFrequency j| ≤ 1)
    {B R U : ℝ} (hB : 0 ≤ B) (hU : 0 ≤ U)
    (hamp : ∀ k : Fin n, |outerWeightMatrixEnvironmentOutputAmplitude n r e k| ≤ B)
    (hresidual : ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2 n r M
      e A target (fun _ ↦ 1) htarget continuous_const‖ ≤ R)
    (hrow : ∀ j : Fin q, (∑ k, |∑ i, u j i * A k i|) ≤ U)
    (p s : CompactifiedChordEndpoint) :
    ‖(fun j ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorScore n r M e A target
        (outerWeightMatrixEnvironmentCompactifiedChordSection n r p.1.1 p.1.2 e) (u j)) -
      (fun j ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorScore n r M e A target
        (outerWeightMatrixEnvironmentCompactifiedChordSection n r s.1.1 s.1.2 e) (u j))‖ ≤
      (U * (B * R)) * (|p.1.1 - s.1.1| + |p.1.2 - s.1.2|) := by
  let T := frozenNormalCoefficientFamilyResponseMap n r q A u
  let coeff : CompactifiedChordEndpoint → (Fin n → ℝ) := fun p k ↦
    outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A target
      (outerWeightMatrixEnvironmentCompactifiedChordSection n r p.1.1 p.1.2 e) k
  have hp : (fun j ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorScore n r M e A target
      (outerWeightMatrixEnvironmentCompactifiedChordSection n r p.1.1 p.1.2 e) (u j)) =
      T (coeff p) :=
    frozenHiddenTaylorScoreFamily_compactified_eq_coefficientResponseMap
      n r M q e A htarget u p
  have hs : (fun j ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorScore n r M e A target
      (outerWeightMatrixEnvironmentCompactifiedChordSection n r s.1.1 s.1.2 e) (u j)) =
      T (coeff s) :=
    frozenHiddenTaylorScoreFamily_compactified_eq_coefficientResponseMap
      n r M q e A htarget u s
  rw [hp, hs, ← map_sub]
  calc
    ‖T (coeff p - coeff s)‖ ≤ ‖T‖ * ‖coeff p - coeff s‖ := T.le_opNorm _
    _ ≤ U * ‖coeff p - coeff s‖ := by
      exact mul_le_mul_of_nonneg_right
        (frozenNormalCoefficientFamilyResponseMap_opNorm_le n r q A u hU hrow)
        (norm_nonneg _)
    _ ≤ U * ((B * ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2 n r M
          e A target (fun _ ↦ 1) htarget continuous_const‖) *
          (|p.1.1 - s.1.1| + |p.1.2 - s.1.2|)) := by
      apply mul_le_mul_of_nonneg_left _ hU
      exact norm_sub_frozenHiddenTaylorCoefficient_compactifiedChord_le hn e A htarget
        hfrequency hB hamp p.1.1 p.1.2 s.1.1 s.1.2
    _ ≤ U * ((B * R) * (|p.1.1 - s.1.1| + |p.1.2 - s.1.2|)) := by
      apply mul_le_mul_of_nonneg_left _ hU
      apply mul_le_mul_of_nonneg_right _ (add_nonneg (abs_nonneg _) (abs_nonneg _))
      exact mul_le_mul_of_nonneg_left hresidual hB
    _ = (U * (B * R)) * (|p.1.1 - s.1.1| + |p.1.2 - s.1.2|) := by ring

#print axioms norm_sub_frozenHiddenTaylorScoreFamily_compactifiedChord_le

end

end MMNNTrain
