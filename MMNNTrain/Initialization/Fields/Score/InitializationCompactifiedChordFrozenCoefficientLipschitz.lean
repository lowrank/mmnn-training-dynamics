import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedChordNormalProjectionNetLower
import MMNNTrain.Initialization.Fields.FrozenResidual.InitializationFrozenResidualSectionL2MultiplierDifference
import MMNNTrain.Initialization.Fields.FrozenResidual.InitializationFrozenWeightedCosineCovarianceChernoffEnergy

/-!
# Frozen coefficient field on the compactified chord chart

The coefficient vector has a chart Lipschitz bound controlled by the
unmultiplied frozen-residual `L²` norm and the maximum output amplitude.
This is the eventwise modulus used by the normal-projection net route.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- A frozen coefficient vector is Lipschitz on the compactified chart under
unit inner-frequency support and an output-amplitude cap. -/
theorem norm_sub_frozenHiddenTaylorCoefficient_compactifiedChord_le
    {n r M : ℕ} (hn : 0 < n) (e : OuterWeightMatrixEnvironment n r)
    (A : Fin n → Fin r → ℝ) {target : ℝ → ℝ} (htarget : Continuous target)
    (hfrequency : ∀ j,
      |(fixedParametersOfUniformFixedBlock (r := r)
        (uniformFixedBlockFromOuterWeightMatrixEnvironment n r e)).innerFrequency j| ≤ 1)
    {B : ℝ} (hB : 0 ≤ B)
    (hamp : ∀ k : Fin n, |outerWeightMatrixEnvironmentOutputAmplitude n r e k| ≤ B)
    (x y x' y' : ℝ) :
    ‖(fun k ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A target
        (outerWeightMatrixEnvironmentCompactifiedChordSection n r x y e) k) -
      (fun k ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A target
        (outerWeightMatrixEnvironmentCompactifiedChordSection n r x' y' e) k)‖ ≤
      (B * ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2 n r M e A
        target (fun _ ↦ 1) htarget continuous_const‖) * (|x - x'| + |y - y'|) := by
  let v := outerWeightMatrixEnvironmentCompactifiedChordSection n r x y e
  let w := outerWeightMatrixEnvironmentCompactifiedChordSection n r x' y' e
  let hv := continuous_outerWeightMatrixEnvironmentCompactifiedChordSection n r x y e
  let hw := continuous_outerWeightMatrixEnvironmentCompactifiedChordSection n r x' y' e
  let fv := outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2
    n r M e A target v htarget hv
  let fw := outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2
    n r M e A target w htarget hw
  let R := ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2 n r M e A
    target (fun _ ↦ 1) htarget continuous_const‖
  let delta := |x - x'| + |y - y'|
  have hsection : ‖fv - fw‖ ≤ delta * R := by
    exact norm_sub_frozenResidualCompactifiedChordSectionL2_le hn e A target htarget
      hfrequency x y x' y'
  have hrow (k : Fin n) :
      ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorWeightedCosineFeatureL2
        n r M e A k‖ ≤ B := by
    unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorWeightedCosineFeatureL2
    rw [norm_smul, Real.norm_eq_abs]
    calc
      |outerWeightMatrixEnvironmentOutputAmplitude n r e k| *
          ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A k‖ ≤
          |outerWeightMatrixEnvironmentOutputAmplitude n r e k| * 1 :=
        mul_le_mul_of_nonneg_left
          (frozenCosineFeatureL2_norm_le_one n r M e A k) (abs_nonneg _)
      _ = |outerWeightMatrixEnvironmentOutputAmplitude n r e k| := by ring
      _ ≤ B := hamp k
  apply (pi_norm_le_iff_of_nonneg (by positivity :
    0 ≤ (B * R) * delta)).mpr
  intro k
  change |outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A target v k -
      outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A target w k| ≤
    (B * R) * delta
  rw [← inner_outerWeightMatrixEnvironmentFrozenHiddenTaylorWeightedCosineFeatureL2_eq_coefficient
    n r M e A target v htarget hv k,
    ← inner_outerWeightMatrixEnvironmentFrozenHiddenTaylorWeightedCosineFeatureL2_eq_coefficient
      n r M e A target w htarget hw k,
    ← inner_sub_right]
  calc
    |inner ℝ (outerWeightMatrixEnvironmentFrozenHiddenTaylorWeightedCosineFeatureL2
        n r M e A k) (fv - fw)| ≤
        ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorWeightedCosineFeatureL2
          n r M e A k‖ * ‖fv - fw‖ := abs_real_inner_le_norm _ _
    _ ≤ B * ‖fv - fw‖ :=
      mul_le_mul_of_nonneg_right (hrow k) (norm_nonneg _)
    _ ≤ B * (delta * R) := mul_le_mul_of_nonneg_left hsection hB
    _ = (B * R) * delta := by ring

/-- The concrete normal-score grid transfer uses only caps on output amplitudes,
the unmultiplied residual norm, and the observed normal row weights. -/
theorem frozenHiddenTaylorNormalScore_compactifiedChord_uniformLower_of_caps
    {n r M : ℕ} (hn : 0 < n) (e : OuterWeightMatrixEnvironment n r)
    (A Nmat : Fin n → Fin r → ℝ) {target : ℝ → ℝ}
    (htarget : Continuous target) (u : Fin r → ℝ)
    (hfrequency : ∀ j,
      |(fixedParametersOfUniformFixedBlock (r := r)
        (uniformFixedBlockFromOuterWeightMatrixEnvironment n r e)).innerFrequency j| ≤ 1)
    {B R U lower margin : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hamp : ∀ k : Fin n, |outerWeightMatrixEnvironmentOutputAmplitude n r e k| ≤ B)
    (hresidual : ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2 n r M
      e A target (fun _ ↦ 1) htarget continuous_const‖ ≤ R)
    (hrow : (∑ k, |∑ i, u i * Nmat k i|) ≤ U)
    {N : ℕ} (hN : 0 < N)
    (hgrid : ∀ i : {q : ℝ × ℝ // q ∈ compactifiedChordEndpointGrid N},
      lower ≤ ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorNormalScore n r M e A Nmat
        target (outerWeightMatrixEnvironmentCompactifiedChordSection n r
          (compactifiedChordEndpointGridPoint hN i).1.1
          (compactifiedChordEndpointGridPoint hN i).1.2 e) u‖)
    (hmesh : U * (B * R) * (4 / (N : ℝ)) ≤ lower - margin) :
    ∀ p : CompactifiedChordEndpoint, margin ≤
      ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorNormalScore n r M e A Nmat target
        (outerWeightMatrixEnvironmentCompactifiedChordSection n r p.1.1 p.1.2 e) u‖ := by
  have hU : 0 ≤ U := (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans hrow
  have hLip : ∀ p q : CompactifiedChordEndpoint,
      ‖(fun k ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A
          target (outerWeightMatrixEnvironmentCompactifiedChordSection n r p.1.1 p.1.2 e) k) -
        (fun k ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A
          target (outerWeightMatrixEnvironmentCompactifiedChordSection n r q.1.1 q.1.2 e) k)‖ ≤
        (B * R) * (|p.1.1 - q.1.1| + |p.1.2 - q.1.2|) := by
    intro p q
    calc
      _ ≤ (B * ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2 n r M
          e A target (fun _ ↦ 1) htarget continuous_const‖) *
          (|p.1.1 - q.1.1| + |p.1.2 - q.1.2|) :=
        norm_sub_frozenHiddenTaylorCoefficient_compactifiedChord_le hn e A htarget
          hfrequency hB hamp p.1.1 p.1.2 q.1.1 q.1.2
      _ ≤ (B * R) * (|p.1.1 - q.1.1| + |p.1.2 - q.1.2|) := by
        apply mul_le_mul_of_nonneg_right _ (add_nonneg (abs_nonneg _) (abs_nonneg _))
        exact mul_le_mul_of_nonneg_left hresidual hB
  exact frozenHiddenTaylorNormalScore_compactifiedChord_uniformLower_of_grid
    n r M e A Nmat htarget u hN (mul_nonneg hB hR) hU hLip
    ((frozenNormalCoefficientResponseMap_opNorm_le n r Nmat u).trans hrow)
    hgrid hmesh

/-- The same cap-and-net argument applies to a finite family of independent
normal-response coordinates, in particular the five-coordinate small-ball field. -/
theorem frozenHiddenTaylorNormalFamily_compactifiedChord_uniformLower_of_caps
    {n r M q : ℕ} (hn : 0 < n) (e : OuterWeightMatrixEnvironment n r)
    (A Nmat : Fin n → Fin r → ℝ) {target : ℝ → ℝ}
    (htarget : Continuous target) (u : Fin q → Fin r → ℝ)
    (hfrequency : ∀ j,
      |(fixedParametersOfUniformFixedBlock (r := r)
        (uniformFixedBlockFromOuterWeightMatrixEnvironment n r e)).innerFrequency j| ≤ 1)
    {B R U lower margin : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R) (hU : 0 ≤ U)
    (hamp : ∀ k : Fin n, |outerWeightMatrixEnvironmentOutputAmplitude n r e k| ≤ B)
    (hresidual : ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2 n r M
      e A target (fun _ ↦ 1) htarget continuous_const‖ ≤ R)
    (hrow : ∀ j : Fin q, (∑ k, |∑ i, u j i * Nmat k i|) ≤ U)
    {N : ℕ} (hN : 0 < N)
    (hgrid : ∀ i : {p : ℝ × ℝ // p ∈ compactifiedChordEndpointGrid N},
      lower ≤ ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalFamily
        n r M q target
        (fun _ ↦ outerWeightMatrixEnvironmentCompactifiedChordSection n r
          (compactifiedChordEndpointGridPoint hN i).1.1
          (compactifiedChordEndpointGridPoint hN i).1.2 e) u ((e, A), Nmat)‖)
    (hmesh : U * (B * R) * (4 / (N : ℝ)) ≤ lower - margin) :
    ∀ p : CompactifiedChordEndpoint, margin ≤
      ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalFamily
        n r M q target
        (fun _ ↦ outerWeightMatrixEnvironmentCompactifiedChordSection n r p.1.1 p.1.2 e)
        u ((e, A), Nmat)‖ := by
  let coeff : CompactifiedChordEndpoint → (Fin n → ℝ) := fun p k ↦
    outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A target
      (outerWeightMatrixEnvironmentCompactifiedChordSection n r p.1.1 p.1.2 e) k
  let T := frozenNormalCoefficientFamilyResponseMap n r q Nmat u
  have hLip : ∀ p s : CompactifiedChordEndpoint,
      ‖coeff p - coeff s‖ ≤
        (B * R) * (|p.1.1 - s.1.1| + |p.1.2 - s.1.2|) := by
    intro p s
    calc
      _ ≤ (B * ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2 n r M
          e A target (fun _ ↦ 1) htarget continuous_const‖) *
          (|p.1.1 - s.1.1| + |p.1.2 - s.1.2|) :=
        norm_sub_frozenHiddenTaylorCoefficient_compactifiedChord_le hn e A htarget
          hfrequency hB hamp p.1.1 p.1.2 s.1.1 s.1.2
      _ ≤ (B * R) * (|p.1.1 - s.1.1| + |p.1.2 - s.1.2|) := by
        apply mul_le_mul_of_nonneg_right _ (add_nonneg (abs_nonneg _) (abs_nonneg _))
        exact mul_le_mul_of_nonneg_left hresidual hB
  have hgrid' : ∀ i : {p : ℝ × ℝ // p ∈ compactifiedChordEndpointGrid N},
      lower ≤ ‖T (coeff (compactifiedChordEndpointGridPoint hN i))‖ := by
    intro i
    rw [← frozenHiddenTaylorParametricNormalFamily_eq_coefficientResponseMap]
    exact hgrid i
  have hresult := compactifiedChord_normalProjection_uniformLower_of_grid hN coeff T
    (mul_nonneg hB hR) hU hLip
    (frozenNormalCoefficientFamilyResponseMap_opNorm_le n r q Nmat u hU hrow)
    hgrid' hmesh
  intro p
  rw [frozenHiddenTaylorParametricNormalFamily_eq_coefficientResponseMap]
  exact hresult p

#print axioms norm_sub_frozenHiddenTaylorCoefficient_compactifiedChord_le
#print axioms frozenHiddenTaylorNormalScore_compactifiedChord_uniformLower_of_caps
#print axioms frozenHiddenTaylorNormalFamily_compactifiedChord_uniformLower_of_caps

end

end MMNNTrain
