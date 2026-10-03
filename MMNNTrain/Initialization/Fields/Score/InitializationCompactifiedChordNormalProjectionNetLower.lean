import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryCompactifiedFiniteNet
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorParametricNormalAction
import MMNNTrain.Initialization.Fields.Score.InitializationEnvironmentDependentCompactifiedChordSection
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorParametricNormalFamily

/-!
# Uniform normal-projection lower bound from a compactified endpoint net

This deterministic transfer is the geometric step in the manuscript's
order-of-exposure argument. The coefficient field is first controlled over
the endpoint chart; independent normal rows are then checked on a finite
net. An operator bound interpolates those checks to every endpoint.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- A finite lower bound for a normal projection extends to the whole
compactified chord square when the coefficient field and normal map have
controlled Lipschitz/operator norms. -/
theorem compactifiedChord_normalProjection_uniformLower_of_grid
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {N : ℕ} (hN : 0 < N) (v : CompactifiedChordEndpoint → E)
    (T : E →L[ℝ] F) {L U lower margin : ℝ}
    (hL : 0 ≤ L) (hU : 0 ≤ U)
    (hLip : ∀ p q : CompactifiedChordEndpoint,
      ‖v p - v q‖ ≤ L * (|p.1.1 - q.1.1| + |p.1.2 - q.1.2|))
    (hop : ‖T‖ ≤ U)
    (hgrid : ∀ i : {q : ℝ × ℝ // q ∈ compactifiedChordEndpointGrid N},
      lower ≤ ‖T (v (compactifiedChordEndpointGridPoint hN i))‖)
    (hmesh : U * L * (4 / (N : ℝ)) ≤ lower - margin) :
    ∀ p : CompactifiedChordEndpoint, margin ≤ ‖T (v p)‖ := by
  intro p
  rcases compactifiedChordEndpointGrid_covers hN p.1.1 p.2.1 p.1.2 p.2.2 with
    ⟨q, hq, _hq₁, _hq₂, hqbound⟩
  let i : {q : ℝ × ℝ // q ∈ compactifiedChordEndpointGrid N} := ⟨q, hq⟩
  have hdist : |p.1.1 - (compactifiedChordEndpointGridPoint hN i).1.1| +
      |p.1.2 - (compactifiedChordEndpointGridPoint hN i).1.2| ≤ 4 / (N : ℝ) := by
    simpa only [compactifiedChordEndpointGridPoint, i] using hqbound
  have hfield : ‖v (compactifiedChordEndpointGridPoint hN i) - v p‖ ≤
      L * (4 / (N : ℝ)) := by
    calc
      _ ≤ L * (|(compactifiedChordEndpointGridPoint hN i).1.1 - p.1.1| +
          |(compactifiedChordEndpointGridPoint hN i).1.2 - p.1.2|) := hLip _ p
      _ = L * (|p.1.1 - (compactifiedChordEndpointGridPoint hN i).1.1| +
          |p.1.2 - (compactifiedChordEndpointGridPoint hN i).1.2|) := by
        rw [abs_sub_comm (compactifiedChordEndpointGridPoint hN i).1.1,
          abs_sub_comm (compactifiedChordEndpointGridPoint hN i).1.2]
      _ ≤ L * (4 / (N : ℝ)) := mul_le_mul_of_nonneg_left hdist hL
  have hprojection : ‖T (v (compactifiedChordEndpointGridPoint hN i)) - T (v p)‖ ≤
      U * L * (4 / (N : ℝ)) := by
    rw [← map_sub]
    calc
      ‖T (v (compactifiedChordEndpointGridPoint hN i) - v p)‖ ≤
          ‖T‖ * ‖v (compactifiedChordEndpointGridPoint hN i) - v p‖ :=
        T.le_opNorm _
      _ ≤ U * ‖v (compactifiedChordEndpointGridPoint hN i) - v p‖ :=
        mul_le_mul_of_nonneg_right hop (norm_nonneg _)
      _ ≤ U * (L * (4 / (N : ℝ))) := mul_le_mul_of_nonneg_left hfield hU
      _ = U * L * (4 / (N : ℝ)) := by ring
  have htriangle : ‖T (v (compactifiedChordEndpointGridPoint hN i))‖ ≤
      ‖T (v p)‖ +
        ‖T (v (compactifiedChordEndpointGridPoint hN i)) - T (v p)‖ := by
    simpa only [norm_sub_rev] using
      (norm_le_insert (T (v p)) (T (v (compactifiedChordEndpointGridPoint hN i))))
  linarith [hgrid i]

/-- For fixed normal rows and a fixed output covector, the frozen normal
response is a continuous linear functional of its exposed coefficient vector. -/
def frozenNormalCoefficientResponseMap (n r : ℕ) (N : Fin n → Fin r → ℝ)
    (u : Fin r → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ := by
  let L : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun d ↦ ∑ k, d k * ∑ i, u i * N k i
      map_add' := by
        intro d e
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro a d
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        calc
          (∑ k, a * d k * ∑ i, u i * N k i) =
              ∑ k, a * (d k * ∑ i, u i * N k i) := by
                congr 1
                ext k
                ring
          _ = a * ∑ k, d k * ∑ i, u i * N k i := by rw [Finset.mul_sum] }
  exact ContinuousLinearMap.mk L L.continuous_of_finiteDimensional

/-- The named finite normal response is the coefficient linear functional
evaluated on the exposed coefficient vector. -/
theorem frozenNormalCoefficientResponseMap_apply (n r : ℕ)
    (N : Fin n → Fin r → ℝ) (u : Fin r → ℝ) (d : Fin n → ℝ) :
    frozenNormalCoefficientResponseMap n r N u d =
      outerWeightMatrixNormalResponseAction n r 1 (fun _ ↦ d) (fun _ ↦ u) N 0 := by
  rw [outerWeightMatrixNormalResponseAction_apply]
  unfold frozenNormalCoefficientResponseMap
  change (∑ k, d k * ∑ i, u i * N k i) = ∑ k, ∑ i, d k * u i * N k i
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- An explicit row-weight cap for the fixed normal functional. -/
theorem frozenNormalCoefficientResponseMap_opNorm_le (n r : ℕ)
    (N : Fin n → Fin r → ℝ) (u : Fin r → ℝ) :
    ‖frozenNormalCoefficientResponseMap n r N u‖ ≤
      ∑ k, |∑ i, u i * N k i| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  intro d
  change ‖∑ k, d k * ∑ i, u i * N k i‖ ≤
    (∑ k, |∑ i, u i * N k i|) * ‖d‖
  calc
    ‖∑ k, d k * ∑ i, u i * N k i‖ ≤
        ∑ k, ‖d k * ∑ i, u i * N k i‖ := norm_sum_le _ _
    _ = ∑ k, |d k| * |∑ i, u i * N k i| := by
      simp only [norm_mul, Real.norm_eq_abs]
    _ ≤ ∑ k, ‖d‖ * |∑ i, u i * N k i| := by
      apply Finset.sum_le_sum
      intro k _
      exact mul_le_mul_of_nonneg_right (norm_le_pi_norm d k) (abs_nonneg _)
    _ = (∑ k, |∑ i, u i * N k i|) * ‖d‖ := by
      rw [← Finset.mul_sum]
      ring

/-- A fixed normal matrix acts on one exposed coefficient vector in any
finite family of output directions. -/
def frozenNormalCoefficientFamilyResponseMap (n r q : ℕ)
    (N : Fin n → Fin r → ℝ) (u : Fin q → Fin r → ℝ) :
    (Fin n → ℝ) →L[ℝ] (Fin q → ℝ) :=
  ContinuousLinearMap.pi (fun j ↦ frozenNormalCoefficientResponseMap n r N (u j))

/-- Coordinate identification with the existing finite normal action. -/
theorem frozenNormalCoefficientFamilyResponseMap_apply (n r q : ℕ)
    (N : Fin n → Fin r → ℝ) (u : Fin q → Fin r → ℝ) (d : Fin n → ℝ)
    (j : Fin q) :
    frozenNormalCoefficientFamilyResponseMap n r q N u d j =
      outerWeightMatrixNormalResponseAction n r q (fun _ ↦ d) u N j := by
  rw [frozenNormalCoefficientFamilyResponseMap, ContinuousLinearMap.pi_apply]
  rw [frozenNormalCoefficientResponseMap_apply, outerWeightMatrixNormalResponseAction_apply,
    outerWeightMatrixNormalResponseAction_apply]

/-- A common bound on the row-weight sums controls the family operator norm. -/
theorem frozenNormalCoefficientFamilyResponseMap_opNorm_le (n r q : ℕ)
    (N : Fin n → Fin r → ℝ) (u : Fin q → Fin r → ℝ) {U : ℝ}
    (hU : 0 ≤ U) (hrow : ∀ j : Fin q, (∑ k, |∑ i, u j i * N k i|) ≤ U) :
    ‖frozenNormalCoefficientFamilyResponseMap n r q N u‖ ≤ U := by
  exact ContinuousLinearMap.norm_pi_le_of_le
    (fun j ↦ (frozenNormalCoefficientResponseMap_opNorm_le n r N (u j)).trans (hrow j)) hU

/-- The existing frozen normal family is one fixed operator applied to its
shared exposed coefficient vector when every coordinate uses one section. -/
theorem frozenHiddenTaylorParametricNormalFamily_eq_coefficientResponseMap
    (n r M q : ℕ) (e : OuterWeightMatrixEnvironment n r)
    (A N : Fin n → Fin r → ℝ) (target v : ℝ → ℝ)
    (u : Fin q → Fin r → ℝ) :
    outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalFamily
        n r M q target (fun _ ↦ v) u ((e, A), N) =
      frozenNormalCoefficientFamilyResponseMap n r q N u
        (outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A target v) := by
  funext j
  rw [frozenNormalCoefficientFamilyResponseMap_apply]
  rfl

/-- The frozen hidden-Taylor normal score is the same fixed linear map,
applied to its exposed endpoint-dependent coefficient vector. -/
theorem frozenHiddenTaylorNormalScore_eq_coefficientResponseMap
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r)
    (A N : Fin n → Fin r → ℝ) {target v : ℝ → ℝ}
    (htarget : Continuous target) (hv : Continuous v) (u : Fin r → ℝ) :
    outerWeightMatrixEnvironmentFrozenHiddenTaylorNormalScore n r M e A N target v u =
      frozenNormalCoefficientResponseMap n r N u
        (outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A target v) := by
  rw [outerWeightMatrixEnvironmentFrozenHiddenTaylorNormalScore_eq_action_apply_of_continuous
    n r M e A N htarget hv u]
  exact (frozenNormalCoefficientResponseMap_apply n r N u _).symm

/-- A fixed normal matrix has a uniform frozen-score lower bound once its
coefficient field is Lipschitz and its finite-grid responses are separated. -/
theorem frozenHiddenTaylorNormalScore_compactifiedChord_uniformLower_of_grid
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r)
    (A Nmat : Fin n → Fin r → ℝ) {target : ℝ → ℝ}
    (htarget : Continuous target) (u : Fin r → ℝ)
    {N : ℕ} (hN : 0 < N) {L U lower margin : ℝ}
    (hL : 0 ≤ L) (hU : 0 ≤ U)
    (hLip : ∀ p q : CompactifiedChordEndpoint,
      ‖(fun k ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A
          target (outerWeightMatrixEnvironmentCompactifiedChordSection n r p.1.1 p.1.2 e) k) -
        (fun k ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A
          target (outerWeightMatrixEnvironmentCompactifiedChordSection n r q.1.1 q.1.2 e) k)‖ ≤
        L * (|p.1.1 - q.1.1| + |p.1.2 - q.1.2|))
    (hop : ‖frozenNormalCoefficientResponseMap n r Nmat u‖ ≤ U)
    (hgrid : ∀ i : {q : ℝ × ℝ // q ∈ compactifiedChordEndpointGrid N},
      lower ≤ ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorNormalScore n r M e A Nmat
        target (outerWeightMatrixEnvironmentCompactifiedChordSection n r
          (compactifiedChordEndpointGridPoint hN i).1.1
          (compactifiedChordEndpointGridPoint hN i).1.2 e) u‖)
    (hmesh : U * L * (4 / (N : ℝ)) ≤ lower - margin) :
    ∀ p : CompactifiedChordEndpoint, margin ≤
      ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorNormalScore n r M e A Nmat target
        (outerWeightMatrixEnvironmentCompactifiedChordSection n r p.1.1 p.1.2 e) u‖ := by
  let coeff : CompactifiedChordEndpoint → (Fin n → ℝ) := fun p k ↦
    outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A target
      (outerWeightMatrixEnvironmentCompactifiedChordSection n r p.1.1 p.1.2 e) k
  let T := frozenNormalCoefficientResponseMap n r Nmat u
  have hgrid' : ∀ i : {q : ℝ × ℝ // q ∈ compactifiedChordEndpointGrid N},
      lower ≤ ‖T (coeff (compactifiedChordEndpointGridPoint hN i))‖ := by
    intro i
    rw [← frozenHiddenTaylorNormalScore_eq_coefficientResponseMap n r M e A Nmat
      htarget (continuous_outerWeightMatrixEnvironmentCompactifiedChordSection n r
        (compactifiedChordEndpointGridPoint hN i).1.1
        (compactifiedChordEndpointGridPoint hN i).1.2 e) u]
    exact hgrid i
  have hresult := compactifiedChord_normalProjection_uniformLower_of_grid hN coeff T
    hL hU hLip hop hgrid' hmesh
  intro p
  rw [frozenHiddenTaylorNormalScore_eq_coefficientResponseMap n r M e A Nmat
    htarget (continuous_outerWeightMatrixEnvironmentCompactifiedChordSection n r
      p.1.1 p.1.2 e) u]
  exact hresult p

#print axioms compactifiedChord_normalProjection_uniformLower_of_grid
#print axioms frozenHiddenTaylorNormalScore_eq_coefficientResponseMap
#print axioms frozenNormalCoefficientResponseMap_opNorm_le
#print axioms frozenNormalCoefficientFamilyResponseMap_opNorm_le
#print axioms frozenHiddenTaylorParametricNormalFamily_eq_coefficientResponseMap
#print axioms frozenHiddenTaylorNormalScore_compactifiedChord_uniformLower_of_grid

end

end MMNNTrain
