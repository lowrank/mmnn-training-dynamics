import MMNNTrain.InitializationNearIdentityFiveWidthWitness
import MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordReferenceTailFiveMean
import MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordReferenceTailGridMinimum
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
Parameter selection for the compactified five-mode reference tail.

Reference determinant positivity supplies finite entrywise stability radii.  This module chooses a
large hidden-row energy cutoff and then a fine enough finite source mesh inside those radii.  The
result removes the qualitative stability and mesh-budget inputs from the reference-tail ledger;
it does not assert that the resulting explicit probability charge is less than one.
-/

namespace MMNNTrain

open Filter MeasureTheory Topology

noncomputable section

/-- The compactified-reference energy-tail exponential can be made smaller than any positive
tolerance using the standard exponential limit at infinity. -/
theorem exists_nonneg_exp_neg_three_halves_lt {a : ℝ} (ha : 0 < a) :
    ∃ tau : ℝ, 0 ≤ tau ∧ Real.exp (-(3 * tau / 2)) < a := by
  obtain ⟨u, hu⟩ := eventually_atTop.1
    (Real.tendsto_exp_neg_atTop_nhds_zero.eventually (Iio_mem_nhds ha))
  let v := max u 0
  have hv_nonneg : 0 ≤ v := by
    exact le_max_right _ _
  have hv_tail : Real.exp (-v) < a := by
    exact hu v (le_max_left _ _)
  refine ⟨(2 / 3 : ℝ) * v, by positivity, ?_⟩
  convert hv_tail using 1
  ring_nf

/-- A nonnegative cutoff and a positive mesh resolution make the two-part compactified mesh
excess smaller than any prescribed positive tolerance. -/
theorem
    exists_initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTail_meshExcess_lt
    {n r : ℕ} (hn : 0 < n) (hr : 0 < r) {a : ℝ} (ha : 0 < a) :
    ∃ N : ℕ, ∃ tau : ℝ, 0 < N ∧ 0 ≤ tau ∧
      initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
        n r N tau < a := by
  let D : ℝ := 2 * (r : ℝ) * (n : ℝ)
  have hD : 0 < D := by
    dsimp only [D]
    positivity
  obtain ⟨tau, htau, htailRaw⟩ :=
    exists_nonneg_exp_neg_three_halves_lt (div_pos ha (by positivity : 0 < 2 * D))
  have htail : D * Real.exp (-(3 * tau / 2)) < a / 2 := by
    calc
      D * Real.exp (-(3 * tau / 2)) < D * (a / (2 * D)) :=
        mul_lt_mul_of_pos_left htailRaw hD
      _ = a / 2 := by field_simp
  let A : ℝ := 2 * ((outerWeightVariance r : ℝ) * (r : ℝ) * (n : ℝ) * tau * 4)
  have hA : 0 ≤ A := by
    dsimp only [A]
    positivity
  have hAone : 0 < A + 1 := by linarith
  obtain ⟨N, hN, hNinv⟩ := Real.exists_nat_pos_inv_lt
    (div_pos ha (by positivity : 0 < 2 * (A + 1)))
  refine ⟨N, tau, hN, htau, ?_⟩
  have hfirst : A * (N : ℝ)⁻¹ < a / 2 := by
    calc
      A * (N : ℝ)⁻¹ ≤ (A + 1) * (N : ℝ)⁻¹ := by
        apply mul_le_mul_of_nonneg_right
        · linarith
        · positivity
      _ < (A + 1) * (a / (2 * (A + 1))) :=
        mul_lt_mul_of_pos_left hNinv hAone
      _ = a / 2 := by field_simp
  unfold initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
  change 2 * ((outerWeightVariance r : ℝ) * (r : ℝ) * (n : ℝ) * tau * (4 / N)) +
      D * Real.exp (-(3 * tau / 2)) < a
  have hfirst' :
      2 * ((outerWeightVariance r : ℝ) * (r : ℝ) * (n : ℝ) * tau * (4 / N)) =
        A * (N : ℝ)⁻¹ := by
    dsimp only [A]
    rw [div_eq_mul_inv]
    ring
  rw [hfirst']
  linarith

/-- Positive finite determinant-stability radii admit a finite source mesh, a common positive
deviation, and a nonnegative cutoff satisfying every compactified-tail mesh budget. -/
theorem exists_initializationOuterFeatureMatrixFiberGaussianChordReferenceTail_meshBudget
    {n r : ℕ} (k : Fin n) (hn : 0 < n) (hr : 0 < r)
    (rho : Matrix (Fin 5) (Fin 5) ℝ) (hrho : ∀ i j, 0 < rho i j) :
    ∃ N : ℕ, ∃ deviation tau : ℝ, 0 < N ∧ 0 ≤ deviation ∧
      (∀ x ∈ compactifiedChordSourceGrid N, ∀ y ∈ compactifiedChordSourceGrid N,
        deviation < initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y) ∧
      0 ≤ tau ∧ ∀ i j : Fin 5,
        (n : ℝ) * 4 *
            (deviation +
              initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                n r N tau) < rho i j := by
  obtain ⟨d, hd, hdlt⟩ :=
    exists_pos_lt_all_finite (fun p : Fin 5 × Fin 5 ↦ rho p.1 p.2)
      (fun p ↦ hrho p.1 p.2)
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast hn
  obtain ⟨N, tau, hN, htau, hmesh⟩ :=
    exists_initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTail_meshExcess_lt
      hn hr (div_pos hd (by positivity : 0 < 16 * (n : ℝ)))
  have hsites : (compactifiedChordSourceGrid N).Nonempty := by
    apply Finset.card_pos.mp
    rw [card_compactifiedChordSourceGrid hN]
    omega
  let g := initializationOuterFeatureMatrixFiberGaussianChordReferenceGridMinimum
    n r (compactifiedChordSourceGrid N) hsites
  have hg : 0 < g := by
    dsimp only [g]
    exact initializationOuterFeatureMatrixFiberGaussianChordReferenceGridMinimum_pos k _ hsites
  let deviation := min (g / 2) (d / (16 * (n : ℝ)))
  have hdeviation : 0 < deviation := by
    dsimp only [deviation]
    apply lt_min
    · exact div_pos hg (by norm_num)
    · exact div_pos hd (by positivity)
  refine ⟨N, deviation, tau, hN, hdeviation.le, ?_, htau, ?_⟩
  · intro x hx y hy
    calc
      deviation ≤ g / 2 := min_le_left _ _
      _ < initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y := by
        dsimp only [g]
        exact initializationOuterFeatureMatrixFiberGaussianChordReferenceGridMinimum_half_lt
          k _ hsites hx hy
  · intro i j
    have hsum : deviation +
        initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
          n r N tau < d / (8 * (n : ℝ)) := by
      calc
        deviation +
            initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess n r N tau ≤
              d / (16 * (n : ℝ)) +
                initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                  n r N tau := by
              gcongr
              exact min_le_right _ _
        _ < d / (16 * (n : ℝ)) + d / (16 * (n : ℝ)) := by gcongr
        _ = d / (8 * (n : ℝ)) := by
          field_simp
          norm_num
    have hscaled : (n : ℝ) * 4 *
        (deviation +
          initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
            n r N tau) <
          d / 2 := by
      calc
        (n : ℝ) * 4 *
            (deviation +
              initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                n r N tau) <
            (n : ℝ) * 4 * (d / (8 * (n : ℝ))) := by
              exact mul_lt_mul_of_pos_left hsum (by positivity)
        _ = d / 2 := by
          field_simp
          norm_num
    exact hscaled.trans ((half_lt_self hd).trans (hdlt (i, j)))

/-- At every width at least five and positive hidden rank, the five-mode margin ledger has
parameters selected from the reference witness rather than external stability or mesh assumptions.
The theorem leaves its explicit tail charge unevaluated. -/
theorem exists_fiveGramMargin_measureReal_le_refTail_nearIdentityFiveWidth
    (m s : ℕ) (profileEpsilon : ℝ) (hprofileEpsilon : 0 ≤ profileEpsilon)
    {epsilon : ℝ} (hepsilon : 0 ≤ epsilon) :
    ∃ N : ℕ, ∃ deviation tau : ℝ, 0 < N ∧ 0 ≤ deviation ∧ 0 ≤ tau ∧
      (initializationProbabilitySpace (5 + m) (1 + s) :
        Measure (InitializationCoordinate (5 + m) (1 + s) → ℝ)).real
        (finiteFiveGramQuadraticMarginBadEvent
          (initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix
            (n := 5 + m) (r := 1 + s))
          (((initializationOuterFeatureMatrixFiberFivePopulationReference
            (5 + m) (1 + s)).det / 2) /
            (5 * ((5 + m : ℕ) : ℝ)) ^ 4) epsilon) ≤
        50 * Real.exp (-epsilon ^ 2 /
          (2 * ∑ _k : Fin (5 + m), boundedIntervalSubgaussianVariance (-1) 1)) +
          (∑ x ∈ compactifiedChordSourceGrid N, ∑ y : compactifiedChordSourceGrid N,
            initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCharge
              (5 + m) (1 + s) x y profileEpsilon deviation +
            2 * ((1 + s : ℕ) : ℝ) * ((5 + m : ℕ) : ℝ) * Real.exp (-(3 * tau / 2))) := by
  have hdet :=
    det_initializationOuterFeatureMatrixFiberFivePopulationReference_pos_nearIdentityFiveWidth m s
  obtain ⟨rho, hrho, hstable⟩ :=
    exists_finiteFiveMatrixEntrywiseClose_det_lower_half_of_det_pos _ hdet
  have hn : 0 < 5 + m := by omega
  have hr : 0 < 1 + s := by omega
  obtain ⟨N, deviation, tau, hN, hdeviation, hreference, htau, hbudget⟩ :=
    exists_initializationOuterFeatureMatrixFiberGaussianChordReferenceTail_meshBudget
      (0 : Fin (5 + m)) hn hr rho hrho
  refine ⟨N, deviation, tau, hN, hdeviation, htau, ?_⟩
  exact fiveGramMargin_measureReal_le_refTail (0 : Fin (5 + m)) (by omega) hr hN
    profileEpsilon deviation tau hprofileEpsilon hdeviation hreference htau rho hstable hbudget
    hepsilon

end

end MMNNTrain
