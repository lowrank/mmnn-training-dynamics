import MMNNTrain.FiniteFiveGramEigenvalueLowerBound
import MMNNTrain.InitializationUniformSineFeatureFiniteTripleKernelFiveMatrixUniformMargin
import MMNNTrain.InitializationUniformSineFeatureGeneralFiniteTripleKernelFiveMatrix
import MMNNTrain.InitializationUniformSineFeatureLimitCompactSectionContinuity
import MMNNTrain.InitializationUniformSineFeatureLimitPointChordFiveMatrix

set_option maxRecDepth 4096

/-!
# Point-chart reference margin for `lem: surrogate five nondegeneracy`

The triple-kernel reference matrix is strictly positive for every a.e.-nonzero
source section.  The limiting point sections form a continuous compact family,
so the determinant has one positive floor on the full point chart.  Uniform
finite-width convergence then gives the corresponding reference floor for all
large widths.  The limiting five-test covariance also has a uniform eigenvalue
floor, hence a uniform Gaussian scale in each of its five directions.
-/

namespace MMNNTrain

open Filter Set

noncomputable section

/-- A positive determinant floor for the limiting triple-kernel reference
matrix, uniformly over the full point chart. -/
theorem exists_pos_uniform_pointTripleKernelFiveTestMatrixLimit_det_lower :
    ∃ d : ℝ, 0 < d ∧ ∀ x : Set.Icc (-1 : ℝ) 1,
      d ≤ (diagonalGaussianChordReferenceTripleKernelFiveTestMatrixLimit
        (uniformSineFeatureLimitPointCompactSection x)).det := by
  have hsection : Continuous (fun x : Set.Icc (-1 : ℝ) 1 ↦
      uniformSineFeatureLimitPointCompactSection (x : ℝ)) :=
    continuous_uniformSineFeatureLimitPointCompactSection.comp continuous_subtype_val
  have hf : Continuous (fun x : Set.Icc (-1 : ℝ) 1 ↦
      (diagonalGaussianChordReferenceTripleKernelFiveTestMatrixLimit
        (uniformSineFeatureLimitPointCompactSection x)).det) :=
    continuous_det_diagonalGaussianChordReferenceTripleKernelFiveTestMatrixLimit.comp hsection
  obtain ⟨d, hd, hfloor⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set (Set.Icc (-1 : ℝ) 1))).exists_forall_le'
      hf.continuousOn (fun x _ ↦
        det_diagonalGaussianChordReferenceTripleKernelFiveTestMatrixLimit_pos _
          (ae_ne_zero_uniformSineFeatureLimitPointCompactSection x))
  exact ⟨d, hd, fun x ↦ hfloor x (Set.mem_univ x)⟩

/-- The point-chart reference determinant floor persists uniformly along every
cofinal width and rank schedule. -/
theorem exists_pos_eventually_uniform_pointTripleKernelFiveTestMatrix_det_lower_of_cofinal
    (width rank : ℕ → ℕ) (hwidth : Tendsto width atTop atTop)
    (hrank : Tendsto rank atTop atTop) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ k : ℕ in atTop,
      ∀ x : Set.Icc (-1 : ℝ) 1,
        d ≤ (initializationGaussianChordReferenceTripleKernelFiveTestMatrixGeneral
          (width k) (rank k) (uniformSineFeatureLimitPointCompactSection x)).det := by
  obtain ⟨D, hD, hlimit⟩ :=
    exists_pos_uniform_pointTripleKernelFiveTestMatrixLimit_det_lower
  have hmargin :=
    eventually_forall_unitSection_generalTripleKernelFiveTestMatrix_det_lower_of_cofinal
      width rank hwidth hrank hD
  refine ⟨D / 2, half_pos hD, ?_⟩
  filter_upwards [hmargin] with k hk
  intro x
  exact hk (uniformSineFeatureLimitPointCompactSection x)
    (norm_uniformSineFeatureLimitPointCompactSection_le_one x) (hlimit x)

/-- The limiting point-chart reference covariance has a uniform positive
eigenvalue floor in all five trigonometric test directions. -/
theorem exists_pos_uniform_pointTripleKernelFiveTestMatrixLimit_eigenvalue_lower :
    ∃ gamma : ℝ, 0 < gamma ∧
      ∀ x : Set.Icc (-1 : ℝ) 1, ∀ i : Fin 5,
        gamma ≤ (posDef_diagonalGaussianChordReferenceTripleKernelFiveTestMatrixLimit
          (uniformSineFeatureLimitPointCompactSection x)
          (ae_ne_zero_uniformSineFeatureLimitPointCompactSection x)).isHermitian.eigenvalues i := by
  obtain ⟨d, hd, hdet⟩ :=
    exists_pos_uniform_pointTripleKernelFiveTestMatrixLimit_det_lower
  refine ⟨d / 5 ^ 4, div_pos hd (by norm_num), ?_⟩
  intro x i
  let v := uniformSineFeatureLimitPointCompactSection x
  let G := diagonalGaussianChordReferenceTripleKernelFiveTestMatrixLimit v
  have hv : ‖v‖ ≤ 1 := norm_uniformSineFeatureLimitPointCompactSection_le_one x
  have hdet' : d ≤ G.det := by
    dsimp only [G, v]
    exact hdet x
  have htrace : G.trace ≤ 5 := by
    rw [Matrix.trace]
    calc
      ∑ j : Fin 5, G j j ≤ ∑ _j : Fin 5, (1 : ℝ) :=
        Finset.sum_le_sum fun j _ ↦ by
          have hentry : |G j j| ≤ 1 / 2 := by
            dsimp only [G, v]
            rw [← diagonalGaussianChordReferenceTripleKernelFiveTestMatrixExpandedLimit_eq_limit]
            exact abs_diagonalGaussianChordReferenceTripleKernelFiveTestMatrixExpandedLimit_le_half
              _ hv j j
          exact (le_abs_self _).trans (hentry.trans (by norm_num))
      _ = 5 := by norm_num
  have hG : G.PosSemidef :=
    (posDef_diagonalGaussianChordReferenceTripleKernelFiveTestMatrixLimit v
      (ae_ne_zero_uniformSineFeatureLimitPointCompactSection x)).posSemidef
  have heig := Matrix.eigenvalue_lower_fin_five_of_posSemidef_det_lower_trace_upper
    G hG hdet' htrace (by norm_num) i
  simpa only [G, v] using heig

end

end MMNNTrain
