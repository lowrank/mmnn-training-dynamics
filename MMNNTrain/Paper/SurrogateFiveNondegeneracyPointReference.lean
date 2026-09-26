import MMNNTrain.FiniteFiveGramEigenvalueLowerBound
import MMNNTrain.InitializationUniformSineFeatureFiniteTripleKernelFiveMatrixUniformMargin
import MMNNTrain.InitializationUniformSineFeatureGeneralFiniteTripleKernelFiveMatrix
import MMNNTrain.InitializationUniformSineFeatureLimitCompactSectionContinuity
import MMNNTrain.InitializationUniformSineFeatureLimitPointChordFiveMatrix
import MMNNTrain.Paper.PointKernelPointwiseHoeffding
import MMNNTrain.InitializationUniformFixedBlockHiddenChordProfileMean
import MMNNTrain.InitializationUniformSineFeatureLimitSectionNonzero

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

/-- The point-kernel good event controls the finite empirical sine-chord
profile uniformly on the source interval.  This is the exact deterministic
step converting three point-kernel errors into the squared chord-profile
error; it is one input to the manuscript's compressed-curve covariance
comparison, not itself a bound on the empirical sine/cosine covariance
operators. -/
theorem initializationUniformFixedBlockHiddenChordProfile_abs_sub_limit_le_of_pointKernelGood
    {n r N : ℕ} (hn : n ≠ 0) (hN : 0 < N)
    (ω : InitializationCoordinate n r → ℝ) {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    (hgood : ω ∉ initializationPointKernelSquareUniformTailEvent n r N epsilon)
    (x y : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    |initializationUniformFixedBlockHiddenChordProfile n r x y ω -
        (n : ℝ) * uniformSineChordSqMean x y| ≤
      4 * (n : ℝ) * (epsilon + 8 / (N : ℝ)) := by
  let fixed := fixedParametersOfUniformFixedBlock (r := r)
    (initializationUniformFixedBlock n r ω)
  let delta := epsilon + 8 / (N : ℝ)
  have hdelta : 0 ≤ delta := by
    dsimp [delta]
    positivity
  have hnReal : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hkernel (a b : ℝ) (ha : a ∈ Set.Icc (-1 : ℝ) 1)
      (hb : b ∈ Set.Icc (-1 : ℝ) 1) :
      |innerKernel fixed a b - (n : ℝ)⁻¹ - uniformSineFeatureInner a b| < delta := by
    by_contra hnot
    have hle : delta ≤
        |innerKernel fixed a b - (n : ℝ)⁻¹ - uniformSineFeatureInner a b| :=
      le_of_not_gt hnot
    exact hgood ⟨a, ha, b, hb, by simpa [delta] using hle⟩
  have hxx := hkernel x x hx hx
  have hyy := hkernel y y hy hy
  have hxy := hkernel x y hx hy
  have hdiag (a : ℝ) :
      innerKernel fixed a a - (n : ℝ)⁻¹ =
        (n : ℝ)⁻¹ * ∑ j : Fin n,
          Real.sin (a * ω (.innerFrequency j) + ω (.innerPhase j)) ^ 2 := by
    rw [innerKernel_initialization_eq_pointKernel_average]
    simp only [initializationPointKernelSummand]
    field_simp [hnReal]
    calc
      1 + ∑ j : Fin n,
            Real.sin (ω (.innerFrequency j) * a + ω (.innerPhase j)) ^ 2 - 1 =
          ∑ j : Fin n,
            Real.sin (ω (.innerFrequency j) * a + ω (.innerPhase j)) ^ 2 := by ring
      _ = ∑ j : Fin n,
            Real.sin (a * ω (.innerFrequency j) + ω (.innerPhase j)) ^ 2 := by
          apply Finset.sum_congr rfl
          intro j _
          rw [show ω (.innerFrequency j) * a + ω (.innerPhase j) =
            a * ω (.innerFrequency j) + ω (.innerPhase j) by ring]
  have hoff :
      innerKernel fixed x y - (n : ℝ)⁻¹ =
        (n : ℝ)⁻¹ * ∑ j : Fin n,
          Real.sin (x * ω (.innerFrequency j) + ω (.innerPhase j)) *
            Real.sin (y * ω (.innerFrequency j) + ω (.innerPhase j)) := by
    rw [innerKernel_initialization_eq_pointKernel_average]
    simp only [initializationPointKernelSummand]
    field_simp [hnReal]
    calc
      1 + ∑ j : Fin n,
            Real.sin (ω (.innerFrequency j) * x + ω (.innerPhase j)) *
              Real.sin (ω (.innerFrequency j) * y + ω (.innerPhase j)) - 1 =
          ∑ j : Fin n,
            Real.sin (ω (.innerFrequency j) * x + ω (.innerPhase j)) *
              Real.sin (ω (.innerFrequency j) * y + ω (.innerPhase j)) := by ring
      _ = ∑ j : Fin n,
            Real.sin (x * ω (.innerFrequency j) + ω (.innerPhase j)) *
              Real.sin (y * ω (.innerFrequency j) + ω (.innerPhase j)) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [show ω (.innerFrequency j) * x + ω (.innerPhase j) =
              x * ω (.innerFrequency j) + ω (.innerPhase j) by ring,
            show ω (.innerFrequency j) * y + ω (.innerPhase j) =
              y * ω (.innerFrequency j) + ω (.innerPhase j) by ring]
  let sx : Fin n → ℝ := fun j ↦
    Real.sin (x * ω (.innerFrequency j) + ω (.innerPhase j))
  let sy : Fin n → ℝ := fun j ↦
    Real.sin (y * ω (.innerFrequency j) + ω (.innerPhase j))
  have hprofile :
      initializationUniformFixedBlockHiddenChordProfile n r x y ω =
        (n : ℝ) * ((innerKernel fixed x x - (n : ℝ)⁻¹) +
          (innerKernel fixed y y - (n : ℝ)⁻¹) -
            2 * (innerKernel fixed x y - (n : ℝ)⁻¹)) := by
    calc
      initializationUniformFixedBlockHiddenChordProfile n r x y ω =
          ∑ j : Fin n, (sx j - sy j) ^ 2 := by
          unfold initializationUniformFixedBlockHiddenChordProfile
            initializationUniformFixedBlockHiddenChordProfileSummand
          apply Finset.sum_congr rfl
          intro j _
          rw [show ω (.innerFrequency j) * x + ω (.innerPhase j) =
              x * ω (.innerFrequency j) + ω (.innerPhase j) by ring,
            show ω (.innerFrequency j) * y + ω (.innerPhase j) =
              y * ω (.innerFrequency j) + ω (.innerPhase j) by ring]
      _ = ∑ j : Fin n, (sx j ^ 2 + sy j ^ 2 - 2 * sx j * sy j) := by
          apply Finset.sum_congr rfl
          intro j _
          ring
      _ = (∑ j : Fin n,
            sx j ^ 2) +
          (∑ j : Fin n,
            sy j ^ 2) -
          2 * (∑ j : Fin n,
            sx j * sy j) := by
          have hcross : (∑ j : Fin n, 2 * sx j * sy j) =
              2 * (∑ j : Fin n, sx j * sy j) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            ring
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
          rw [hcross]
      _ = (n : ℝ) * ((innerKernel fixed x x - (n : ℝ)⁻¹) +
            (innerKernel fixed y y - (n : ℝ)⁻¹) -
              2 * (innerKernel fixed x y - (n : ℝ)⁻¹)) := by
          rw [hdiag x, hdiag y, hoff]
          simp only [sx, sy]
          field_simp [hnReal]
  have hpopulation :
      uniformSineChordSqMean x y =
        uniformSineFeatureInner x x + uniformSineFeatureInner y y -
          2 * uniformSineFeatureInner x y := by
    rw [uniformSineChordSqMean_eq_normSq_add_normSq_sub_two_inner,
      uniformSineFeatureInner_self, uniformSineFeatureInner_self]
  have hxx' : |innerKernel fixed x x - (n : ℝ)⁻¹ - uniformSineFeatureInner x x| < delta := hxx
  have hyy' : |innerKernel fixed y y - (n : ℝ)⁻¹ - uniformSineFeatureInner y y| < delta := hyy
  have hxy' : |innerKernel fixed x y - (n : ℝ)⁻¹ - uniformSineFeatureInner x y| < delta := hxy
  have hdecomp :
      initializationUniformFixedBlockHiddenChordProfile n r x y ω -
          (n : ℝ) * uniformSineChordSqMean x y =
        (n : ℝ) * ((innerKernel fixed x x - (n : ℝ)⁻¹ -
            uniformSineFeatureInner x x) +
          (innerKernel fixed y y - (n : ℝ)⁻¹ -
            uniformSineFeatureInner y y) -
          2 * (innerKernel fixed x y - (n : ℝ)⁻¹ -
            uniformSineFeatureInner x y)) := by
    rw [hprofile, hpopulation]
    ring
  rw [hdecomp, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
  have hlast :
      |innerKernel fixed y y - (n : ℝ)⁻¹ - uniformSineFeatureInner y y -
          2 * (innerKernel fixed x y - (n : ℝ)⁻¹ - uniformSineFeatureInner x y)| ≤
        |innerKernel fixed y y - (n : ℝ)⁻¹ - uniformSineFeatureInner y y| +
          2 * |innerKernel fixed x y - (n : ℝ)⁻¹ - uniformSineFeatureInner x y| := by
    calc
      _ = |(innerKernel fixed y y - (n : ℝ)⁻¹ - uniformSineFeatureInner y y) +
          -(2 * (innerKernel fixed x y - (n : ℝ)⁻¹ - uniformSineFeatureInner x y))| := by
        congr 1
      _ ≤ |innerKernel fixed y y - (n : ℝ)⁻¹ - uniformSineFeatureInner y y| +
          |-(2 * (innerKernel fixed x y - (n : ℝ)⁻¹ - uniformSineFeatureInner x y))| :=
        abs_add_le _ _
      _ = _ := by rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hsum :
      |(innerKernel fixed x x - (n : ℝ)⁻¹ - uniformSineFeatureInner x x) +
          (innerKernel fixed y y - (n : ℝ)⁻¹ - uniformSineFeatureInner y y) -
          2 * (innerKernel fixed x y - (n : ℝ)⁻¹ - uniformSineFeatureInner x y)| ≤
        4 * delta := by
    calc
      _ ≤ |innerKernel fixed x x - (n : ℝ)⁻¹ - uniformSineFeatureInner x x| +
          |innerKernel fixed y y - (n : ℝ)⁻¹ - uniformSineFeatureInner y y| +
          2 * |innerKernel fixed x y - (n : ℝ)⁻¹ - uniformSineFeatureInner x y| := by
        calc
          _ = |(innerKernel fixed x x - (n : ℝ)⁻¹ - uniformSineFeatureInner x x) +
              ((innerKernel fixed y y - (n : ℝ)⁻¹ - uniformSineFeatureInner y y) -
                2 * (innerKernel fixed x y - (n : ℝ)⁻¹ - uniformSineFeatureInner x y))| := by
                congr 1
                ring
          _ ≤ |innerKernel fixed x x - (n : ℝ)⁻¹ - uniformSineFeatureInner x x| +
              |(innerKernel fixed y y - (n : ℝ)⁻¹ - uniformSineFeatureInner y y) -
                2 * (innerKernel fixed x y - (n : ℝ)⁻¹ - uniformSineFeatureInner x y)| :=
                abs_add_le _ _
          _ ≤ |innerKernel fixed x x - (n : ℝ)⁻¹ - uniformSineFeatureInner x x| +
                (|innerKernel fixed y y - (n : ℝ)⁻¹ - uniformSineFeatureInner y y| +
                  2 * |innerKernel fixed x y - (n : ℝ)⁻¹ - uniformSineFeatureInner x y|) :=
                by nlinarith [hlast]
          _ = _ := by ring
      _ ≤ delta + delta + 2 * delta := by
        gcongr
      _ = 4 * delta := by ring
  calc
    (n : ℝ) * |(innerKernel fixed x x - (n : ℝ)⁻¹ - uniformSineFeatureInner x x) +
        (innerKernel fixed y y - (n : ℝ)⁻¹ - uniformSineFeatureInner y y) -
        2 * (innerKernel fixed x y - (n : ℝ)⁻¹ - uniformSineFeatureInner x y)| ≤
        (n : ℝ) * (4 * delta) := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg n)
    _ = 4 * (n : ℝ) * (epsilon + 8 / (N : ℝ)) := by dsimp only [delta]; ring

end

end MMNNTrain
