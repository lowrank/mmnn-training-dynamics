import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureLogRankGeneralTripleMargin
import MMNNTrain.Initialization.Fields.AdaptedGrids.InitializationKernelAdaptedChordGramGridEvent

/-!
# A fixed endpoint grid for the logarithmic-rank adapted determinant

The compactified reference determinant has a width-independent positive
floor. Consequently the endpoint grid required for the later fifth-singular-
value interpolation can be chosen once, independently of the width. Its
cardinality is therefore a fixed factor in the probability ledger.
-/

namespace MMNNTrain

open Filter Set

noncomputable section

/-- Any positive determinant floor admits a fixed endpoint grid satisfying
the compactified fifth-singular-margin interpolation condition. -/
theorem exists_fixedAdaptedChordGridResolution_for_detFloor
    {d : ℝ} (hd : 0 < d) :
    ∃ N : ℕ, 0 < N ∧ 1600 / (N : ℝ) ≤ (d / (2 * 3 ^ 5)) / 2 := by
  let N : ℕ := Nat.ceil (6400 * 3 ^ 5 / d) + 1
  have hN : 0 < N := by dsimp [N]; omega
  have hNReal : 0 < (N : ℝ) := by exact_mod_cast hN
  have hchoice : 6400 * 3 ^ 5 / d ≤ (N : ℝ) := by
    dsimp only [N]
    calc
      6400 * 3 ^ 5 / d ≤ (Nat.ceil (6400 * 3 ^ 5 / d) : ℝ) := Nat.le_ceil _
      _ ≤ ((Nat.ceil (6400 * 3 ^ 5 / d) + 1 : ℕ) : ℝ) := by norm_num
  have hscaled : 6400 * 3 ^ 5 ≤ (N : ℝ) * d :=
    (div_le_iff₀ hd).mp hchoice
  refine ⟨N, hN, ?_⟩
  apply (div_le_iff₀ hNReal).mpr
  norm_num at hscaled ⊢
  nlinarith

/-- At logarithmic rank, one fixed positive determinant floor and one fixed
endpoint grid work for every sufficiently large width and every compactified
endpoint pair. -/
theorem exists_eventually_fixedAdaptedChordGridReferenceMargin_logarithmicRank
    {R : ℝ} (hR : 0 < R) :
    ∃ d : ℝ, ∃ N : ℕ,
      0 < d ∧ 0 < N ∧ 1600 / (N : ℝ) ≤ (d / (2 * 3 ^ 5)) / 2 ∧
      ∀ᶠ n : ℕ in atTop,
        ∀ xy : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1,
          d ≤ (initializationGaussianChordReferenceTripleKernelFiveTestMatrixGeneral
            n (logarithmicHiddenRank R n)
            (uniformSineFeatureLimitCompactifiedChordCompactSection xy.1 xy.2)).det := by
  obtain ⟨d, hd, hfloor⟩ :=
    exists_pos_eventually_uniform_compactifiedLogRankGeneralTripleKernelFiveTestMatrix_det_lower
      hR
  obtain ⟨N, hN, hmesh⟩ := exists_fixedAdaptedChordGridResolution_for_detFloor hd
  exact ⟨d, N, hd, hN, hmesh, hfloor⟩

end

end MMNNTrain
