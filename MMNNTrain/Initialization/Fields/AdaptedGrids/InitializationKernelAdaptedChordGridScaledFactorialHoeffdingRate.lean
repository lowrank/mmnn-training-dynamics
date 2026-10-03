import MMNNTrain.Initialization.Fields.AdaptedGrids.InitializationKernelAdaptedChordGridScaledFactorialTail
import MMNNTrain.Initialization.Fields.AdaptedGrids.InitializationKernelAdaptedChordGridHoeffdingRate
import MMNNTrain.Dynamics.Schedules.LogarithmicHiddenRankTailRate

/-!
# Local Hoeffding terms in the calibrated adapted determinant charge

The calibrated factorial ledger has exactly the same source-section and
weighted-sine concentration terms as the earlier adapted determinant ledger.
We normalize those two terms once and reuse the existing exponential rate.
-/

namespace MMNNTrain

open Filter

noncomputable section

/-- The two local concentration terms appearing in one calibrated adapted
determinant grid-node charge. -/
def scaledFactorialAdaptedChordGridHoeffdingCharge
    (n sourceMesh : ℕ) (sectionEpsilon sineEpsilon : ℝ) : ℝ :=
  (((sourceMesh + 1 : ℕ) : ℝ) *
    (2 * Real.exp (-((n : ℝ) * sectionEpsilon) ^ 2 /
      (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
        boundedIntervalSubgaussianVariance (-1) 1)))) +
  ∑ _ij : Fin 5 × Fin 5,
    4 * Real.exp (-(2 * sineEpsilon) ^ 2 /
      (2 * ∑ _k : Fin n,
        boundedIntervalSubgaussianVariance 0 ((n : ℝ)⁻¹ * (2 * 1) ^ 2)))

/-- At positive width, the source and weighted-sine terms are ordinary
width exponentials with the same coefficients as the earlier adapted ledger. -/
theorem scaledFactorialAdaptedChordGridHoeffdingCharge_eq_exponential
    {n : ℕ} (hn : n ≠ 0) (sourceMesh : ℕ)
    (sectionEpsilon sineEpsilon : ℝ) :
    scaledFactorialAdaptedChordGridHoeffdingCharge
        n sourceMesh sectionEpsilon sineEpsilon =
      2 * ((sourceMesh + 1 : ℕ) : ℝ) *
          Real.exp (-(sectionEpsilon ^ 2 / 2) * (n : ℝ)) +
        100 * Real.exp (-(sineEpsilon ^ 2 / 2) * (n : ℝ)) := by
  have hnReal : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hsourceVariance :
      (∑ _j ∈ (Finset.univ : Finset (Fin n)),
        boundedIntervalSubgaussianVariance (-1) 1) =
        (1 : NNReal) * (n : NNReal) := by
    norm_num [boundedIntervalSubgaussianVariance, Finset.sum_const, nsmul_eq_mul]
  have hsineVariance := sum_frozenFiveCovariance_subgaussianVariance_eq hn
  have hsourceExponent :
      -((n : ℝ) * sectionEpsilon) ^ 2 /
          (2 * (↑(∑ _j ∈ (Finset.univ : Finset (Fin n)),
            boundedIntervalSubgaussianVariance (-1) 1) : ℝ)) =
        -(sectionEpsilon ^ 2 / 2) * (n : ℝ) := by
    rw [hsourceVariance]
    push_cast
    field_simp
  have hsineExponent :
      -(2 * sineEpsilon) ^ 2 /
          (2 * (↑(∑ _k : Fin n,
            boundedIntervalSubgaussianVariance 0 ((n : ℝ)⁻¹ * (2 * 1) ^ 2)) : ℝ)) =
        -(sineEpsilon ^ 2 / 2) * (n : ℝ) := by
    rw [hsineVariance]
    field_simp
    ring_nf
  unfold scaledFactorialAdaptedChordGridHoeffdingCharge
  rw [hsourceExponent, hsineExponent]
  rw [Finset.sum_const, nsmul_eq_mul]
  norm_num [Fintype.card_prod, Fintype.card_fin]
  ring

/-- With a fixed endpoint grid and fixed positive tolerances, both local
Hoeffding charges together beat every inverse-logarithmic target. -/
theorem eventually_fixedAdaptedChordGrid_HoeffdingCharge_lt_logarithmicTailTolerance
    (N sourceMesh : ℕ) {sectionEpsilon sineEpsilon D : ℝ}
    (hsection : 0 < sectionEpsilon) (hsine : 0 < sineEpsilon) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      (((N + 1) ^ 2 : ℕ) : ℝ) *
          scaledFactorialAdaptedChordGridHoeffdingCharge
            n sourceMesh sectionEpsilon sineEpsilon <
        logarithmicTailTolerance n D := by
  have hlocal := eventually_adaptedChordGridHoeffdingCharge_lt_logarithmicTailTolerance
    sourceMesh hsection hsine (show 0 ≤ D + 1 by linarith)
  have hscale := eventually_const_mul_logarithmicTailTolerance_succ_lt
    (((N + 1) ^ 2 : ℕ) : ℝ) D (by positivity)
  filter_upwards [hlocal, hscale, eventually_gt_atTop 0] with n hlocal hscale hn
  rw [scaledFactorialAdaptedChordGridHoeffdingCharge_eq_exponential
    (Nat.ne_of_gt hn)]
  exact (mul_lt_mul_of_pos_left hlocal (by positivity)).trans hscale

end

end MMNNTrain
