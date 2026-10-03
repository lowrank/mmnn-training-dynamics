import MMNNTrain.Initialization.Fields.AdaptedGrids.InitializationKernelAdaptedChordGramGridDeterminantTail
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorCovarianceFailureCalibration
import MMNNTrain.Initialization.Covariance.InitializationTrigonometricFiveDiagonalHoeffdingDecay

/-!
# Explicit Hoeffding terms in the adapted grid ledger

At positive width, the source-section and five-test sine charges in the
actual adapted determinant ledger are ordinary exponentials in width. The
cosine-image/reference charge remains separate; this module does not claim
its calibration.
-/

namespace MMNNTrain

open Filter MeasureTheory Topology
open scoped ENNReal NNReal

noncomputable section

/-- The source and weighted-sine terms in the grid-node charge have the same
linear exponential rate, with constants given by the source mesh and five
matrix entries. -/
theorem frozenHiddenTaylorAdaptedChordGridNodeFailureCharge_eq_exponential
    {n r sourceMesh kernelMesh M : ℕ} (hn : n ≠ 0)
    (B A W H deviation tau sectionEpsilon cosineEpsilon sineEpsilon : ℝ) :
    frozenHiddenTaylorAdaptedChordGridNodeFailureCharge
      n r sourceMesh kernelMesh M B A W H deviation tau sectionEpsilon
        cosineEpsilon sineEpsilon =
      ENNReal.ofReal
        (2 * ((sourceMesh + 1 : ℕ) : ℝ) *
          Real.exp (-(sectionEpsilon ^ 2 / 2) * (n : ℝ))) +
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationFrozenHiddenTaylorCosineImageReferenceGoodEvent
          n r kernelMesh M B A W H deviation tau cosineEpsilon)ᶜ +
      ENNReal.ofReal
        (100 * Real.exp (-(sineEpsilon ^ 2 / 2) * (n : ℝ))) := by
  have hnreal : (n : ℝ) ≠ 0 := by exact_mod_cast hn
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
  unfold frozenHiddenTaylorAdaptedChordGridNodeFailureCharge
  rw [hsourceExponent, hsineExponent]
  have hsum :
      (∑ _ij : Fin 5 × Fin 5,
        4 * Real.exp (-(sineEpsilon ^ 2 / 2) * (n : ℝ))) =
        100 * Real.exp (-(sineEpsilon ^ 2 / 2) * (n : ℝ)) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    norm_num [Fintype.card_prod, Fintype.card_fin]
    ring
  rw [hsum]
  congr 1
  ring_nf

/-- With fixed positive tolerances and a fixed source mesh, the two
Hoeffding contributions together beat every inverse-logarithmic budget. -/
theorem eventually_adaptedChordGridHoeffdingCharge_lt_logarithmicTailTolerance
    (sourceMesh : ℕ) {sectionEpsilon sineEpsilon D : ℝ}
    (hsection : 0 < sectionEpsilon) (hsine : 0 < sineEpsilon) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      2 * ((sourceMesh + 1 : ℕ) : ℝ) *
          Real.exp (-(sectionEpsilon ^ 2 / 2) * (n : ℝ)) +
        100 * Real.exp (-(sineEpsilon ^ 2 / 2) * (n : ℝ)) <
          logarithmicTailTolerance n D := by
  have hsourceRate := eventually_mul_exp_neg_mul_lt_logarithmicTailTolerance
    (4 * ((sourceMesh + 1 : ℕ) : ℝ)) (sectionEpsilon ^ 2 / 2) D
    (by positivity) (by positivity) hD
  have hsineRate := eventually_mul_exp_neg_mul_lt_logarithmicTailTolerance
    200 (sineEpsilon ^ 2 / 2) D (by norm_num) (by positivity) hD
  filter_upwards [hsourceRate, hsineRate] with n hsourceRate hsineRate
  linarith

end

end MMNNTrain
