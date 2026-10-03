import MMNNTrain.Initialization.EntryKick.Output.InitializationFirstKickOuterFeatureMovement
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickStrictFrozenHighFixed
import MMNNTrain.Model.Operators.OuterCovariancePerturbation

/-!
Deterministic reduction of the strict frozen-high covariance comparison.

The literal actual and frozen-high one-kick covariances share their fixed
parameter block once their non-amplitude environments agree.  After that
identification, an `ell¹` bound on every outer row and a uniform pointwise
hidden-coordinate displacement control the covariance difference.  This file
does not establish that displacement on a probable shell; it isolates that
remaining analytic estimate as a scalar premise.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- A uniform hidden-coordinate displacement controls output covariance with
the common `ell¹` outer-row envelope. -/
theorem opNorm_normalizedOutputFeatureCovariance_sub_le_of_uniform_hiddenCoordinate_difference
    {n r : ℕ} (hn : n ≠ 0) (fixed : FixedParameters n r)
    (parameters₀ parameters₁ : TrainableParameters n r) (L E : ℝ)
    (hE : 0 ≤ E)
    (hrow : ∀ k : Fin n, ∑ i, |fixed.outerWeight k i| ≤ L)
    (hhidden : ∀ i x,
      |hiddenCoordinate fixed parameters₀ i x -
        hiddenCoordinate fixed parameters₁ i x| ≤ E) :
    ‖normalizedOutputFeatureCovariance fixed parameters₀ -
        normalizedOutputFeatureCovariance fixed parameters₁‖ ≤ 2 * (L * E) := by
  let k : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  have hL : 0 ≤ L :=
    (Finset.sum_nonneg fun i _ ↦ abs_nonneg (fixed.outerWeight k i)).trans (hrow k)
  apply opNorm_normalizedOutputFeatureCovariance_sub_le hn fixed parameters₀ parameters₁ (L * E)
    (mul_nonneg hL hE)
  intro k
  calc
    ‖outerFeatureL2 fixed parameters₀ k - outerFeatureL2 fixed parameters₁ k‖ ≤
        (∑ i, |fixed.outerWeight k i|) * E :=
      norm_sub_outerFeatureL2_le_of_uniform_hiddenCoordinate_parameter_difference
        fixed parameters₁ parameters₀ k E hE hhidden
    _ ≤ L * E := mul_le_mul_of_nonneg_right (hrow k) hE

/-- The literal actual one-kick covariance is close to the frozen-high one
whenever their post-kick hidden coordinates have the displayed uniform error.
The scalar premise below is the remaining analytic tail: its proof must give
one common `E` on the intended initialization shell. -/
theorem initializationPostKickCovariance_sub_frozenHigh_le_of_uniform_hiddenDifference
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0) (eta : ℝ)
    (z : InitializationCoordinate n r → ℝ) (high : InitialAmplitudeEuclideanSpace n)
    (L E : ℝ) (hE : 0 ≤ E)
    (hrow : ∀ k : Fin n, ∑ i, |(decodeInitialization z).1.outerWeight k i| ≤ L)
    (hhidden : ∀ i x,
      |hiddenCoordinate (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1 (decodeInitialization z).2
              target.eval) eta) i x -
        hiddenCoordinate
          (decodeInitialization
            (initializationPostFirstKickStrictFrozenHighSample
              (nonAmplitudeEnvironmentTuple n r z) high)).1
          (initializationPostFirstKickStrictFrozenHighParameters target eta
            (nonAmplitudeEnvironmentTuple n r z) high) i x| ≤ E) :
    ‖initializationPostFirstKickOutputFeatureCovariance target eta z -
        initializationPostFirstKickStrictFrozenHighOutputFeatureCovariance target eta
          (nonAmplitudeEnvironmentTuple n r z) high‖ ≤ 2 * (L * E) := by
  have hfixed := decodeInitialization_fixed_eq_postFirstKickStrictFrozenHighSample z high
  have hhidden' : ∀ i x,
      |hiddenCoordinate (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1 (decodeInitialization z).2
              target.eval) eta) i x -
        hiddenCoordinate (decodeInitialization z).1
          (initializationPostFirstKickStrictFrozenHighParameters target eta
            (nonAmplitudeEnvironmentTuple n r z) high) i x| ≤ E := by
    intro i x
    simpa only [← hfixed] using hhidden i x
  have hcomparison :=
    opNorm_normalizedOutputFeatureCovariance_sub_le_of_uniform_hiddenCoordinate_difference
      hn (decodeInitialization z).1
      (simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval) eta)
      (initializationPostFirstKickStrictFrozenHighParameters target eta
        (nonAmplitudeEnvironmentTuple n r z) high)
      L E hE hrow hhidden'
  simpa only [initializationPostFirstKickOutputFeatureCovariance,
    initializationPostFirstKickStrictFrozenHighOutputFeatureCovariance, ← hfixed] using hcomparison

end

end MMNNTrain
