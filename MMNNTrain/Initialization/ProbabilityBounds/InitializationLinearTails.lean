import MMNNTrain.Model.Initialization.InitializationIndependence
import MMNNTrain.Initialization.ProbabilityBounds.InitializationTails

/-!
Finite linear sub-Gaussian bounds for initialized outer-weight rows.

The weights in the linear combination are deterministic.  Independence comes
from the finite product initialization, while each coordinate's exact
Gaussian marginal supplies its sub-Gaussian parameter.
-/

namespace MMNNTrain

open MeasureTheory
open ProbabilityTheory
open scoped NNReal

noncomputable section

/-- The exact sub-Gaussian variance proxy for a deterministic linear
combination of one initialized outer-weight row. -/
def outerWeightLinearVarianceProxy (r : ℕ) (a : Fin r → ℝ) : ℝ≥0 :=
  ∑ i, NNReal.mk (a i ^ 2) (sq_nonneg (a i)) * outerWeightVariance r

/-- A deterministic linear combination of the independent Gaussian entries
of one initialized outer-weight row is sub-Gaussian with the exact summed
variance proxy. -/
theorem initialization_outerWeight_row_weighted_hasSubgaussianMGF
    (n r : ℕ) (k : Fin n) (a : Fin r → ℝ) :
    HasSubgaussianMGF (fun z : InitializationCoordinate n r → ℝ =>
      ∑ i, a i * z (.outerWeight k i))
      (outerWeightLinearVarianceProxy r a)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  have hRaw : iIndepFun (fun i (z : InitializationCoordinate n r → ℝ) =>
      z (.outerWeight k i))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
    apply (initialization_iIndepFun n r).precomp
    intro i j hij
    injection hij
  have hScaled : iIndepFun (fun i (z : InitializationCoordinate n r → ℝ) =>
      a i * z (.outerWeight k i))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
    change iIndepFun (fun i => (fun x => a i * x) ∘
      fun z : InitializationCoordinate n r → ℝ => z (.outerWeight k i))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))
    exact hRaw.comp (fun i x => a i * x) (fun i => measurable_const_mul (a i))
  change HasSubgaussianMGF (fun z : InitializationCoordinate n r → ℝ =>
      ∑ i, a i * z (.outerWeight k i))
      (∑ i, ⟨a i ^ 2, sq_nonneg (a i)⟩ * outerWeightVariance r)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))
  simpa using
    HasSubgaussianMGF.sum_of_iIndepFun hScaled (s := Finset.univ) (fun i _ =>
      (initialization_outerWeight_hasSubgaussianMGF n r k i).const_mul (a i))

/-- The corresponding exact one-sided Chernoff tail bound for a deterministic
linear combination of an initialized outer-weight row. -/
theorem initialization_outerWeight_row_weighted_measure_ge_le
    (n r : ℕ) (k : Fin n) (a : Fin r → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      {z | ε ≤ ∑ i, a i * z (.outerWeight k i)} ≤
      Real.exp (-ε ^ 2 / (2 * (outerWeightLinearVarianceProxy r a : ℝ))) :=
  (initialization_outerWeight_row_weighted_hasSubgaussianMGF n r k a).measure_ge_le hε

end

end MMNNTrain
