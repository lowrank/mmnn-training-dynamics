import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenCoordinateTaylor

/-!
An `ℓ²` interface for the deterministic hidden-row derivative modulus.

This separates the analytic mesh argument from coordinatewise full-entry
thresholds.  A later probability layer can bound the squared row norm without
first taking a maximum over its individual entries.
-/

namespace MMNNTrain

noncomputable section

/-- The weighted absolute hidden-row modulus is bounded by the product of the
two finite `ℓ²` norms.  This is the Cauchy--Schwarz interface needed to attach
a row-norm event to the source-derivative variation theorem. -/
theorem hiddenDerivativeRowModulus_le_l2
    {n r : ℕ} (m : ℕ) (fixed : FixedParameters n r)
    (trainable : TrainableParameters n r) (i : Fin r) :
    (∑ j, |trainable.hiddenWeight i j| *
      |2 * fixed.innerFrequency j| ^ (m + 1)) ≤
      √(∑ j, |trainable.hiddenWeight i j| ^ 2) *
        √(∑ j, (|2 * fixed.innerFrequency j| ^ (m + 1)) ^ 2) := by
  simpa using Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ)
    (fun j => |trainable.hiddenWeight i j|)
    (fun j => |2 * fixed.innerFrequency j| ^ (m + 1))

end

end MMNNTrain
