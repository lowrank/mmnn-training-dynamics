import MMNNTrain.InitializationAmplitudeFiniteAnalysis
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
Dimension bookkeeping for the finite Euclidean analysis of the initialized
amplitude field.  This is the finite-rank statement needed before a later
spectral threshold construction; it does not identify a singular subspace or
provide a lower singular-value bound.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The finite coefficient space has one `m`-vector for the output field and
one for each of the `r` hidden-response fields. -/
theorem finrank_initialAmplitudeCoefficientPair (m r : ℕ) :
    Module.finrank ℝ (InitialAmplitudeCoefficientPair m r) = m * (r + 1) := by
  calc
    Module.finrank ℝ (InitialAmplitudeCoefficientPair m r) =
        Module.finrank ℝ (Fin m → ℝ) + Module.finrank ℝ (Fin r → Fin m → ℝ) :=
      Module.finrank_prod
    _ = m + r * m := by
      rw [Module.finrank_pi, Module.finrank_pi_fintype]
      simp
    _ = m * (r + 1) := by
      simp [Nat.mul_succ, Nat.mul_comm, Nat.add_comm]

/-- Every deterministic finite analysis of the initialized amplitude fields
has rank at most its `m * (r + 1)` Euclidean output coordinates. -/
theorem finrank_range_initialAmplitudeCoefficientPairLinearMap {n r m : ℕ}
    (e : NonAmplitudeEnvironment n r)
    (outputTests : Fin m → Lp ℝ 2 normalizedIntervalMeasure)
    (responseTests : Fin r → Fin m → Lp ℝ 2 normalizedIntervalMeasure) :
    Module.finrank ℝ
        (LinearMap.range (initialAmplitudeCoefficientPairLinearMap e outputTests responseTests)) ≤
      m * (r + 1) := by
  calc
    Module.finrank ℝ
        (LinearMap.range (initialAmplitudeCoefficientPairLinearMap e outputTests responseTests)) ≤
        Module.finrank ℝ (InitialAmplitudeCoefficientPair m r) :=
      Submodule.finrank_le _
    _ = m * (r + 1) := finrank_initialAmplitudeCoefficientPair m r

end

end MMNNTrain
