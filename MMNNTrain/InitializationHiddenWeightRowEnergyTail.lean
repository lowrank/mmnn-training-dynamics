import MMNNTrain.InitializationHiddenTaylorFixedOrderTail

/-!
The exact first-moment bound for the squared Euclidean energy of one
initialized hidden-weight row.

This is only Markov's inequality.  Its `1 / τ` tail is deliberately recorded
separately from the Gaussian concentration needed by the analytic argument:
it is useful for coarse integrability bookkeeping, but it is not a substitute
for exponential row-norm concentration.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The exact second moment of one initialized hidden-weight coordinate. -/
theorem initialization_hiddenWeight_second_moment
    (n r : ℕ) (i : Fin r) (j : Fin n) :
    ∫ z, z (.hiddenWeight i j : InitializationCoordinate n r) ^ 2
      ∂(initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) = (trainableVariance n : ℝ) := by
  have hmean :
      ∫ z, z (.hiddenWeight i j : InitializationCoordinate n r)
        ∂(initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)) = 0 := by
    rw [(initialization_hiddenWeight_hasLaw n r i j).integral_eq]
    simp
  have hvariance :
      Var[Function.eval (.hiddenWeight i j : InitializationCoordinate n r);
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ))] =
        ∫ z, (Function.eval (.hiddenWeight i j : InitializationCoordinate n r) z) ^ 2
          ∂(initializationProbabilitySpace n r :
            Measure (InitializationCoordinate n r → ℝ)) :=
    variance_of_integral_eq_zero (measurable_pi_apply _).aemeasurable hmean
  calc
    ∫ z, z (.hiddenWeight i j : InitializationCoordinate n r) ^ 2
        ∂(initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)) =
        Var[Function.eval (.hiddenWeight i j : InitializationCoordinate n r);
          (initializationProbabilitySpace n r :
            Measure (InitializationCoordinate n r → ℝ))] := hvariance.symm
    _ = Var[id; gaussianReal 0 (trainableVariance n)] :=
      (initialization_hiddenWeight_hasLaw n r i j).variance_eq
    _ = (trainableVariance n : ℝ) := variance_id_gaussianReal

/-- The expected squared Euclidean energy of one initialized hidden-weight
row is exactly `n` times the coordinate variance. -/
theorem initialization_hiddenWeight_row_energy_integral
    (n r : ℕ) (i : Fin r) :
    ∫ z, (∑ j, z (.hiddenWeight i j : InitializationCoordinate n r) ^ 2)
      ∂(initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) =
      (n : ℝ) * (trainableVariance n : ℝ) := by
  rw [integral_finsetSum Finset.univ]
  · simp only [initialization_hiddenWeight_second_moment]
    simp
  · intro j _
    exact (initialization_hiddenWeight_hasSubgaussianMGF n r i j).memLp 2 |>.integrable_sq

/-- The event that one initialized hidden-weight row has squared Euclidean
energy at least `τ`. -/
def hiddenWeightRowEnergyTailEvent (n r : ℕ) (i : Fin r) (τ : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  {z | τ ≤ ∑ j, z (.hiddenWeight i j : InitializationCoordinate n r) ^ 2}

/-- Markov's inequality for the squared energy of one initialized
hidden-weight row.  The resulting polynomial `1 / τ` rate is intentionally
coarse; no exponential concentration is claimed here. -/
theorem initialization_hiddenWeight_row_energy_tail_measureReal_le
    (n r : ℕ) (i : Fin r) {τ : ℝ} (hτ : 0 < τ) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (hiddenWeightRowEnergyTailEvent n r i τ) ≤
      ((n : ℝ) * (trainableVariance n : ℝ)) / τ := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let energy : (InitializationCoordinate n r → ℝ) → ℝ := fun z =>
    ∑ j, z (.hiddenWeight i j : InitializationCoordinate n r) ^ 2
  have henergy_nonneg : 0 ≤ᵐ[μ] energy :=
    Filter.Eventually.of_forall fun z => Finset.sum_nonneg fun j _ => sq_nonneg _
  have henergy_integrable : Integrable energy μ := by
    change Integrable (fun z => ∑ j,
      z (.hiddenWeight i j : InitializationCoordinate n r) ^ 2) μ
    exact integrable_finsetSum Finset.univ fun j _ =>
      (initialization_hiddenWeight_hasSubgaussianMGF n r i j).memLp 2 |>.integrable_sq
  have hmarkov : τ * μ.real {z | τ ≤ energy z} ≤
      (n : ℝ) * (trainableVariance n : ℝ) := by
    calc
      τ * μ.real {z | τ ≤ energy z} ≤ ∫ z, energy z ∂μ :=
        mul_meas_ge_le_integral_of_nonneg henergy_nonneg henergy_integrable τ
      _ = (n : ℝ) * (trainableVariance n : ℝ) :=
        initialization_hiddenWeight_row_energy_integral n r i
  change μ.real {z | τ ≤ energy z} ≤ _
  rw [le_div_iff₀ hτ]
  simpa [mul_comm] using hmarkov

/-- With positive input width, the preceding Markov estimate has the explicit
dimension-free form `1 / (3τ)`.  It remains polynomial, not exponential. -/
theorem initialization_hiddenWeight_row_energy_tail_measureReal_le_one_div_three
    (n r : ℕ) (hn : n ≠ 0) (i : Fin r) {τ : ℝ} (hτ : 0 < τ) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (hiddenWeightRowEnergyTailEvent n r i τ) ≤ 1 / (3 * τ) := by
  calc
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        (hiddenWeightRowEnergyTailEvent n r i τ) ≤
        ((n : ℝ) * (trainableVariance n : ℝ)) / τ :=
      initialization_hiddenWeight_row_energy_tail_measureReal_le n r i hτ
    _ = 1 / (3 * τ) := by
      rw [trainableVariance_coe]
      have hnReal : (n : ℝ) ≠ 0 := by exact_mod_cast hn
      field_simp

end

end MMNNTrain
