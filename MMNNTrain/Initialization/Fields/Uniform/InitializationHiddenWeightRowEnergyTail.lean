import MMNNTrain.Initialization.Compression.Taylor.InitializationHiddenTaylorFixedOrderTail
import MMNNTrain.Initialization.EntryEvent.InitializationTrainableTails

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

/-- A deterministic row-energy exceedance forces at least one coordinate to
exceed the square-root average threshold.  This elementary reduction is the
economic route to an exponential (with a finite-width prefactor) tail without
building a chi-square MGF library. -/
theorem hiddenWeightRowEnergyTailEvent_subset_iUnion_hiddenWeightAbsTailEvent
    (n r : ℕ) (hn : n ≠ 0) (i : Fin r) {τ : ℝ} (hτ : 0 ≤ τ) :
    hiddenWeightRowEnergyTailEvent n r i τ ⊆
      ⋃ j : Fin n, hiddenWeightAbsTailEvent n r i j
        (Real.sqrt (τ / (n : ℝ))) := by
  intro z hz
  change τ ≤ ∑ j, z (.hiddenWeight i j : InitializationCoordinate n r) ^ 2 at hz
  by_contra hcover
  simp only [Set.mem_iUnion, hiddenWeightAbsTailEvent, Set.mem_ofPred_eq] at hcover
  push Not at hcover
  have hnPos : 0 < n := Nat.pos_of_ne_zero hn
  let j0 : Fin n := ⟨0, hnPos⟩
  have huniv : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨j0, Finset.mem_univ _⟩
  have hdiv_nonneg : 0 ≤ τ / (n : ℝ) :=
    div_nonneg hτ (Nat.cast_nonneg n)
  have hcoordinate_lt : ∀ j : Fin n,
      |z (.hiddenWeight i j : InitializationCoordinate n r)| <
        Real.sqrt (τ / (n : ℝ)) := by
    intro j
    exact hcover j
  have hsquare_lt : ∀ j : Fin n,
      z (.hiddenWeight i j : InitializationCoordinate n r) ^ 2 < τ / (n : ℝ) := by
    intro j
    calc
      z (.hiddenWeight i j : InitializationCoordinate n r) ^ 2 =
          |z (.hiddenWeight i j : InitializationCoordinate n r)| ^ 2 := by
            symm
            exact sq_abs _
      _ < Real.sqrt (τ / (n : ℝ)) ^ 2 :=
        (sq_lt_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mpr (hcoordinate_lt j)
      _ = τ / (n : ℝ) := Real.sq_sqrt hdiv_nonneg
  have hsum_lt :
      (∑ j, z (.hiddenWeight i j : InitializationCoordinate n r) ^ 2) <
        ∑ _j : Fin n, τ / (n : ℝ) :=
    Finset.sum_lt_sum_of_nonempty huniv fun j _ => hsquare_lt j
  have hsum_const : (∑ _j : Fin n, τ / (n : ℝ)) = τ := by
    have hnReal : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp
  exact (not_lt_of_ge hz) (by simpa only [hsum_const] using hsum_lt)

/-- An exponential finite-union tail for the squared Euclidean energy of one
initialized hidden-weight row.  The exponent is the standard coordinate
Gaussian exponent at the square-root average threshold; the only price is the
literal finite sum over the `n` coordinates. -/
theorem initialization_hiddenWeight_row_energy_tail_measureReal_le_coordinate_union
    (n r : ℕ) (hn : n ≠ 0) (i : Fin r) {τ : ℝ} (hτ : 0 ≤ τ) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (hiddenWeightRowEnergyTailEvent n r i τ) ≤
      ∑ _j : Fin n, 2 * Real.exp
        (-Real.sqrt (τ / (n : ℝ)) ^ 2 /
          (2 * (trainableVariance n : ℝ))) := by
  calc
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        (hiddenWeightRowEnergyTailEvent n r i τ) ≤
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real
          (⋃ j : Fin n, hiddenWeightAbsTailEvent n r i j
            (Real.sqrt (τ / (n : ℝ)))) :=
      measureReal_mono
        (hiddenWeightRowEnergyTailEvent_subset_iUnion_hiddenWeightAbsTailEvent
          n r hn i hτ)
    _ ≤ ∑ j : Fin n, (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real
          (hiddenWeightAbsTailEvent n r i j (Real.sqrt (τ / (n : ℝ)))) :=
      measureReal_iUnion_fintype_le (fun j : Fin n =>
        hiddenWeightAbsTailEvent n r i j (Real.sqrt (τ / (n : ℝ))) )
    _ ≤ ∑ _j : Fin n, 2 * Real.exp
        (-Real.sqrt (τ / (n : ℝ)) ^ 2 /
          (2 * (trainableVariance n : ℝ))) := by
      apply Finset.sum_le_sum
      intro j _
      exact initialization_hiddenWeight_absTail_measure_le n r i j (Real.sqrt_nonneg _)

/-- With the manuscript's variance normalization, the finite-union row-energy
tail has the explicit exponential form `2 n exp (-3 τ / 2)`.  This avoids a
separate chi-square calculation while retaining the useful exponential
dependence on the row-energy threshold. -/
theorem initialization_hiddenWeight_row_energy_tail_measureReal_le_two_mul_n_mul_exp
    (n r : ℕ) (hn : n ≠ 0) (i : Fin r) {τ : ℝ} (hτ : 0 ≤ τ) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (hiddenWeightRowEnergyTailEvent n r i τ) ≤
      2 * (n : ℝ) * Real.exp (-(3 * τ / 2)) := by
  have hnReal : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hdiv_nonneg : 0 ≤ τ / (n : ℝ) :=
    div_nonneg hτ (Nat.cast_nonneg n)
  have hexponent :
      -Real.sqrt (τ / (n : ℝ)) ^ 2 /
          (2 * (trainableVariance n : ℝ)) = -(3 * τ / 2) := by
    rw [Real.sq_sqrt hdiv_nonneg, trainableVariance_coe]
    field_simp
  calc
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        (hiddenWeightRowEnergyTailEvent n r i τ) ≤
        ∑ _j : Fin n, 2 * Real.exp
          (-Real.sqrt (τ / (n : ℝ)) ^ 2 /
            (2 * (trainableVariance n : ℝ))) :=
      initialization_hiddenWeight_row_energy_tail_measureReal_le_coordinate_union
        n r hn i hτ
    _ = ∑ _j : Fin n, 2 * Real.exp (-(3 * τ / 2)) := by
      simp only [hexponent]
    _ = 2 * (n : ℝ) * Real.exp (-(3 * τ / 2)) := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      ring

end

end MMNNTrain
