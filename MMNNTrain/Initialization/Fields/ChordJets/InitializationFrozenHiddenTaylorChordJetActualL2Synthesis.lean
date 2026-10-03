import MMNNTrain.Initialization.Fields.ChordJets.InitializationChordJetGaussianHilbertSynthesis
import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetSmoothField
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightNormalFlatGaussianLaw
import MMNNTrain.Initialization.Fields.ChordJets.InitializationChordJetActualNormalTensorBridge
import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Concrete L² synthesis of the frozen chord-jet chart

The target is the finite Hilbert sum of scalar `L²` spaces on the normalized
two-endpoint chart, one for each jet and output coordinate.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

private abbrev chordChartMeasure : Measure (ℝ × ℝ) :=
  normalizedIntervalMeasure.prod normalizedIntervalMeasure

/-- The actual chart `L²` target, indexed by jet and output coordinate. -/
abbrev FrozenChordJetChartL2 (r : ℕ) :=
  PiLp 2 (fun _ : Fin 10 × Fin r ↦ Lp ℝ 2 chordChartMeasure)

private theorem chordChartMeasure_finite : IsFiniteMeasure chordChartMeasure := by
  let _ : IsFiniteMeasure normalizedIntervalMeasure :=
    ⟨by rw [normalizedIntervalMeasure_univ]; norm_num⟩
  infer_instance

/-- Each actual coefficient field is square integrable on the product chart. -/
private theorem frozenChordJetCoefficient_memLp
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target) (k : Fin n) (j : Fin 10) :
    MemLp (frozenHiddenTaylorChordCoefficientField (M := M) fixed e A target k j)
      2 chordChartMeasure := by
  let _ : IsFiniteMeasure chordChartMeasure := chordChartMeasure_finite
  let C := frozenChordJetChartCoefficientBudget (M := M) e A target htarget
  have hC : 0 ≤ C := by
    dsimp [C, frozenChordJetChartCoefficientBudget]
    positivity
  have hsquare (p : ℝ × ℝ) :
      (frozenHiddenTaylorChordCoefficientField (M := M) fixed e A target k j p) ^ 2 ≤ C := by
    let d : Fin 10 → Fin n → ℝ := fun j k ↦
      frozenHiddenTaylorChordCoefficientField (M := M) fixed e A target k j p
    have hj : d j k ^ 2 ≤ ∑ k' : Fin n, d j k' ^ 2 :=
      Finset.single_le_sum (fun k' _ ↦ sq_nonneg (d j k')) (Finset.mem_univ k)
    have hsum : (∑ k' : Fin n, d j k' ^ 2) ≤
        ∑ j' : Fin 10, ∑ k' : Fin n, d j' k' ^ 2 :=
      Finset.single_le_sum
        (fun j' _ ↦ Finset.sum_nonneg fun k' _ ↦ sq_nonneg (d j' k'))
        (Finset.mem_univ j)
    exact (hj.trans hsum).trans
      (frozenHiddenTaylorChordJetCoefficient_energy_le fixed hn hfrequency
        e A target htarget p.1 p.2)
  apply MemLp.of_bound
    ((continuous_frozenHiddenTaylorChordJetCoefficient_chart
      fixed e A target htarget j k).aestronglyMeasurable) (Real.sqrt C)
  filter_upwards with p
  rw [Real.norm_eq_abs]
  exact (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    (by rw [sq_abs, Real.sq_sqrt hC]; exact hsquare p)

/-- The coefficient as an element of scalar `L²` on the chart. -/
def frozenChordJetCoefficientL2
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target) (k : Fin n) (j : Fin 10) :
    Lp ℝ 2 chordChartMeasure :=
  (frozenChordJetCoefficient_memLp fixed hn hfrequency e A target htarget k j).toLp
    (frozenHiddenTaylorChordCoefficientField (M := M) fixed e A target k j)

/-- The scalar column component has its literal chart square-integral norm. -/
theorem norm_frozenChordJetCoefficientL2_sq_eq_integral
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target) (k : Fin n) (j : Fin 10) :
    ‖frozenChordJetCoefficientL2 (M := M) fixed hn hfrequency e A target htarget k j‖ ^ 2 =
      ∫ p : ℝ × ℝ,
        frozenHiddenTaylorChordCoefficientField (M := M) fixed e A target k j p ^ 2
        ∂chordChartMeasure := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(frozenChordJetCoefficient_memLp
    fixed hn hfrequency e A target htarget k j).coeFn_toLp] with p hp
  change inner ℝ
    (((frozenChordJetCoefficient_memLp
      fixed hn hfrequency e A target htarget k j).toLp
        (frozenHiddenTaylorChordCoefficientField (M := M) fixed e A target k j)) p)
    (((frozenChordJetCoefficient_memLp
      fixed hn hfrequency e A target htarget k j).toLp
        (frozenHiddenTaylorChordCoefficientField (M := M) fixed e A target k j)) p) = _
  rw [hp, Real.inner_apply]
  ring

/-- The `k,i` source column places each jet coefficient in output coordinate
`i` of the chart `L²` target. -/
def frozenChordJetChartColumn
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target) (k : Fin n) (i : Fin r) :
    FrozenChordJetChartL2 r :=
  WithLp.toLp 2 (fun p : Fin 10 × Fin r ↦
    if p.2 = i then
      frozenChordJetCoefficientL2 (M := M) fixed hn hfrequency e A target htarget k p.1
    else 0)

/-- The squared norm of one output-basis column is the sum of its ten
scalar chart `L²` energies. -/
theorem norm_frozenChordJetChartColumn_sq
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target) (k : Fin n) (i : Fin r) :
    ‖frozenChordJetChartColumn (M := M) fixed hn hfrequency e A target htarget k i‖ ^ 2 =
      ∑ j : Fin 10,
        ‖frozenChordJetCoefficientL2 (M := M)
          fixed hn hfrequency e A target htarget k j‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  change (∑ p : Fin 10 × Fin r,
    ‖(if p.2 = i then frozenChordJetCoefficientL2 (M := M)
      fixed hn hfrequency e A target htarget k p.1 else 0)‖ ^ 2) = _
  rw [← Finset.univ_product_univ, Finset.sum_product]
  congr 1
  funext j
  classical
  simp only [apply_ite, norm_zero, ite_pow, zero_pow (by norm_num : 2 ≠ 0)]
  simp

/-- The finite linear synthesis whose columns are the actual coefficient
fields placed in an output-coordinate basis. -/
def frozenChordJetChartSynthesis
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target) :
    EuclideanSpace ℝ (Fin n × Fin r) →L[ℝ] FrozenChordJetChartL2 r := by
  let L : EuclideanSpace ℝ (Fin n × Fin r) →ₗ[ℝ] FrozenChordJetChartL2 r :=
    { toFun := fun x ↦ ∑ p : Fin n × Fin r,
        x p • frozenChordJetChartColumn (M := M)
          fixed hn hfrequency e A target htarget p.1 p.2
      map_add' := by
        intro x y
        simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul, smul_smul,
          Finset.smul_sum] }
  exact ContinuousLinearMap.mk L L.continuous_of_finiteDimensional

/-- A source basis vector maps to the corresponding concrete chart column. -/
theorem frozenChordJetChartSynthesis_basis
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target) (k : Fin n) (i : Fin r) :
    frozenChordJetChartSynthesis (M := M) fixed hn hfrequency e A target htarget
        (EuclideanSpace.basisFun (Fin n × Fin r) ℝ (k, i)) =
      frozenChordJetChartColumn (M := M) fixed hn hfrequency e A target htarget k i := by
  change (∑ p : Fin n × Fin r,
    (EuclideanSpace.basisFun (Fin n × Fin r) ℝ (k, i)) p •
      frozenChordJetChartColumn (M := M)
        fixed hn hfrequency e A target htarget p.1 p.2) = _
  classical
  simp [EuclideanSpace.basisFun_apply, PiLp.single_apply]

/-- At each jet and output coordinate, the concrete chart synthesis is the
finite sum of actual scalar coefficient `L²` sections. -/
theorem frozenChordJetChartSynthesis_apply_coordinate
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target)
    (x : EuclideanSpace ℝ (Fin n × Fin r)) (j : Fin 10) (i : Fin r) :
    frozenChordJetChartSynthesis (M := M) fixed hn hfrequency e A target htarget x (j, i) =
      ∑ k : Fin n, x (k, i) •
        frozenChordJetCoefficientL2 (M := M) fixed hn hfrequency
          e A target htarget k j := by
  change (∑ p : Fin n × Fin r,
    x p • frozenChordJetChartColumn (M := M)
      fixed hn hfrequency e A target htarget p.1 p.2) (j, i) = _
  rw [← Finset.univ_product_univ, Finset.sum_product]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
    frozenChordJetChartColumn]
  congr 1
  funext k
  classical
  simp

/-- Synthesizing the selected normal projection is the same as projecting
the output coordinate of every scalar `L²` jet field. -/
theorem frozenChordJetChartSynthesis_normalFlatMap_coordinate
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target)
    (x : EuclideanSpace ℝ (Fin n × Fin r)) (j : Fin 10) (i : Fin r) :
    frozenChordJetChartSynthesis (M := M) fixed hn hfrequency e A target htarget
        (outerWeightMatrixEuclideanCoordinates n r (outerWeightNormalFlatMap n r M e x))
        (j, i) =
      ∑ h : Fin r,
        outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M e i h •
          frozenChordJetChartSynthesis (M := M)
            fixed hn hfrequency e A target htarget x (j, h) := by
  rw [frozenChordJetChartSynthesis_apply_coordinate]
  simp_rw [frozenChordJetChartSynthesis_apply_coordinate]
  change (∑ k : Fin n,
    (∑ h : Fin r,
      outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M e i h *
        x (k, h)) •
      frozenChordJetCoefficientL2 (M := M) fixed hn hfrequency e A target htarget k j) =
    ∑ h : Fin r,
      outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M e i h •
        ∑ k : Fin n, x (k, h) •
          frozenChordJetCoefficientL2 (M := M) fixed hn hfrequency e A target htarget k j
  simp_rw [Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  simp only [Finset.smul_sum]

/-- The complete source-column energy is exactly `r` times the integral of
the ten-component coefficient energy. The factor counts output basis vectors. -/
theorem frozenChordJetChartSynthesis_columnEnergy_eq
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target) :
    (∑ q : Fin n × Fin r,
      ‖frozenChordJetChartSynthesis (M := M) fixed hn hfrequency e A target htarget
        (EuclideanSpace.basisFun (Fin n × Fin r) ℝ q)‖ ^ 2) =
      (r : ℝ) * frozenChordJetChartCoefficientEnergy (M := M) fixed e A target := by
  let f : Fin 10 → Fin n → ℝ × ℝ → ℝ := fun j k p ↦
    frozenHiddenTaylorChordCoefficientField (M := M) fixed e A target k j p
  have hint (j : Fin 10) (k : Fin n) :
      Integrable (fun p : ℝ × ℝ ↦ f j k p ^ 2) chordChartMeasure :=
    (frozenChordJetCoefficient_memLp fixed hn hfrequency e A target htarget k j).integrable_sq
  simp_rw [show ∀ q : Fin n × Fin r,
    frozenChordJetChartSynthesis (M := M) fixed hn hfrequency e A target htarget
      (EuclideanSpace.basisFun (Fin n × Fin r) ℝ q) =
    frozenChordJetChartColumn (M := M) fixed hn hfrequency e A target htarget q.1 q.2
    from fun q ↦ frozenChordJetChartSynthesis_basis
      fixed hn hfrequency e A target htarget q.1 q.2]
  simp_rw [norm_frozenChordJetChartColumn_sq,
    norm_frozenChordJetCoefficientL2_sq_eq_integral]
  rw [← Finset.univ_product_univ, Finset.sum_product]
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum, Finset.sum_comm]
  unfold frozenChordJetChartCoefficientEnergy
  congr 1
  rw [integral_finsetSum]
  · congr 1
    funext j
    rw [integral_finsetSum]
    · rfl
    · intro k _
      exact hint j k
  · intro j _
    exact integrable_finsetSum _ fun k _ ↦ hint j k

/-- The finite-rank covariance trace of the synthesized output-row chart
field, computed from the squared norms of its source columns. -/
def frozenChordJetChartSynthesisCovarianceTrace
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target) : ℝ :=
  (outerWeightVariance r : ℝ) *
    ∑ q : Fin n × Fin r,
      ‖frozenChordJetChartSynthesis (M := M) fixed hn hfrequency e A target htarget
        (EuclideanSpace.basisFun (Fin n × Fin r) ℝ q)‖ ^ 2

/-- The actual finite-rank covariance trace is exactly one third of the
integrated coefficient energy: the row variance cancels the `r` columns. -/
theorem frozenChordJetChartSynthesisCovarianceTrace_eq
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n) (hr : 0 < r)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target) :
    frozenChordJetChartSynthesisCovarianceTrace
      (M := M) fixed hn hfrequency e A target htarget =
        frozenChordJetChartCoefficientEnergy (M := M) fixed e A target / 3 := by
  rw [frozenChordJetChartSynthesisCovarianceTrace,
    frozenChordJetChartSynthesis_columnEnergy_eq, outerWeightVariance_coe]
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hr)
  field_simp

/-- The concrete chart covariance trace obeys the width-free frozen
coefficient-energy budget. -/
theorem frozenChordJetChartSynthesisCovarianceTrace_le_budget
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n) (hr : 0 < r)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target) :
    frozenChordJetChartSynthesisCovarianceTrace
      (M := M) fixed hn hfrequency e A target htarget ≤
        frozenChordJetChartCoefficientBudget (M := M) e A target htarget / 3 := by
  rw [frozenChordJetChartSynthesisCovarianceTrace_eq fixed hn hr hfrequency
    e A target htarget]
  exact div_le_div_of_nonneg_right
    (integral_frozenHiddenTaylorChordJetCoefficient_energy_le_of_frequency
      fixed hn hfrequency e A target htarget) (by norm_num)

#print axioms frozenChordJetChartSynthesis_columnEnergy_eq
#print axioms frozenChordJetChartSynthesis_normalFlatMap_coordinate
#print axioms frozenChordJetChartSynthesisCovarianceTrace_eq
#print axioms frozenChordJetChartSynthesisCovarianceTrace_le_budget

end

end MMNNTrain
