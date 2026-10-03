import MMNNTrain.Model.Operators.FiniteSourceRidgeQuadraticSpectral

/-!
# A trace-controlled norm tail for finite Gaussian synthesis

The zero covariance map in the existing ridge-energy Chernoff theorem
majorizes the ordinary squared norm. This avoids a second spectral proof.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real

noncomputable section

/-- A variable Hilbert--Schmidt budget gives the norm tail needed for a
finite Gaussian field with non-unit covariance trace, such as the surrogate
Sobolev field in the manuscript. -/
theorem measureReal_norm_sq_standardizedOutputAmplitude_synthesis_ge_exp_of_hsBound
    {n r : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (S : InitialAmplitudeEuclideanSpace n →L[ℝ] H) (hn : n ≠ 0)
    {traceBound c : ℝ} (hc : 0 ≤ c)
    (hS : ∑ k : Fin n, ‖S (EuclideanSpace.basisFun (Fin n) ℝ k)‖ ^ 2 ≤ traceBound)
    (hhalf : c * traceBound / 3 ≤ 1 / 2) (threshold : ℝ) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      {z | threshold ≤
        ‖S (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ^ 2} ≤
      Real.exp (-(c * threshold / 2) + c * traceBound / 3) := by
  let T : InitialAmplitudeEuclideanSpace n →L[ℝ] H := 0
  have htrace :
      (finiteSourceCovarianceResolventQuadraticMatrix T S 1 (by norm_num)).trace ≤
        traceBound := by
    have h := finiteSourceCovarianceResolventQuadraticMatrix_trace_le_hilbertSchmidt_sq_div
      T S (by norm_num : (0 : ℝ) < 1)
    rw [euclideanBasisHilbertSchmidtNorm_sq] at h
    have h' : (finiteSourceCovarianceResolventQuadraticMatrix T S 1
        (by norm_num)).trace ≤
        ∑ k : Fin n, ‖S (EuclideanSpace.basisFun (Fin n) ℝ k)‖ ^ 2 := by
      simpa only [div_one] using h
    exact h'.trans hS
  have henergy := measureReal_finiteSourceCovarianceResolventEnergy_ge_exp_trace_of_half_domain
    (r := r) T S (by norm_num : (0 : ℝ) < 1) threshold c traceBound hn hc htrace hhalf
  have hresolvent : finiteRankCovarianceResolvent T 1 (by norm_num) =
      ContinuousLinearMap.id ℝ H := by
    have hshift : finiteRankCovarianceShift T 1 = ContinuousLinearMap.id ℝ H := by
      ext y
      simp [T, finiteRankCovarianceShift]
    have h := finiteRankCovarianceShift_mul_resolvent T (by norm_num : (0 : ℝ) < 1)
    rw [hshift] at h
    apply ContinuousLinearMap.ext
    intro y
    have hy := congrArg (fun R : H →L[ℝ] H ↦ R y) h
    simpa only [mul_apply_eq_comp, ContinuousLinearMap.id_apply,
      one_apply_eq_self] using hy
  have hsubset :
      {z | threshold ≤
        ‖S (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ^ 2} ⊆
      {z | threshold ≤ inner ℝ
        (finiteRankCovarianceResolvent T 1 (by norm_num)
          (S (initializationStandardizedOutputAmplitudeEuclideanVector n r z)))
          (S (initializationStandardizedOutputAmplitudeEuclideanVector n r z))} := by
    intro z hz
    simpa only [hresolvent, ContinuousLinearMap.id_apply,
      real_inner_self_eq_norm_sq] using hz
  exact (measureReal_mono hsubset).trans henergy

#print axioms measureReal_norm_sq_standardizedOutputAmplitude_synthesis_ge_exp_of_hsBound

/-- A finite Gaussian synthesis with Hilbert--Schmidt mass at most one has
a width-independent exponential tail for its squared norm. -/
theorem measureReal_norm_sq_standardizedOutputAmplitude_synthesis_ge_exp
    {n r : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (S : InitialAmplitudeEuclideanSpace n →L[ℝ] H) (hn : n ≠ 0)
    (hS : ∑ k : Fin n, ‖S (EuclideanSpace.basisFun (Fin n) ℝ k)‖ ^ 2 ≤ 1)
    (threshold : ℝ) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      {z | threshold ≤
        ‖S (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ^ 2} ≤
      Real.exp (-(threshold / 2) + 1 / 3) := by
  simpa only [one_mul] using
    (measureReal_norm_sq_standardizedOutputAmplitude_synthesis_ge_exp_of_hsBound
      (r := r) S hn (traceBound := 1) (c := 1) (by norm_num) hS (by norm_num) threshold)

/-- A logarithmic failure parameter is enough for the norm of any finite
Gaussian synthesis whose Hilbert--Schmidt mass is bounded by `K`. -/
theorem measureReal_norm_sq_standardizedOutputAmplitude_synthesis_ge_exp_neg
    {n r : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (S : InitialAmplitudeEuclideanSpace n →L[ℝ] H) (hn : n ≠ 0)
    {K : ℝ} (hK : 0 < K)
    (hS : ∑ k : Fin n, ‖S (EuclideanSpace.basisFun (Fin n) ℝ k)‖ ^ 2 ≤ K)
    (t : ℝ) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      {z | (4 * K / 3) * (t + 1 / 2) ≤
        ‖S (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ^ 2} ≤
      Real.exp (-t) := by
  let c : ℝ := 3 / (2 * K)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hhalf : c * K / 3 ≤ 1 / 2 := by
    dsimp [c]
    field_simp [ne_of_gt hK]
    norm_num
  have htail :=
    measureReal_norm_sq_standardizedOutputAmplitude_synthesis_ge_exp_of_hsBound
      (r := r) S hn hc hS hhalf ((4 * K / 3) * (t + 1 / 2))
  have hexponent : -(c * ((4 * K / 3) * (t + 1 / 2)) / 2) + c * K / 3 = -t := by
    dsimp [c]
    field_simp [ne_of_gt hK]
    ring
  simpa only [hexponent] using htail

#print axioms measureReal_norm_sq_standardizedOutputAmplitude_synthesis_ge_exp_neg

/-- Explicit failure-budget form of the variable-trace Gaussian norm tail. -/
theorem measureReal_norm_sq_standardizedOutputAmplitude_synthesis_ge_of_failureBudget
    {n r : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (S : InitialAmplitudeEuclideanSpace n →L[ℝ] H) (hn : n ≠ 0)
    {K δ : ℝ} (hK : 0 < K) (hδ : 0 < δ)
    (hS : ∑ k : Fin n, ‖S (EuclideanSpace.basisFun (Fin n) ℝ k)‖ ^ 2 ≤ K) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      {z | (4 * K / 3) * (Real.log δ⁻¹ + 1 / 2) ≤
        ‖S (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ^ 2} ≤ δ := by
  have htail := measureReal_norm_sq_standardizedOutputAmplitude_synthesis_ge_exp_neg
    (r := r) S hn hK hS (Real.log δ⁻¹)
  have hinv : 0 < δ⁻¹ := inv_pos.mpr hδ
  rw [Real.exp_neg, Real.exp_log hinv, inv_inv] at htail
  exact htail

#print axioms measureReal_norm_sq_standardizedOutputAmplitude_synthesis_ge_of_failureBudget

/-- A norm bound for a synthesized field transfers an operator-norm modulus
of its evaluation maps to a pointwise modulus, simultaneously at all pairs
of chart points. -/
theorem abs_sub_gaussianSynthesis_evaluation_le_of_norm_le
    {H X : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [PseudoMetricSpace X]
    (E : X → H →L[ℝ] ℝ) {L R : ℝ} (hL : 0 ≤ L)
    (hE : ∀ p q, ‖E p - E q‖ ≤ L * dist p q)
    {x : H} (hx : ‖x‖ ≤ R) (p q : X) :
    |E p x - E q x| ≤ (L * R) * dist p q := by
  have hpoint := (E p - E q).le_opNorm x
  rw [sub_apply, Real.norm_eq_abs] at hpoint
  calc
    |E p x - E q x| ≤ ‖E p - E q‖ * ‖x‖ := hpoint
    _ ≤ (L * dist p q) * ‖x‖ :=
      mul_le_mul_of_nonneg_right (hE p q) (norm_nonneg x)
    _ ≤ (L * dist p q) * R :=
      mul_le_mul_of_nonneg_left hx (mul_nonneg hL dist_nonneg)
    _ = (L * R) * dist p q := by ring

/-- The Gaussian synthesis norm tail pays for failure of a uniform chart
modulus once the evaluation maps have a deterministic operator-norm modulus.
The field-specific Hilbert--Schmidt and evaluation estimates stay explicit. -/
theorem measureReal_gaussianSynthesis_chartModulus_bad_le
    {n r : ℕ} {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [PseudoMetricSpace X]
    (S : InitialAmplitudeEuclideanSpace n →L[ℝ] H) (hn : n ≠ 0)
    (E : X → H →L[ℝ] ℝ) {K δ L R : ℝ}
    (hK : 0 < K) (hδ : 0 < δ) (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hS : ∑ k : Fin n, ‖S (EuclideanSpace.basisFun (Fin n) ℝ k)‖ ^ 2 ≤ K)
    (hE : ∀ p q, ‖E p - E q‖ ≤ L * dist p q)
    (hR2 : R ^ 2 = (4 * K / 3) * (Real.log δ⁻¹ + 1 / 2)) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      {z | ∃ p q : X, (L * R) * dist p q <
        |E p (S (initializationStandardizedOutputAmplitudeEuclideanVector n r z)) -
          E q (S (initializationStandardizedOutputAmplitudeEuclideanVector n r z))|} ≤ δ := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let T : ℝ := (4 * K / 3) * (Real.log δ⁻¹ + 1 / 2)
  have hsubset :
      {z | ∃ p q : X, (L * R) * dist p q <
        |E p (S (initializationStandardizedOutputAmplitudeEuclideanVector n r z)) -
          E q (S (initializationStandardizedOutputAmplitudeEuclideanVector n r z))|} ⊆
      {z | T ≤ ‖S (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ^ 2} := by
    intro z ⟨p, q, hbad⟩
    by_contra hnot
    have hsquare :
        ‖S (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ^ 2 < R ^ 2 := by
      rw [hR2]
      exact lt_of_not_ge hnot
    have hnorm : ‖S (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ≤ R := by
      nlinarith [norm_nonneg (S (initializationStandardizedOutputAmplitudeEuclideanVector n r z))]
    exact (not_lt_of_ge
      (abs_sub_gaussianSynthesis_evaluation_le_of_norm_le E hL hE hnorm p q)) hbad
  exact (measureReal_mono hsubset).trans
    (by simpa only [T] using
      (measureReal_norm_sq_standardizedOutputAmplitude_synthesis_ge_of_failureBudget
        (r := r) S hn hK hδ hS))

#print axioms measureReal_gaussianSynthesis_chartModulus_bad_le

end

end MMNNTrain
