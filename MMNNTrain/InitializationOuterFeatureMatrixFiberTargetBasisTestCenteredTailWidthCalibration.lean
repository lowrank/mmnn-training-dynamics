import MMNNTrain.InitializationOuterFeatureMatrixFiberTargetBasisTestCenteredTailExplicit
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
Width calibration for the exact centered bounded target-test tail.
-/

namespace MMNNTrain

open Filter MeasureTheory ProbabilityTheory Topology

noncomputable section

namespace RealTrigPolynomial

/-- For every positive tolerance, some nonzero width makes the explicit
centered four-entry Hoeffding charge smaller than that tolerance. -/
theorem exists_width_targetBasisTestCenteredTail_charge_lt
    (target : RealTrigPolynomial) {epsilon q : ℝ} (hepsilon : 0 < epsilon)
    (hq : 0 < q) :
    ∃ n : ℕ, n ≠ 0 ∧
      8 * Real.exp (-epsilon ^ 2 /
        (2 * (target.centeredTargetL2BasisRepresentativeEnvelope ^ 4 / (n : ℝ)))) < q := by
  let C := target.centeredTargetL2BasisRepresentativeEnvelope
  have hC : 0 < C := by
    dsimp only [C]
    exact target.centeredTargetL2BasisRepresentativeEnvelope_pos
  let a : ℝ := epsilon ^ 2 / (2 * C ^ 4)
  have ha : 0 < a := by
    dsimp only [a]
    positivity
  have htend : Filter.Tendsto (fun n : ℕ ↦
      8 * Real.exp (-(a * (n : ℝ))) ) Filter.atTop (𝓝 0) := by
    have hlinear : Filter.Tendsto (fun n : ℕ ↦ a * (n : ℝ))
        Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop ha
    have hraw : Filter.Tendsto (fun n : ℕ ↦ Real.exp (-(a * (n : ℝ))))
        Filter.atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hlinear
    simpa only [mul_zero] using
      (tendsto_const_nhds.mul hraw : Filter.Tendsto (fun n : ℕ ↦
        (8 : ℝ) * Real.exp (-(a * (n : ℝ)))) Filter.atTop (𝓝 ((8 : ℝ) * 0)))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (htend.eventually (Iio_mem_nhds hq))
  let n := max N 1
  have hnpos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right _ _)
  have hnReal : (n : ℝ) ≠ 0 := by exact_mod_cast hnpos.ne'
  have hCpow : C ^ 4 ≠ 0 := pow_ne_zero _ hC.ne'
  have hexponent :
      -epsilon ^ 2 / (2 * (C ^ 4 / (n : ℝ))) = -(a * (n : ℝ)) := by
    dsimp only [a]
    field_simp
  refine ⟨n, hnpos.ne', ?_⟩
  change 8 * Real.exp (-epsilon ^ 2 / (2 * (C ^ 4 / (n : ℝ)))) < q
  rw [hexponent]
  exact hN n (Nat.le_max_left _ _)

/-- The initialized centered target-test event itself has arbitrarily small
failure probability after increasing width. -/
theorem exists_width_measureReal_initializationOuterFeatureMatrixFiberTargetBasisTestCenteredTail_lt
    (target : RealTrigPolynomial) (r : ℕ) {epsilon q : ℝ} (hepsilon : 0 < epsilon)
    (hq : 0 < q) :
    ∃ n : ℕ, 0 < n ∧
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationOuterFeatureMatrixFiberTargetBasisTestCenteredTailEvent target n r epsilon) < q := by
  obtain ⟨n, hn, hcharge⟩ :=
    exists_width_targetBasisTestCenteredTail_charge_lt target hepsilon hq
  refine ⟨n, Nat.pos_of_ne_zero hn, ?_⟩
  exact lt_of_le_of_lt
    (measureReal_initializationOuterFeatureMatrixFiberTargetBasisTestCenteredTail_le_explicit
      target hn hepsilon.le) hcharge

end RealTrigPolynomial

end

end MMNNTrain
