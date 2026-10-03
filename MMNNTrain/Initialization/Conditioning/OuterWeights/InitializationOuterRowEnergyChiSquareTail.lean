import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterRowFourthEnvironmentEvent
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightProjectedEnergyChiSquare
import MMNNTrain.Dynamics.Schedules.LogarithmicHiddenRankTailRate

/-!
# Chi-square concentration of initialized outer-row norm

Unlike the coordinate-union tail, the product Gaussian Laplace transform has
an exponent proportional to hidden rank at the fixed row-energy level one.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

private theorem outerRowCoordinates_iIndepFun (n r : ℕ) (k : Fin n) :
    iIndepFun (fun i z => z (.outerWeight k i : InitializationCoordinate n r))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  exact (initialization_iIndepFun n r).precomp
    (g := fun i : Fin r => (InitializationCoordinate.outerWeight k i))
    (by intro i j h; cases h; rfl)

/-- Exact chi-square Laplace transform of the squared radius of one initialized
outer-weight row. -/
theorem initializationOuterWeightRowEnergy_integral_exp_div_two
    (n r : ℕ) (k : Fin n) (c : ℝ)
    (hcv : c * (outerWeightVariance r : ℝ) < 1) :
    ∫ z, Real.exp (c * (∑ i : Fin r,
      z (.outerWeight k i : InitializationCoordinate n r) ^ 2) / 2)
      ∂(initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) =
      (Real.sqrt (1 - c * (outerWeightVariance r : ℝ)))⁻¹ ^ r := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X : Fin r → (InitializationCoordinate n r → ℝ) → ℝ :=
    fun i z => z (.outerWeight k i)
  let Q : Fin r → (InitializationCoordinate n r → ℝ) → ℝ :=
    fun i z => c * (X i z) ^ 2 / 2
  have hX : iIndepFun X μ := outerRowCoordinates_iIndepFun n r k
  have hQ : iIndepFun Q μ :=
    hX.comp (fun _ x => c * x ^ 2 / 2) (fun _ => by fun_prop)
  have hY : iIndepFun (fun i z => Real.exp (Q i z)) μ :=
    hQ.comp (fun _ x => Real.exp x) (fun _ => by fun_prop)
  have hYmeas (i : Fin r) : AEStronglyMeasurable
      (fun z => Real.exp (Q i z)) μ := by fun_prop
  have hcoord (i : Fin r) :
      ∫ z, Real.exp (Q i z) ∂μ =
        (Real.sqrt (1 - c * (outerWeightVariance r : ℝ)))⁻¹ := by
    have hlaw := initialization_outerWeight_hasLaw n r k i
    have htransform : AEStronglyMeasurable
        (fun x : ℝ => Real.exp (c * x ^ 2 / 2))
        (gaussianReal 0 (outerWeightVariance r)) := by fun_prop
    calc
      ∫ z, Real.exp (Q i z) ∂μ =
          ∫ x, Real.exp (c * x ^ 2 / 2)
            ∂gaussianReal 0 (outerWeightVariance r) := by
        simpa only [X, Q, μ, Function.comp_apply] using hlaw.integral_comp htransform
      _ = _ := integral_exp_signed_mul_sq_div_two_gaussianReal_zero
        c (outerWeightVariance r) hcv
  have hsum (z : InitializationCoordinate n r → ℝ) :
      ∑ i, Q i z = c * (∑ i : Fin r, z (.outerWeight k i) ^ 2) / 2 := by
    dsimp only [Q, X]
    rw [← Finset.sum_div, ← Finset.mul_sum]
  calc
    ∫ z, Real.exp (c * (∑ i : Fin r, z (.outerWeight k i) ^ 2) / 2) ∂μ =
        ∫ z, ∏ i, Real.exp (Q i z) ∂μ := by
      apply integral_congr_ae
      filter_upwards with z
      rw [← Real.exp_sum, hsum]
    _ = ∏ i, ∫ z, Real.exp (Q i z) ∂μ :=
      hY.integral_fun_prod_eq_prod_integral hYmeas
    _ = _ := by simp_rw [hcoord]; simp

/-- Integrability on the full chi-square Laplace-transform domain. -/
theorem initializationOuterWeightRowEnergy_integrable_exp_div_two
    (n r : ℕ) (k : Fin n) (c : ℝ)
    (hcv : c * (outerWeightVariance r : ℝ) < 1) :
    Integrable (fun z => Real.exp (c * (∑ i : Fin r,
      z (.outerWeight k i : InitializationCoordinate n r) ^ 2) / 2))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X : Fin r → (InitializationCoordinate n r → ℝ) → ℝ :=
    fun i z => z (.outerWeight k i)
  let Q : Fin r → (InitializationCoordinate n r → ℝ) → ℝ :=
    fun i z => c * (X i z) ^ 2 / 2
  have hX : iIndepFun X μ := outerRowCoordinates_iIndepFun n r k
  have hQ : iIndepFun Q μ :=
    hX.comp (fun _ x => c * x ^ 2 / 2) (fun _ => by fun_prop)
  have hQmeas (i : Fin r) : Measurable (Q i) := by
    dsimp [Q, X]
    fun_prop
  have hcoord (i : Fin r) : Integrable (fun z => Real.exp (Q i z)) μ := by
    have hlaw := initialization_outerWeight_hasLaw n r k i
    have hg := integrable_exp_signed_mul_sq_div_two_gaussianReal_zero
      c (outerWeightVariance r) hcv
    rw [← hlaw.map_eq] at hg
    have hc := (integrable_map_measure hg.aestronglyMeasurable hlaw.aemeasurable).mp hg
    change Integrable (fun z => Real.exp (c * z (.outerWeight k i) ^ 2 / 2)) μ at hc
    exact hc
  have hprod := hQ.integrable_exp_mul_sum hQmeas (s := Finset.univ) (t := 1)
    (fun i _ => by simpa using hcoord i)
  have hprod' : Integrable (fun z => Real.exp (∑ i, Q i z)) μ := by
    simpa only [one_mul, Finset.sum_apply] using hprod
  apply hprod'.congr
  filter_upwards with z
  dsimp only [Q, X]
  congr 1
  rw [← Finset.sum_div, ← Finset.mul_sum]

/-- A fixed initialized outer row has a genuinely rank-exponential
level-one squared-norm tail. -/
theorem initialization_outerWeight_rowEnergy_one_measureReal_le_exp_rank
    (n r : ℕ) (hr : r ≠ 0) (k : Fin n) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        (outerWeightRowEnergyTailEvent n r k 1) ≤
      Real.exp (-((r : ℝ) / 8)) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let energy : (InitializationCoordinate n r → ℝ) → ℝ :=
    fun z => ∑ i : Fin r, z (.outerWeight k i) ^ 2
  let c : ℝ := 9 * (r : ℝ) / 4
  have hrpos : 0 < (r : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hcv : c * (outerWeightVariance r : ℝ) < 1 := by
    dsimp [c]
    rw [outerWeightVariance_coe]
    field_simp
    norm_num
  have hmgf := initializationOuterWeightRowEnergy_integral_exp_div_two n r k c hcv
  have hintegrable := initializationOuterWeightRowEnergy_integrable_exp_div_two n r k c hcv
  have htail : μ.real {z | 1 ≤ energy z} ≤
      Real.exp (-(c / 2)) *
        (Real.sqrt (1 - c * (outerWeightVariance r : ℝ)))⁻¹ ^ r := by
    have hm : mgf energy μ (c / 2) =
        (Real.sqrt (1 - c * (outerWeightVariance r : ℝ)))⁻¹ ^ r := by
      unfold mgf
      convert hmgf using 1
      apply integral_congr_ae
      filter_upwards with z
      congr 1
      ring
    have hi : Integrable (fun z => Real.exp ((c / 2) * energy z)) μ := by
      convert hintegrable using 1
      funext z
      congr 1
      ring
    calc
      μ.real {z | 1 ≤ energy z} ≤ Real.exp (-(c / 2) * 1) * mgf energy μ (c / 2) :=
        measure_ge_le_exp_mul_mgf 1 (by positivity) hi
      _ = _ := by rw [hm]; ring
  have hfactor :
      (Real.sqrt (1 - c * (outerWeightVariance r : ℝ)))⁻¹ = 2 := by
    dsimp [c]
    rw [outerWeightVariance_coe]
    field_simp
    norm_num
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hpow : (2 : ℝ) ^ r ≤ Real.exp (r : ℝ) := by
    calc
      (2 : ℝ) ^ r ≤ (Real.exp 1) ^ r :=
        pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) htwo r
      _ = Real.exp (r : ℝ) := by
        rw [← Real.exp_nat_mul]
        ring
  change μ.real {z | 1 ≤ energy z} ≤ _
  calc
    μ.real {z | 1 ≤ energy z} ≤ Real.exp (-(c / 2)) * (2 : ℝ) ^ r := by
      simpa only [hfactor] using htail
    _ ≤ Real.exp (-(c / 2)) * Real.exp (r : ℝ) :=
      mul_le_mul_of_nonneg_left hpow (Real.exp_nonneg _)
    _ = Real.exp (-((r : ℝ) / 8)) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [c]
      ring

/-- All initialized outer rows satisfy the same rank-exponential tail after
a finite union over output rows. -/
theorem initialization_allOuterWeight_rowEnergy_one_measureReal_le_n_mul_exp_rank
    (n r : ℕ) (hr : r ≠ 0) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        (allOuterWeightRowEnergyTailEvent n r 1) ≤
      (n : ℝ) * Real.exp (-((r : ℝ) / 8)) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  calc
    μ.real (allOuterWeightRowEnergyTailEvent n r 1) ≤
        ∑ k : Fin n, μ.real (outerWeightRowEnergyTailEvent n r k 1) := by
      exact measureReal_iUnion_fintype_le _
    _ ≤ ∑ _k : Fin n, Real.exp (-((r : ℝ) / 8)) := by
      apply Finset.sum_le_sum
      intro k _
      exact initialization_outerWeight_rowEnergy_one_measureReal_le_exp_rank n r hr k
    _ = (n : ℝ) * Real.exp (-((r : ℝ) / 8)) := by
      simp [Finset.sum_const, nsmul_eq_mul]

/-- At the manuscript logarithmic rank, all outer-row squared norms are
below one with inverse-logarithmic failure probability. -/
theorem eventually_allOuterWeight_rowEnergy_one_measureReal_le_inverseLog
    (R D : ℝ) (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
          (allOuterWeightRowEnergyTailEvent n r 1) ≤
        (Real.log (n : ℝ)) ^ (-D) := by
  have hrate :=
    eventually_natCast_pow_mul_exp_neg_logarithmicHiddenRank_lt_logarithmicTailTolerance
      hR 1 (1 / 8 : ℝ) D 1 (by norm_num) (by norm_num) hD
  have hrank : ∀ᶠ n : ℕ in atTop, 0 < logarithmicHiddenRank R n :=
    (tendsto_logarithmicHiddenRank_atTop (by linarith : 0 < R)).eventually
      (eventually_gt_atTop 0)
  filter_upwards [hrate, hrank] with n hrate hrank
  let r := logarithmicHiddenRank R n
  calc
    (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
          (allOuterWeightRowEnergyTailEvent n r 1) ≤
        (n : ℝ) * Real.exp (-((r : ℝ) / 8)) :=
      initialization_allOuterWeight_rowEnergy_one_measureReal_le_n_mul_exp_rank
        n r (Nat.ne_of_gt hrank)
    _ ≤ (Real.log (n : ℝ)) ^ (-D) := by
      simpa only [r, logarithmicTailTolerance, one_mul, pow_one,
        show -(1 / 8 * (r : ℝ)) = -((r : ℝ) / 8) by ring] using hrate.le

/-- At rank at least `(log n)^2`, the same row-energy event has a polynomial
width tail. This is the stronger charge needed in the `n^{-D}` lemma `lem: net`.
-/
theorem eventually_allOuterWeight_rowEnergy_one_measureReal_le_inverseWidthPow
    (R D : ℝ) (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
          (allOuterWeightRowEnergyTailEvent n r 1) ≤
        ((n : ℝ) ^ D)⁻¹ := by
  have hrank := eventually_logarithmicHiddenRank_cast_ge_log_sq hR
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlarge : ∀ᶠ n : ℕ in atTop,
      8 * (D + 1) ≤ Real.log (n : ℝ) :=
    hlog.eventually (eventually_ge_atTop (8 * (D + 1)))
  filter_upwards [hrank, hlarge, eventually_gt_atTop 1] with n hrank hlarge hn
  let r := logarithmicHiddenRank R n
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlogpos : 0 < Real.log (n : ℝ) := by linarith [hlarge, hD]
  have hrank' : (Real.log (n : ℝ)) ^ 2 ≤ (r : ℝ) := by
    simpa only [r] using hrank
  have hrankPos : 0 < r := by
    have hpos : 0 < (r : ℝ) :=
      lt_of_lt_of_le (sq_pos_of_pos hlogpos) hrank'
    exact_mod_cast hpos
  have hexp :
      (n : ℝ) * Real.exp (-((r : ℝ) / 8)) ≤
        ((n : ℝ) ^ D)⁻¹ := by
    have hquad : Real.log (n : ℝ) - (Real.log (n : ℝ)) ^ 2 / 8 ≤
        -D * Real.log (n : ℝ) := by
      have hlarge' := mul_le_mul_of_nonneg_right hlarge hlogpos.le
      nlinarith
    have hpow : ((n : ℝ) ^ D)⁻¹ = Real.exp (-D * Real.log (n : ℝ)) := by
      rw [Real.rpow_def_of_pos hnreal]
      rw [← Real.exp_neg]
      congr 1
      ring
    calc
      (n : ℝ) * Real.exp (-((r : ℝ) / 8)) ≤
          Real.exp (Real.log (n : ℝ) - (Real.log (n : ℝ)) ^ 2 / 8) := by
        have hrate : -((r : ℝ) / 8) ≤ -(Real.log (n : ℝ)) ^ 2 / 8 := by
          nlinarith [hrank']
        calc
          (n : ℝ) * Real.exp (-((r : ℝ) / 8)) =
              Real.exp (Real.log (n : ℝ) - (r : ℝ) / 8) := by
            calc
              (n : ℝ) * Real.exp (-((r : ℝ) / 8)) =
                  Real.exp (Real.log (n : ℝ)) * Real.exp (-((r : ℝ) / 8)) := by
                rw [Real.exp_log hnreal]
              _ = Real.exp (Real.log (n : ℝ) + -((r : ℝ) / 8)) :=
                (Real.exp_add _ _).symm
              _ = Real.exp (Real.log (n : ℝ) - (r : ℝ) / 8) := by congr 1
          _ ≤ Real.exp (Real.log (n : ℝ) - (Real.log (n : ℝ)) ^ 2 / 8) :=
            Real.exp_le_exp.mpr (by nlinarith [hrate])
      _ ≤ Real.exp (-D * Real.log (n : ℝ)) := Real.exp_le_exp.mpr hquad
      _ = ((n : ℝ) ^ D)⁻¹ := hpow.symm
  calc
    (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
          (allOuterWeightRowEnergyTailEvent n r 1) ≤
        (n : ℝ) * Real.exp (-((r : ℝ) / 8)) :=
      initialization_allOuterWeight_rowEnergy_one_measureReal_le_n_mul_exp_rank
        n r (Nat.ne_of_gt hrankPos)
    _ ≤ ((n : ℝ) ^ D)⁻¹ := hexp

#print axioms eventually_allOuterWeight_rowEnergy_one_measureReal_le_inverseWidthPow

/-- The common row-energy and directional fourth-moment event fails with a
polynomial width tail at the manuscript logarithmic-rank schedule. -/
theorem eventually_outerRowFourthConcreteGoodEvent_failure_measureReal_le_inverseWidthPow
    (R D : ℝ) (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
          (initializationOuterRowFourthConcreteGoodEvent n r)ᶜ ≤
        ((n : ℝ) ^ D)⁻¹ := by
  have hrow :=
    eventually_allOuterWeight_rowEnergy_one_measureReal_le_inverseWidthPow
      R (D + 1) hR (by linarith)
  have hfourth :=
    eventually_initializationOuterRowAllUnitFourthManuscriptBadEvent_measureReal_le_inverseWidthPow
      R (D + 1) hR
  have hlog : ∀ᶠ n : ℕ in atTop, 0 < Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_gt_atTop 0)
  filter_upwards [hrow, hfourth, hlog, eventually_ge_atTop 2] with
    n hrow hfourth hlog hn
  let r := logarithmicHiddenRank R n
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let energyBad := allOuterWeightRowEnergyTailEvent n r 1
  let fourthBad := initializationOuterRowAllUnitFourthManuscriptBadEvent n r
  have hrow' : μ.real energyBad ≤ ((n : ℝ) ^ (D + 1))⁻¹ := by
    simpa only [μ, energyBad, r] using hrow
  have hfourth' : μ.real fourthBad ≤ ((n : ℝ) ^ (D + 1))⁻¹ := by
    simpa only [μ, fourthBad, r] using hfourth
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hell : 0 < Real.log (n : ℝ) := hlog
  have hpow (E : ℝ) : ((n : ℝ) ^ E)⁻¹ = Real.exp (-E * Real.log (n : ℝ)) := by
    rw [Real.rpow_def_of_pos hnreal, ← Real.exp_neg]
    congr 1
    ring
  have hfactor : 2 * ((n : ℝ) ^ (D + 1))⁻¹ ≤ ((n : ℝ) ^ D)⁻¹ := by
    have hn2 : (2 : ℝ) ≤ Real.exp (Real.log (n : ℝ)) := by
      rw [Real.exp_log hnreal]
      exact_mod_cast hn
    calc
      2 * ((n : ℝ) ^ (D + 1))⁻¹ =
          2 * Real.exp (-(D + 1) * Real.log (n : ℝ)) := by rw [hpow]
      _ ≤ Real.exp (Real.log (n : ℝ)) *
          Real.exp (-(D + 1) * Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hn2 (Real.exp_nonneg _)
      _ = Real.exp (-D * Real.log (n : ℝ)) := by
        calc
          _ = Real.exp (Real.log (n : ℝ) + (-(D + 1) * Real.log (n : ℝ))) :=
            (Real.exp_add _ _).symm
          _ = _ := by congr 1 <;> ring
      _ = ((n : ℝ) ^ D)⁻¹ := (hpow D).symm
  have hsubset : (initializationOuterRowFourthConcreteGoodEvent n r)ᶜ ⊆
      energyBad ∪ fourthBad :=
    initializationOuterRowFourthConcreteGoodEvent_compl_subset n r
  calc
    μ.real (initializationOuterRowFourthConcreteGoodEvent n r)ᶜ ≤
        μ.real (energyBad ∪ fourthBad) :=
      measureReal_mono hsubset (measure_ne_top _ _)
    _ ≤ μ.real energyBad + μ.real fourthBad := measureReal_union_le _ _
    _ ≤ ((n : ℝ) ^ (D + 1))⁻¹ + ((n : ℝ) ^ (D + 1))⁻¹ := add_le_add hrow' hfourth'
    _ ≤ ((n : ℝ) ^ D)⁻¹ := by nlinarith [hfactor]

#print axioms
  eventually_outerRowFourthConcreteGoodEvent_failure_measureReal_le_inverseWidthPow

/-- Combining the rank-exponential row tail with the manuscript fourth tail
gives an inverse-log failure budget up to a factor of two. -/
theorem eventually_outerRowFourthConcreteGoodEvent_failure_measureReal_le_two_inverseLog
    (R D : ℝ) (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
          (initializationOuterRowFourthConcreteGoodEvent n r)ᶜ ≤
        2 * (Real.log (n : ℝ)) ^ (-D) := by
  have hrow := eventually_allOuterWeight_rowEnergy_one_measureReal_le_inverseLog R D hR hD
  have hfourth :=
    eventually_initializationOuterRowAllUnitFourthManuscriptBadEvent_measureReal_le_inverseLog
      R D (by linarith : 0 < R) hD
  filter_upwards [hrow, hfourth] with n hrow hfourth
  let r := logarithmicHiddenRank R n
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  calc
    μ.real (initializationOuterRowFourthConcreteGoodEvent n r)ᶜ ≤
        μ.real (allOuterWeightRowEnergyTailEvent n r 1 ∪
          initializationOuterRowAllUnitFourthManuscriptBadEvent n r) :=
      measureReal_mono (initializationOuterRowFourthConcreteGoodEvent_compl_subset n r)
        (measure_ne_top _ _)
    _ ≤ μ.real (allOuterWeightRowEnergyTailEvent n r 1) +
        μ.real (initializationOuterRowAllUnitFourthManuscriptBadEvent n r) :=
      measureReal_union_le _ _
    _ ≤ 2 * (Real.log (n : ℝ)) ^ (-D) := by
      dsimp [μ] at *
      linarith

#print axioms eventually_outerRowFourthConcreteGoodEvent_failure_measureReal_le_two_inverseLog

end

end MMNNTrain
