import MMNNTrain.InitializationDeterministicAnalyticCurveNet
import MMNNTrain.InitializationPostKickCombinedFieldGoodEvent
import MMNNTrain.InitializationPostKickResponseMatrixPrimitive
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Lemma `lem: net`: initialized fields on the manuscript analytic class

The Gaussian event is proved on a deterministic hidden-site ball.  The
analytic-class coefficient budget puts every curve value in that ball, so
the event applies simultaneously to every curve, source point, and unit
direction, even when the curve is selected after initialization.
-/

namespace MMNNTrain

open Filter Topology
open MeasureTheory
open scoped ENNReal

noncomputable section

/-- The manuscript analytic class `‖c‖ + ‖a‖₍F₎ ≤ n⁴` lies in the hidden-site
ball of radius `2n⁵` used by the initialized Gaussian field event. -/
theorem analyticSineCurve_sum_sq_le_initializedFieldRadius_sq
    {n r : ℕ} (hn : 1 ≤ n)
    (c : EuclideanSpace ℝ (Fin r))
    (a : Fin n → EuclideanSpace ℝ (Fin r)) (ω β : Fin n → ℝ)
    (hbudget : ‖c‖ + analyticSineColumnFrobeniusNorm a ≤ (n : ℝ) ^ 4)
    (x : ℝ) :
    (∑ i, (analyticSineCurve c a ω β x i) ^ 2) ≤
      (2 * (n : ℝ) ^ 5) ^ 2 := by
  let z := analyticSineCurve c a ω β x
  have hnorm : ‖z‖ ≤ (n : ℝ) ^ 5 :=
    norm_analyticSineCurve_le_pow_five_of_budget hn c a ω β hbudget x
  have hsq : ‖z‖ ^ 2 ≤ ((n : ℝ) ^ 5) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hnorm
  have hsum : (∑ i, (z i) ^ 2) = ‖z‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp only [Real.norm_eq_abs, sq_abs]
  have hnnonneg : 0 ≤ (n : ℝ) ^ 5 := by positivity
  change (∑ i, (z i) ^ 2) ≤ _
  rw [hsum]
  nlinarith [sq_nonneg ((n : ℝ) ^ 5)]

/-- The explicit grid thresholds from the fixed-point tail proof, including
the off-grid `1/n` loss, fit the weaker envelopes displayed in TeX `lem: net`.
The constant is independent of the hidden-rank exponent. -/
theorem eventually_initializedGaussianFieldThresholds_le_paperEnvelope
    (R D : ℝ) (hR : 2 ≤ R) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      postKickFirstFieldGaussianGridThreshold n (D + 4) + 1 / (n : ℝ) ≤
          100 * (D + 20) * Real.log (n : ℝ) /
            Real.sqrt (Real.log (Real.log (n : ℝ))) ∧
      postKickMatrixFieldGaussianGridThreshold n r (D + 4) + 1 / (n : ℝ) ≤
          100 * (D + 20) * Real.log (n : ℝ) /
            Real.sqrt ((r : ℝ) * Real.log (Real.log (n : ℝ))) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hrank : ∀ᶠ n : ℕ in atTop, 1 ≤ logarithmicHiddenRank R n :=
    (tendsto_logarithmicHiddenRank_atTop (lt_of_lt_of_le (by norm_num) hR)).eventually
      (eventually_ge_atTop 1)
  have hrankUpper := eventually_logarithmicHiddenRank_succ_le_width R
  filter_upwards [eventually_ge_atTop 2,
    hlog.eventually (eventually_ge_atTop 1),
    hloglog.eventually (eventually_ge_atTop 1), hrank, hrankUpper]
      with n hn hlogn hloglogn hrankn hrankUppern
  let r := logarithmicHiddenRank R n
  let ell := Real.log (n : ℝ)
  let q := Real.log (Real.log (n : ℝ))
  let C0 := D + 21
  let C := 100 * (D + 20)
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnreal2 : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hell : 1 ≤ ell := by simpa only [ell] using hlogn
  have hq : 1 ≤ q := by simpa only [q] using hloglogn
  have hqnonneg : 0 ≤ q := hq.trans' (by norm_num)
  have hqpos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hqleell : q ≤ ell := by
    dsimp only [q, ell]
    exact Real.log_le_self (by linarith)
  have hrankOne : 1 ≤ r := by simpa only [r] using hrankn
  have hrankNatLe : r ≤ n := by omega
  have hrankLe : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hrankNatLe
  have hrankPos : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hNnonneg : 0 ≤ (n : ℝ) := le_of_lt hnreal
  have hellLeN : ell ≤ (n : ℝ) := Real.log_le_self hNnonneg
  have hqLeN : q ≤ (n : ℝ) := hqleell.trans hellLeN
  have hcoefFirst : 2 * (D + 20) ≤ C0 ^ 2 := by
    dsimp [C0]
    nlinarith [sq_nonneg D]
  have hnumFirst : 2 * (D + 20) * ell * q ≤ C0 ^ 2 * ell ^ 2 := by
    calc
      2 * (D + 20) * ell * q ≤ 2 * (D + 20) * ell * ell :=
      mul_le_mul_of_nonneg_left hqleell (by positivity)
      _ ≤ C0 ^ 2 * ell ^ 2 := by
        simpa only [pow_two, mul_assoc] using
          mul_le_mul_of_nonneg_right hcoefFirst (sq_nonneg ell)
  have hcoreFirst : 2 * (D + 20) * ell ≤ C0 ^ 2 * ell ^ 2 / q :=
    (le_div_iff₀ hqpos).2 hnumFirst
  have hcoefMatrix : (4 / 3 : ℝ) * (D + 20) ≤ C0 ^ 2 := by
    dsimp [C0]
    nlinarith [sq_nonneg D]
  have hnumMatrix : (4 / 3 : ℝ) * (D + 20) * ell * q ≤ C0 ^ 2 * ell ^ 2 := by
    calc
      (4 / 3 : ℝ) * (D + 20) * ell * q ≤
          (4 / 3 : ℝ) * (D + 20) * ell * ell :=
      mul_le_mul_of_nonneg_left hqleell (by positivity)
      _ ≤ C0 ^ 2 * ell ^ 2 := by
        simpa only [pow_two, mul_assoc] using
          mul_le_mul_of_nonneg_right hcoefMatrix (sq_nonneg ell)
  have hcoreMatrix : (4 / 3 : ℝ) * (D + 20) * ell ≤ C0 ^ 2 * ell ^ 2 / q :=
    (le_div_iff₀ hqpos).2 hnumMatrix
  have hfirstThreshold :
      postKickFirstFieldGaussianGridThreshold n (D + 4) ≤ C0 * ell / Real.sqrt q := by
    unfold postKickFirstFieldGaussianGridThreshold
    rw [show D + 4 + 16 = D + 20 by ring]
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · simpa only [mul_pow, div_pow, Real.sq_sqrt hqnonneg] using hcoreFirst
  have hmatrixCore :
      (4 / 3 : ℝ) * (D + 20) * ell / (r : ℝ) ≤
        C0 ^ 2 * ell ^ 2 / ((r : ℝ) * q) := by
    have hdiv := div_le_div_of_nonneg_right hcoreMatrix hrankPos.le
    have heq : (C0 ^ 2 * ell ^ 2 / q) / (r : ℝ) =
        C0 ^ 2 * ell ^ 2 / ((r : ℝ) * q) := by
      field_simp [hqpos.ne', hrankPos.ne']
    rw [heq] at hdiv
    exact hdiv
  have hmatrixThreshold :
      postKickMatrixFieldGaussianGridThreshold n r (D + 4) ≤
        C0 * ell / Real.sqrt ((r : ℝ) * q) := by
    unfold postKickMatrixFieldGaussianGridThreshold
    rw [show D + 4 + 16 = D + 20 by ring]
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · simpa only [mul_pow, div_pow,
        Real.sq_sqrt (mul_nonneg hrankPos.le hqnonneg)] using hmatrixCore
  have hrootQleEll : Real.sqrt q ≤ ell := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · linarith
    · nlinarith [hqleell,
        mul_nonneg (show 0 ≤ ell - 1 by linarith) (show 0 ≤ ell by linarith)]
  have hrootQpos : 0 < Real.sqrt q := Real.sqrt_pos.2 hqpos
  have henvelopeFirst : 1 ≤ ell / Real.sqrt q :=
    (le_div_iff₀ hrootQpos).2 (by simpa only [one_mul] using hrootQleEll)
  have hrootRankQleN : Real.sqrt ((r : ℝ) * q) ≤ n := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · exact hNnonneg
    · have hprod := mul_le_mul hrankLe hqLeN hqnonneg hNnonneg
      nlinarith
  have hrootRankQpos : 0 < Real.sqrt ((r : ℝ) * q) :=
    Real.sqrt_pos.2 (mul_pos hrankPos hqpos)
  have hmul : (n : ℝ) ≤ ell * (n : ℝ) := by
    nlinarith [mul_nonneg (show 0 ≤ ell - 1 by linarith) hNnonneg]
  have henvelopeMatrix : 1 / (n : ℝ) ≤ ell / Real.sqrt ((r : ℝ) * q) := by
    apply (div_le_div_iff₀ hnreal hrootRankQpos).2
    calc
      1 * Real.sqrt ((r : ℝ) * q) ≤ (n : ℝ) := by simpa using hrootRankQleN
      _ ≤ ell * (n : ℝ) := hmul
  have hsmall : 1 / (n : ℝ) ≤ 1 := by
    apply (div_le_iff₀ hnreal).2
    linarith
  have hCmargin : C0 + 1 ≤ C := by
    dsimp [C, C0]
    nlinarith [hD]
  have hellnonneg : 0 ≤ ell := by linarith
  have hsmallFirst : 1 / (n : ℝ) ≤ ell / Real.sqrt q :=
    hsmall.trans henvelopeFirst
  have hfirstBound :
      postKickFirstFieldGaussianGridThreshold n (D + 4) + 1 / (n : ℝ) ≤
        C * ell / Real.sqrt q := by
    calc
      postKickFirstFieldGaussianGridThreshold n (D + 4) + 1 / (n : ℝ) ≤
          C0 * (ell / Real.sqrt q) + 1 / (n : ℝ) :=
        add_le_add (by simpa only [mul_div_assoc] using hfirstThreshold) le_rfl
      _ ≤ C0 * (ell / Real.sqrt q) + ell / Real.sqrt q :=
        add_le_add_right hsmallFirst _
      _ = (C0 + 1) * (ell / Real.sqrt q) := by ring
      _ ≤ C * (ell / Real.sqrt q) :=
        mul_le_mul_of_nonneg_right hCmargin
          (div_nonneg hellnonneg (Real.sqrt_nonneg q))
      _ = C * ell / Real.sqrt q := by ring
  have hsmallMatrix : 1 / (n : ℝ) ≤ ell / Real.sqrt ((r : ℝ) * q) :=
    henvelopeMatrix
  have hmatrixBound :
      postKickMatrixFieldGaussianGridThreshold n r (D + 4) + 1 / (n : ℝ) ≤
        C * ell / Real.sqrt ((r : ℝ) * q) := by
    calc
      postKickMatrixFieldGaussianGridThreshold n r (D + 4) + 1 / (n : ℝ) ≤
          C0 * (ell / Real.sqrt ((r : ℝ) * q)) + 1 / (n : ℝ) :=
        add_le_add (by simpa only [mul_div_assoc] using hmatrixThreshold) le_rfl
      _ ≤ C0 * (ell / Real.sqrt ((r : ℝ) * q)) +
          ell / Real.sqrt ((r : ℝ) * q) := add_le_add_right hsmallMatrix _
      _ = (C0 + 1) * (ell / Real.sqrt ((r : ℝ) * q)) := by ring
      _ ≤ C * (ell / Real.sqrt ((r : ℝ) * q)) :=
        mul_le_mul_of_nonneg_right hCmargin
          (div_nonneg hellnonneg (Real.sqrt_nonneg ((r : ℝ) * q)))
      _ = C * ell / Real.sqrt ((r : ℝ) * q) := by ring
  simpa only [r, ell, q, C] using And.intro hfirstBound hmatrixBound

/-- On the single initialized-field good event, both fields obey their
uniform caps on every analytic curve in `𝔠_an(4)`. This is the deterministic
passage from the value-space net to the curve statement in Lemma `lem: net`. -/
theorem initializedFields_on_analyticSineClass_of_goodEvent
    {n r : ℕ} (hn : 1 ≤ n)
    (sample : InitializationCoordinate n r → ℝ)
    (Tfirst Tmatrix H : ℝ)
    (hgood : sample ∈ initializationPostKickCombinedFieldGoodEvent
      n r (2 * (n : ℝ) ^ 5) Tfirst Tmatrix H)
    (c : EuclideanSpace ℝ (Fin r))
    (a : Fin n → EuclideanSpace ℝ (Fin r)) (ω β : Fin n → ℝ)
    (hbudget : ‖c‖ + analyticSineColumnFrobeniusNorm a ≤ (n : ℝ) ^ 4)
    (x : ℝ) (u : Fin r → ℝ) (hu : ∑ i, u i ^ 2 = 1) :
    |postKickAnchoredResponseProjection
      (decodeInitialization sample).1.outerWeight
      (decodeInitialization sample).1.outerBias
      (fun i ↦ analyticSineCurve c a ω β x i) u
      (initializationOutputAmplitudeVector n r sample)| ≤ Tfirst + H ∧
    |postKickAnchoredMatrixFieldQuadratic
      (decodeInitialization sample).1.outerWeight
      (decodeInitialization sample).1.outerBias
      (fun i ↦ analyticSineCurve c a ω β x i) u
      (initializationOutputAmplitudeVector n r sample)| ≤ Tmatrix + H := by
  exact initializationPostKickCombinedFieldGoodEvent_bounds hgood
    (fun i ↦ analyticSineCurve c a ω β x i) u
    (analyticSineCurve_sum_sq_le_initializedFieldRadius_sq hn c a ω β hbudget x) hu

/-- TeX `lem: net`: on one measurable polynomial-tail event, the initialized
response vector and symmetric matrix field obey their stated envelopes
simultaneously for the whole analytic curve class. -/
theorem eventually_initializedGaussianFields_paperLemma
    (R D : ℝ) (hR : 2 ≤ R) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let E := initializationPostKickCombinedFieldPolynomialGoodEvent R D n
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real Eᶜ ≤ ((n : ℝ) ^ D)⁻¹ ∧
      ∀ sample, sample ∈ E →
        ∀ (c : EuclideanSpace ℝ (Fin r))
          (a : Fin n → EuclideanSpace ℝ (Fin r)) (ω β : Fin n → ℝ),
          ‖c‖ + analyticSineColumnFrobeniusNorm a ≤ (n : ℝ) ^ 4 →
          ∀ x, let z := fun i ↦ analyticSineCurve c a ω β x i
            let W := (decodeInitialization sample).1.outerWeight
            let B := (decodeInitialization sample).1.outerBias
            let A := initializationOutputAmplitudeVector n r sample
            ‖(WithLp.toLp 2 (fun i ↦ postKickAnchoredResponseField W B z A i) :
              EuclideanSpace ℝ (Fin r))‖ ≤
                100 * (D + 20) * Real.log (n : ℝ) /
                  Real.sqrt (Real.log (Real.log (n : ℝ))) ∧
            ‖postKickAnchoredMatrixFieldOperator W B z A‖ ≤
              100 * (D + 20) * Real.log (n : ℝ) /
                Real.sqrt ((r : ℝ) * Real.log (Real.log (n : ℝ))) := by
  have htail := eventually_initializationPostKickCombinedFieldPolynomialGoodEvent_failure_le
    R D hR hD.le
  have hthresholds := eventually_initializedGaussianFieldThresholds_le_paperEnvelope
    R D hR hD
  filter_upwards [htail, hthresholds, eventually_ge_atTop 2] with n htail hthresholds hn
  let r := logarithmicHiddenRank R n
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let E := initializationPostKickCombinedFieldPolynomialGoodEvent R D n
  let H := 1 / (n : ℝ)
  let Tfirst := postKickFirstFieldGaussianGridThreshold n (D + 4)
  let Tmatrix := postKickMatrixFieldGaussianGridThreshold n r (D + 4)
  have htail' : μ.real Eᶜ ≤ ((n : ℝ) ^ D)⁻¹ := by
    simpa only [μ, E, r] using htail
  have hshift : D + 2 + 2 = D + 4 := by ring
  have hfirstThreshold : Tfirst + H ≤
      100 * (D + 20) * Real.log (n : ℝ) /
        Real.sqrt (Real.log (Real.log (n : ℝ))) := by
    simpa only [Tfirst, H, hshift] using hthresholds.1
  have hmatrixThreshold : Tmatrix + H ≤
      100 * (D + 20) * Real.log (n : ℝ) /
        Real.sqrt ((r : ℝ) * Real.log (Real.log (n : ℝ))) := by
    simpa only [Tmatrix, H, hshift, r] using hthresholds.2
  refine ⟨?_, ?_⟩
  · simpa only [μ, E, r] using htail'
  · intro sample hsample c a ω β hbudget x
    let z : Fin r → ℝ := fun i ↦ analyticSineCurve c a ω β x i
    let W := (decodeInitialization sample).1.outerWeight
    let B := (decodeInitialization sample).1.outerBias
    let A := initializationOutputAmplitudeVector n r sample
    have hgood : sample ∈ initializationPostKickCombinedFieldGoodEvent n r
        (2 * (n : ℝ) ^ 5) Tfirst Tmatrix H := by
      simpa only [E, initializationPostKickCombinedFieldPolynomialGoodEvent,
        r, Tfirst, Tmatrix, H, hshift] using hsample
    have hdir (u : Fin r → ℝ) (hu : ∑ i, u i ^ 2 = 1) :
        |postKickAnchoredResponseProjection W B z u A| ≤ Tfirst + H ∧
        |postKickAnchoredMatrixFieldQuadratic W B z u A| ≤ Tmatrix + H := by
      simpa only [W, B, z, A] using initializedFields_on_analyticSineClass_of_goodEvent
        (by omega : 1 ≤ n) sample Tfirst Tmatrix H hgood c a ω β hbudget x u hu
    have hHnonneg : 0 ≤ H := by dsimp [H]; positivity
    have hfirstNonneg : 0 ≤ Tfirst :=
      postKickFirstFieldGaussianGridThreshold_nonneg n (D + 4)
    have hmatrixNonneg : 0 ≤ Tmatrix :=
      postKickMatrixFieldGaussianGridThreshold_nonneg n r (D + 4)
    have hresponse := postKickAnchoredResponseField_norm_le_of_unit_projections
      W B z A (add_nonneg hfirstNonneg hHnonneg) (fun u hu ↦ (hdir u hu).1)
    have hmatrix := postKickAnchoredMatrixFieldOperator_norm_le_of_unit_quadratic
      W B z A (add_nonneg hmatrixNonneg hHnonneg) (fun u hu ↦ (hdir u hu).2)
    refine ⟨?_, ?_⟩
    · simpa only [z, W, B, A] using hresponse.trans hfirstThreshold
    · simpa only [z, W, B, A] using hmatrix.trans hmatrixThreshold

#print axioms analyticSineCurve_sum_sq_le_initializedFieldRadius_sq
#print axioms eventually_initializedGaussianFieldThresholds_le_paperEnvelope
#print axioms initializedFields_on_analyticSineClass_of_goodEvent
#print axioms eventually_initializedGaussianFields_paperLemma

end

end MMNNTrain
