import MMNNTrain.Initialization.Compression.Taylor.InitializationDeterministicAnalyticTaylorJetStability
import MMNNTrain.Initialization.Compression.Taylor.InitializationDeterministicAnalyticCoefficientGrid

/-!
# From the finite coefficient grid to a finite analytic curve net

Taylor coefficients are packed into `r * (d + 1)` scalar coordinates, covered
by the explicit product grid, and unpacked into vector-valued polynomial
curves.  The final estimate keeps both the factorial Taylor remainder and the
finite geometric coefficient-amplification factor explicit.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- Pack `d + 1` Euclidean coefficient vectors into one Euclidean vector. -/
def flattenAnalyticTaylorCoefficients (r d : ℕ)
    (coeff : Fin (d + 1) → EuclideanSpace ℝ (Fin r)) :
    EuclideanSpace ℝ (Fin (r * (d + 1))) :=
  WithLp.toLp 2 (fun p ↦
    coeff (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm p).1)

/-- Unpack a scalar coefficient vector into `d + 1` Euclidean vectors. -/
def unflattenAnalyticTaylorCoefficients (r d : ℕ)
    (v : EuclideanSpace ℝ (Fin (r * (d + 1))))
    (k : Fin (d + 1)) : EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 (fun i ↦ v (finProdFinEquiv (i, k)))

@[simp] theorem flattenAnalyticTaylorCoefficients_apply (r d : ℕ)
    (coeff : Fin (d + 1) → EuclideanSpace ℝ (Fin r))
    (i : Fin r) (k : Fin (d + 1)) :
    flattenAnalyticTaylorCoefficients r d coeff (finProdFinEquiv (i, k)) = coeff k i := by
  unfold flattenAnalyticTaylorCoefficients
  change coeff (finProdFinEquiv.symm (finProdFinEquiv (i, k))).2
      (finProdFinEquiv.symm (finProdFinEquiv (i, k))).1 = coeff k i
  rw [Equiv.symm_apply_apply]

@[simp] theorem unflattenAnalyticTaylorCoefficients_apply (r d : ℕ)
    (v : EuclideanSpace ℝ (Fin (r * (d + 1))))
    (k : Fin (d + 1)) (i : Fin r) :
    unflattenAnalyticTaylorCoefficients r d v k i = v (finProdFinEquiv (i, k)) := rfl

/-- Packing and then unpacking recovers every coefficient vector. -/
@[simp] theorem unflatten_flattenAnalyticTaylorCoefficients (r d : ℕ)
    (coeff : Fin (d + 1) → EuclideanSpace ℝ (Fin r)) :
    unflattenAnalyticTaylorCoefficients r d
      (flattenAnalyticTaylorCoefficients r d coeff) = coeff := by
  funext k
  ext i
  simp

/-- The polynomial curve represented by one explicit coefficient-grid center. -/
def analyticRawTaylorJetCurve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : ℕ) (coeff : ℕ → E) (x : ℝ) : E :=
  ∑ k ∈ Finset.range (d + 1),
    (((k.factorial : ℝ)⁻¹ * (x + 1) ^ k) • coeff k)

/-- Raw derivative coefficients evaluate to the same Taylor polynomial as
mathlib's `taylorWithinEval`. -/
theorem taylorWithinEval_eq_analyticRawTaylorJetCurve
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (d : ℕ) (s : Set ℝ) (x : ℝ) :
    taylorWithinEval f d s (-1) x =
      analyticRawTaylorJetCurve d (fun k ↦ iteratedDerivWithin k f s (-1)) x := by
  rw [taylor_within_apply]
  unfold analyticRawTaylorJetCurve
  apply Finset.sum_congr rfl
  intro k _
  rw [sub_neg_eq_add]

/-- Raw derivative-coefficient perturbations are amplified by the manuscript's
factorial-weighted finite exponential sum. -/
theorem norm_analyticRawTaylorJetCurve_sub_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : ℕ) (coeff coeff' : ℕ → E) {rho : ℝ}
    (hcoeff : ∀ k ≤ d, ‖coeff k - coeff' k‖ ≤ rho)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    ‖analyticRawTaylorJetCurve d coeff x - analyticRawTaylorJetCurve d coeff' x‖ ≤
      (∑ k ∈ Finset.range (d + 1), (2 : ℝ) ^ k / k.factorial) * rho := by
  rw [analyticRawTaylorJetCurve, analyticRawTaylorJetCurve,
    ← Finset.sum_sub_distrib]
  calc
    ‖∑ k ∈ Finset.range (d + 1),
        ((((k.factorial : ℝ)⁻¹ * (x + 1) ^ k) • coeff k) -
          (((k.factorial : ℝ)⁻¹ * (x + 1) ^ k) • coeff' k))‖ ≤
      ∑ k ∈ Finset.range (d + 1),
        ‖(((k.factorial : ℝ)⁻¹ * (x + 1) ^ k) • coeff k) -
          (((k.factorial : ℝ)⁻¹ * (x + 1) ^ k) • coeff' k)‖ := norm_sum_le _ _
    _ = ∑ k ∈ Finset.range (d + 1),
        ((k.factorial : ℝ)⁻¹ * |x + 1| ^ k * ‖coeff k - coeff' k‖) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_mul, abs_inv, Nat.abs_cast,
        abs_pow]
    _ ≤ ∑ k ∈ Finset.range (d + 1),
        ((2 : ℝ) ^ k / k.factorial) * rho := by
      apply Finset.sum_le_sum
      intro k hk
      have hk_le : k ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      have hxabs : |x + 1| ≤ 2 := by
        rw [abs_le]
        constructor <;> linarith [hx.1, hx.2]
      have hfactorial : 0 ≤ ((k.factorial : ℝ)⁻¹) := by positivity
      calc
        _ ≤ ((k.factorial : ℝ)⁻¹ * (2 : ℝ) ^ k) * rho := by
          gcongr
          exact hcoeff k hk_le
        _ = ((2 : ℝ) ^ k / k.factorial) * rho := by ring
    _ = (∑ k ∈ Finset.range (d + 1), (2 : ℝ) ^ k / k.factorial) * rho := by
      rw [Finset.sum_mul]

/-- The polynomial curve represented by one explicit raw-derivative coefficient-grid center. -/
def analyticTaylorCoefficientGridCurve (r d L : ℕ) (R step : ℝ)
    (u : analyticCoefficientGridIndex (r * (d + 1)) L) :
    ℝ → EuclideanSpace ℝ (Fin r) :=
  analyticRawTaylorJetCurve d (fun k ↦
    if hk : k < d + 1 then
      unflattenAnalyticTaylorCoefficients r d
        (analyticCoefficientGridCenter (r * (d + 1)) L R step u) ⟨k, hk⟩
    else 0)

/-- The indexed family of grid-center curves has exactly the coefficient-grid
cardinality.  Repeated curves, if any, only improve the true net size. -/
theorem card_analyticTaylorCoefficientGridCurve_index (r d L : ℕ) :
    Fintype.card (analyticCoefficientGridIndex (r * (d + 1)) L) =
      (L + 1) ^ (r * (d + 1)) :=
  card_analyticCoefficientGridIndex _ _

/-- Exact logarithmic entropy of the indexed grid-center curve family. -/
theorem log_card_analyticTaylorCoefficientGridCurve_index (r d L : ℕ) :
    Real.log
      (Fintype.card (analyticCoefficientGridIndex (r * (d + 1)) L) : ℝ) =
      (r * (d + 1) : ℕ) * Real.log (L + 1 : ℕ) :=
  log_card_analyticCoefficientGridIndex _ _

/-- One unpacked coefficient block is controlled by the packed Euclidean
error.  The explicit `√r` factor comes from the coordinate projection. -/
theorem norm_unflattenAnalyticTaylorCoefficients_sub_le
    (r d : ℕ) (v w : EuclideanSpace ℝ (Fin (r * (d + 1))))
    (k : Fin (d + 1)) :
    ‖unflattenAnalyticTaylorCoefficients r d v k -
        unflattenAnalyticTaylorCoefficients r d w k‖ ≤
      Real.sqrt r * ‖v - w‖ := by
  rw [EuclideanSpace.norm_eq]
  have hcoordinate (i : Fin r) :
      ‖(unflattenAnalyticTaylorCoefficients r d v k -
          unflattenAnalyticTaylorCoefficients r d w k) i‖ ≤ ‖v - w‖ := by
    rw [PiLp.sub_apply, unflattenAnalyticTaylorCoefficients_apply,
      unflattenAnalyticTaylorCoefficients_apply, ← PiLp.sub_apply]
    exact PiLp.norm_apply_le (v - w) (finProdFinEquiv (i, k))
  have henergy :
      (∑ i : Fin r, ‖(unflattenAnalyticTaylorCoefficients r d v k -
        unflattenAnalyticTaylorCoefficients r d w k) i‖ ^ 2) ≤
        (r : ℝ) * ‖v - w‖ ^ 2 := by
    calc
      _ ≤ ∑ _i : Fin r, ‖v - w‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        exact pow_le_pow_left₀ (norm_nonneg _) (hcoordinate i) 2
      _ = (r : ℝ) * ‖v - w‖ ^ 2 := by simp
  calc
    Real.sqrt (∑ i : Fin r, ‖(unflattenAnalyticTaylorCoefficients r d v k -
        unflattenAnalyticTaylorCoefficients r d w k) i‖ ^ 2) ≤
        Real.sqrt ((r : ℝ) * ‖v - w‖ ^ 2) := Real.sqrt_le_sqrt henergy
    _ = Real.sqrt r * ‖v - w‖ := by
      rw [Real.sqrt_mul (Nat.cast_nonneg r), Real.sqrt_sq_eq_abs,
        abs_of_nonneg (norm_nonneg _)]

/-- Coordinate-bounded analytic Taylor coefficients are uniformly covered by
one of the explicit grid-center curves.  The first summand is the analytic
Taylor remainder and the second is the finite-grid perturbation. -/
theorem exists_analyticTaylorCoefficientGridCurve_uniform_approximation
    {n r : ℕ} (d L : ℕ)
    (c : EuclideanSpace ℝ (Fin r)) (a : Fin n → EuclideanSpace ℝ (Fin r))
    (omega beta : Fin n → ℝ) (homega : ∀ j, |omega j| ≤ 1)
    {R step : ℝ} (hstep : 0 < step) (hreach : 2 * R ≤ step * L)
    (hcoeffBound : ∀ k : Fin (d + 1), ∀ i : Fin r,
      |iteratedDerivWithin k.1 (analyticSineCurve c a omega beta)
          (Icc (-1 : ℝ) 1) (-1) i| ≤ R) :
    ∃ u : analyticCoefficientGridIndex (r * (d + 1)) L,
      ∀ x ∈ Icc (-1 : ℝ) 1,
        ‖analyticSineCurve c a omega beta x -
          analyticTaylorCoefficientGridCurve r d L R step u x‖ ≤
        (Real.sqrt (n : ℝ) * analyticSineColumnFrobeniusNorm a) *
            2 ^ (d + 1) / d.factorial +
          (∑ k ∈ Finset.range (d + 1), (2 : ℝ) ^ k / k.factorial) *
            (Real.sqrt r * (Real.sqrt (r * (d + 1) : ℕ) * step)) := by
  let coeff : Fin (d + 1) → EuclideanSpace ℝ (Fin r) := fun k ↦
    iteratedDerivWithin k.1 (analyticSineCurve c a omega beta)
      (Icc (-1 : ℝ) 1) (-1)
  have hflatBound : ∀ p, |flattenAnalyticTaylorCoefficients r d coeff p| ≤ R := by
    intro p
    simpa only [coeff, flattenAnalyticTaylorCoefficients] using
      hcoeffBound (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm p).1
  obtain ⟨u, hu⟩ := exists_analyticTaylorJetCoefficientGridCenter_norm_sub_le
    r d L hstep hreach (flattenAnalyticTaylorCoefficients r d coeff) hflatBound
  refine ⟨u, ?_⟩
  intro x hx
  let gridCoeff : ℕ → EuclideanSpace ℝ (Fin r) := fun k ↦
    if hk : k < d + 1 then
      unflattenAnalyticTaylorCoefficients r d
        (analyticCoefficientGridCenter (r * (d + 1)) L R step u) ⟨k, hk⟩
    else 0
  let rawCoeff : ℕ → EuclideanSpace ℝ (Fin r) := fun k ↦
    iteratedDerivWithin k (analyticSineCurve c a omega beta)
      (Icc (-1 : ℝ) 1) (-1)
  have hcoeff : ∀ k ≤ d,
      ‖rawCoeff k - gridCoeff k‖ ≤
        Real.sqrt r * (Real.sqrt (r * (d + 1) : ℕ) * step) := by
    intro k hk
    have hklt : k < d + 1 := Nat.lt_succ_iff.mpr hk
    simp only [gridCoeff, rawCoeff, hklt, dite_eq_left]
    change ‖coeff ⟨k, hklt⟩ -
        unflattenAnalyticTaylorCoefficients r d
          (analyticCoefficientGridCenter (r * (d + 1)) L R step u) ⟨k, hklt⟩‖ ≤ _
    rw [← unflatten_flattenAnalyticTaylorCoefficients r d coeff]
    exact (norm_unflattenAnalyticTaylorCoefficients_sub_le r d
      (flattenAnalyticTaylorCoefficients r d coeff)
      (analyticCoefficientGridCenter (r * (d + 1)) L R step u) ⟨k, hklt⟩).trans
        (mul_le_mul_of_nonneg_left hu (Real.sqrt_nonneg _))
  change ‖analyticSineCurve c a omega beta x -
      analyticRawTaylorJetCurve d gridCoeff x‖ ≤ _
  have htaylor := norm_analyticSineCurve_derivative_sub_taylorJet_le
    0 d c a omega beta homega hx
  rw [iteratedDeriv_zero, taylorWithinEval_eq_analyticRawTaylorJetCurve] at htaylor
  have hgrid := norm_analyticRawTaylorJetCurve_sub_le d rawCoeff gridCoeff hcoeff hx
  calc
    ‖analyticSineCurve c a omega beta x -
        analyticRawTaylorJetCurve d gridCoeff x‖ =
      ‖(analyticSineCurve c a omega beta x -
          analyticRawTaylorJetCurve d rawCoeff x) +
        (analyticRawTaylorJetCurve d rawCoeff x -
          analyticRawTaylorJetCurve d gridCoeff x)‖ := by
      congr 1
      module
    _ ≤ ‖analyticSineCurve c a omega beta x -
          analyticRawTaylorJetCurve d rawCoeff x‖ +
        ‖analyticRawTaylorJetCurve d rawCoeff x -
          analyticRawTaylorJetCurve d gridCoeff x‖ := norm_add_le _ _
    _ ≤ _ := add_le_add htaylor hgrid

end

end MMNNTrain
