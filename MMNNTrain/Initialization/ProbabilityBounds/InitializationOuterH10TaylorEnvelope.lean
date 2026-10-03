import MMNNTrain.Initialization.Compression.Taylor.InitializationSourceTaylorH10Jet
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterResponseTaylor

/-!
Direct `H^10` Taylor remainders for concrete initialized source columns.

The earlier column files establish zeroth-order `L²` Taylor estimates.  This
module lifts the same explicit derivative envelopes through every derivative
in the smooth bounded-interval jet.  It is deliberately a direct-Taylor
calculation only: it does not identify the Taylor polynomial with a Legendre
projection or assert an exponential tail.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- Taking within derivatives twice adds the orders. -/
theorem iteratedDerivWithin_iteratedDerivWithin_add
    (f : ℝ → ℝ) (s : Set ℝ) (m q : ℕ) :
    iteratedDerivWithin q (iteratedDerivWithin m f s) s =
      iteratedDerivWithin (m + q) f s := by
  funext x
  have hm : iteratedDerivWithin m f s =
      (fun g : ℝ → ℝ => derivWithin g s)^[m] f := by
    funext y
    exact iteratedDerivWithin_eq_iterate
  rw [iteratedDerivWithin_eq_iterate, hm, iteratedDerivWithin_eq_iterate]
  rw [← Function.iterate_add_apply, Nat.add_comm]

/-- Smoothness of a within derivative follows by consuming the corresponding
number of derivatives of the original function. -/
theorem contDiffOn_iteratedDerivWithin_of_add_le
    {f : ℝ → ℝ} {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (p m : ℕ) (hf : ContDiffOn ℝ (p + m) f s) :
    ContDiffOn ℝ p (iteratedDerivWithin m f s) s := by
  induction m generalizing p with
  | zero => simpa using hf
  | succ m ih =>
    have hprev : ContDiffOn ℝ (p + 1) (iteratedDerivWithin m f s) s :=
      ih (p + 1) (hf.of_le (by
        exact_mod_cast (by omega : p + 1 + m ≤ p + (m + 1))))
    rw [iteratedDerivWithin_succ]
    exact hprev.derivWithin hs (le_refl _)

/-- Differentiating a Taylor polynomial in its evaluation variable lowers its
degree and shifts the source derivative. -/
theorem iteratedDeriv_taylorWithinEval_add
    (f : ℝ → ℝ) (s : Set ℝ) (x₀ x : ℝ) (q m : ℕ) :
    iteratedDeriv m (taylorWithinEval f (q + m) s x₀) x =
      taylorWithinEval (iteratedDerivWithin m f s) q s x₀ x := by
  induction m generalizing q x with
  | zero => simp
  | succ m ih =>
    have hsum : q + (m + 1) = (q + 1) + m := by omega
    have hfun : iteratedDeriv m
        (taylorWithinEval f ((q + 1) + m) s x₀) =
        fun y => taylorWithinEval (iteratedDerivWithin m f s) (q + 1) s x₀ y := by
      funext y
      exact ih (q + 1) (x := y)
    rw [hsum, iteratedDeriv_succ, hfun]
    simpa only [iteratedDerivWithin_succ] using
      (hasDerivAt_taylorWithinEval_succ
        (iteratedDerivWithin m f s) q).deriv

/-- The Taylor polynomial in the source coordinate is exactly the ordinary
Taylor polynomial of the rescaled source. -/
theorem sourcePolynomialTest_sourceTaylorPolynomial_eq_rescaledTaylor
    (f : ℝ → ℝ) (M : ℕ) :
    sourcePolynomialTest (sourceTaylorPolynomial f M) =
      fun x => taylorWithinEval (sourceTaylorRescaled f) M (Icc 0 1) 0
        ((x + 1) / 2) := by
  funext x
  exact sourcePolynomialTest_sourceTaylorPolynomial f M x

/-- A Taylor polynomial is smooth independently of the regularity of the
function from which its coefficients were extracted. -/
theorem contDiff_taylorWithinEval
    (f : ℝ → ℝ) (n : ℕ) (s : Set ℝ) (x₀ : ℝ) (m : ℕ) :
    ContDiff ℝ m (taylorWithinEval f n s x₀) := by
  have heq : taylorWithinEval f n s x₀ = fun x =>
      ∑ k ∈ Finset.range (n + 1),
        ((k.factorial : ℝ)⁻¹ * (x - x₀) ^ k) *
          iteratedDerivWithin k f s x₀ := by
    funext x
    simpa only [smul_eq_mul] using taylor_within_apply f n s x₀ x
  rw [heq]
  apply ContDiff.sum
  intro k _
  exact (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow _)).mul contDiff_const

/-- A rescaled source which is smooth on the real line gives a smooth source
in the manuscript's original `[-1,1]` coordinate. -/
theorem contDiff_of_contDiff_sourceTaylorRescaled
    (f : ℝ → ℝ) (m : ℕ) (hf : ContDiff ℝ m (sourceTaylorRescaled f)) :
    ContDiff ℝ m f := by
  have heq : f = fun x => sourceTaylorRescaled f ((x + 1) / 2) := by
    funext x
    unfold sourceTaylorRescaled
    congr 1
    ring
  rw [heq]
  exact hf.comp (by fun_prop : ContDiff ℝ m (fun x : ℝ => (x + 1) / 2))

/-- A derivative envelope for the rescaled source controls each derivative
of its order-`M` Taylor remainder.  The loss is exactly the factorial for the
remaining Taylor order. -/
theorem norm_iteratedDeriv_sub_rescaledTaylor_le
    {g : ℝ → ℝ} (M m : ℕ) (hm : m ≤ M) {C : ℝ} (hC : 0 ≤ C)
    (hg : ContDiff ℝ (M + 1) g)
    (henvelope : ∀ y ∈ Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin (M + 1) g (Icc 0 1) y‖ ≤ C)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖iteratedDeriv m (g - taylorWithinEval g M (Icc 0 1) 0) t‖ ≤
      C / (M - m).factorial := by
  let q := M - m
  have hq : q + m = M := by
    dsimp [q]
    exact Nat.sub_add_cancel hm
  have hmM : m ≤ M + 1 := hm.trans (Nat.le_succ _)
  have hcont : ContDiffOn ℝ (q + 1)
      (iteratedDerivWithin m g (Icc 0 1)) (Icc 0 1) :=
    contDiffOn_iteratedDerivWithin_of_add_le (uniqueDiffOn_Icc (by norm_num))
      (q + 1) m ((hg.contDiffOn).of_le (by
        exact_mod_cast (by omega : q + 1 + m ≤ M + 1)))
  have henvelope' : ∀ y ∈ Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin (q + 1)
        (iteratedDerivWithin m g (Icc 0 1)) (Icc 0 1) y‖ ≤ C := by
    intro y hy
    rw [iteratedDerivWithin_iteratedDerivWithin_add]
    have horder : m + (q + 1) = M + 1 := by omega
    rw [horder]
    exact henvelope y hy
  have hTaylor := taylor_mean_remainder_bound
    (f := iteratedDerivWithin m g (Icc 0 1)) (a := (0 : ℝ)) (b := 1)
    (C := C) (n := q) (by norm_num) hcont ht henvelope'
  have hpow : t ^ (q + 1) ≤ 1 := pow_le_one₀ ht.1 ht.2
  have hTaylor' :
      ‖iteratedDerivWithin m g (Icc 0 1) t -
          taylorWithinEval (iteratedDerivWithin m g (Icc 0 1)) q (Icc 0 1) 0 t‖ ≤
        C / q.factorial := by
    calc
      ‖iteratedDerivWithin m g (Icc 0 1) t -
          taylorWithinEval (iteratedDerivWithin m g (Icc 0 1)) q (Icc 0 1) 0 t‖ ≤
          C * (t - 0) ^ (q + 1) / q.factorial := hTaylor
      _ ≤ C * 1 / q.factorial := by
        apply div_le_div_of_nonneg_right
        · simpa only [sub_zero] using mul_le_mul_of_nonneg_left hpow hC
        · positivity
      _ = C / q.factorial := by ring
  calc
    ‖iteratedDeriv m (g - taylorWithinEval g M (Icc 0 1) 0) t‖ =
        ‖iteratedDeriv m g t -
          taylorWithinEval (iteratedDerivWithin m g (Icc 0 1)) q (Icc 0 1) 0 t‖ := by
      rw [iteratedDeriv_sub
        ((hg.of_le (by exact_mod_cast hmM)).contDiffAt)
        ((contDiff_taylorWithinEval g M (Icc 0 1) 0 m).contDiffAt), ← hq,
        iteratedDeriv_taylorWithinEval_add]
    _ = ‖iteratedDerivWithin m g (Icc 0 1) t -
          taylorWithinEval (iteratedDerivWithin m g (Icc 0 1)) q (Icc 0 1) 0 t‖ := by
      rw [iteratedDerivWithin_eq_iteratedDeriv
        (uniqueDiffOn_Icc (by norm_num))
        ((hg.of_le (by exact_mod_cast hmM)).contDiffAt) ht]
    _ ≤ C / (M - m).factorial := by simpa only [q] using hTaylor'

/-- The original-coordinate derivatives of a source Taylor remainder are the
corresponding rescaled derivatives times the affine factor `2⁻ᵐ`. -/
theorem iteratedDeriv_sub_sourceTaylorPolynomial_eq_rescaledTaylor
    {f : ℝ → ℝ} (M m : ℕ)
    (hg : ContDiff ℝ m (sourceTaylorRescaled f)) (x : ℝ) :
    iteratedDeriv m (f - sourcePolynomialTest (sourceTaylorPolynomial f M)) x =
      (1 / 2 : ℝ) ^ m * iteratedDeriv m
        (sourceTaylorRescaled f -
          taylorWithinEval (sourceTaylorRescaled f) M (Icc 0 1) 0)
        ((x + 1) / 2) := by
  have heq : f - sourcePolynomialTest (sourceTaylorPolynomial f M) =
      fun x => (sourceTaylorRescaled f -
        taylorWithinEval (sourceTaylorRescaled f) M (Icc 0 1) 0) ((x + 1) / 2) := by
    funext y
    simp only [Pi.sub_apply]
    rw [sourcePolynomialTest_sourceTaylorPolynomial]
    congr 1
    unfold sourceTaylorRescaled
    ring
  rw [heq]
  let r := sourceTaylorRescaled f -
    taylorWithinEval (sourceTaylorRescaled f) M (Icc 0 1) 0
  have hr : ContDiff ℝ m r := hg.sub
    (contDiff_taylorWithinEval (sourceTaylorRescaled f) M (Icc 0 1) 0 m)
  have hshift : ContDiff ℝ m (fun y : ℝ => r (y + 1 / 2)) :=
    hr.comp (by fun_prop)
  have haffine : (fun y : ℝ => r ((y + 1) / 2)) =
      fun y => (fun z : ℝ => r (z + 1 / 2)) ((1 / 2 : ℝ) * y) := by
    funext y
    congr 1
    ring
  rw [show (fun y : ℝ => r ((y + 1) / 2)) = _ from haffine]
  rw [iteratedDeriv_comp_const_mul hshift (1 / 2 : ℝ),
    iteratedDeriv_comp_add_const]
  dsimp only [r]
  congr 2
  ring

/-- The explicit derivative-wise `H^10` envelope obtained from one rescaled
order-`M+1` derivative envelope. -/
def sourceTaylorH10DerivativeEnvelope (M : ℕ) (C : ℝ) (m : Fin 11) : ℝ :=
  (1 / 2 : ℝ) ^ m.1 * C / (M - m.1).factorial

/-- A rescaled derivative envelope gives a genuine smooth-core `H^10` bound
for the direct source Taylor remainder.  This is a direct Taylor statement,
not a Legendre-projection estimate. -/
theorem normalizedIntervalH10Norm_sub_sourceTaylorPolynomial_le_of_rescaled_envelope
    {f : ℝ → ℝ} (M : ℕ) (hM : 10 ≤ M) {C : ℝ} (hC : 0 ≤ C)
    (hg : ContDiff ℝ (M + 1) (sourceTaylorRescaled f))
    (henvelope : ∀ y ∈ Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin (M + 1) (sourceTaylorRescaled f) (Icc 0 1) y‖ ≤ C) :
    normalizedIntervalH10Norm
      (f - sourcePolynomialTest (sourceTaylorPolynomial f M))
      ((contDiff_of_contDiff_sourceTaylorRescaled f 10
        (hg.of_le (by exact_mod_cast hM.trans (Nat.le_succ _)))).sub
        (contDiff_sourcePolynomialTest (sourceTaylorPolynomial f M) 10)) ≤
      √(∑ m : Fin 11, sourceTaylorH10DerivativeEnvelope M C m ^ 2) := by
  apply normalizedIntervalH10Norm_sub_sourceTaylorPolynomial_le
    (contDiff_of_contDiff_sourceTaylorRescaled f 10
      (hg.of_le (by exact_mod_cast hM.trans (Nat.le_succ _)))) M
    (sourceTaylorH10DerivativeEnvelope M C)
  · intro m
    unfold sourceTaylorH10DerivativeEnvelope
    exact div_nonneg
      (mul_nonneg (pow_nonneg (by norm_num) _) hC) (by positivity)
  · intro m x hx
    have hm : m.1 ≤ M := (Nat.le_of_lt_succ m.2).trans hM
    have ht : (x + 1) / 2 ∈ Icc (0 : ℝ) 1 := by
      constructor <;> nlinarith [hx.1, hx.2]
    rw [iteratedDeriv_sub_sourceTaylorPolynomial_eq_rescaledTaylor M m.1
      (hg.of_le (by exact_mod_cast hm.trans (Nat.le_succ _)))]
    rw [norm_mul, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (by norm_num) _)]
    calc
      (1 / 2 : ℝ) ^ m.1 *
          ‖iteratedDeriv m.1
            (sourceTaylorRescaled f -
              taylorWithinEval (sourceTaylorRescaled f) M (Icc 0 1) 0)
            ((x + 1) / 2)‖ ≤
          (1 / 2 : ℝ) ^ m.1 * (C / (M - m.1).factorial) :=
        mul_le_mul_of_nonneg_left
          (norm_iteratedDeriv_sub_rescaledTaylor_le M m.1 hm hC hg henvelope ht)
          (pow_nonneg (by norm_num) _)
      _ = sourceTaylorH10DerivativeEnvelope M C m := by
        unfold sourceTaylorH10DerivativeEnvelope
        ring

/-- The actual outer sine source column has a direct smooth-core `H^10`
Taylor bound with the Faà di Bruno envelope already proved for that column. -/
theorem normalizedIntervalH10Norm_sub_outerFeature_sourceTaylorPolynomial_le
    {n r : ℕ} (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (k : Fin n) (M : ℕ) (hM : 10 ≤ M) :
    normalizedIntervalH10Norm
      (outerFeature fixed trainable k -
        sourcePolynomialTest (sourceTaylorPolynomial (outerFeature fixed trainable k) M))
      ((contDiff_of_contDiff_sourceTaylorRescaled (outerFeature fixed trainable k) 10
        ((contDiff_sourceTaylorRescaled_outerFeature (M + 1) fixed trainable k).of_le
          (by exact_mod_cast hM.trans (Nat.le_succ _)))).sub
        (contDiff_sourcePolynomialTest
          (sourceTaylorPolynomial (outerFeature fixed trainable k) M) 10)) ≤
      √(∑ m : Fin 11,
        sourceTaylorH10DerivativeEnvelope M
          (outerFeatureDerivativeEnvelope fixed trainable k (M + 1)) m ^ 2) := by
  exact normalizedIntervalH10Norm_sub_sourceTaylorPolynomial_le_of_rescaled_envelope
    M hM (outerFeatureDerivativeEnvelope_nonneg fixed trainable k (M + 1))
    (contDiff_sourceTaylorRescaled_outerFeature (M + 1) fixed trainable k)
    (fun y hy =>
      norm_iteratedDerivWithin_sourceTaylorRescaled_outerFeature_le
        (M + 1) fixed trainable k y hy)

/-- The cosine--outer-weight response column obeys the same genuine
smooth-core `H^10` direct-Taylor bound, with its explicit shifted-sine
envelope. -/
theorem normalizedIntervalH10Norm_sub_outerWeightCosineFeature_sourceTaylorPolynomial_le
    {n r : ℕ} (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (k : Fin n) (i : Fin r) (M : ℕ) (hM : 10 ≤ M) :
    normalizedIntervalH10Norm
      (outerWeightCosineFeature fixed trainable k i -
        sourcePolynomialTest
          (sourceTaylorPolynomial (outerWeightCosineFeature fixed trainable k i) M))
      ((contDiff_of_contDiff_sourceTaylorRescaled
        (outerWeightCosineFeature fixed trainable k i) 10
        ((contDiff_sourceTaylorRescaled_outerWeightCosineFeature (M + 1)
          fixed trainable k i).of_le
          (by exact_mod_cast hM.trans (Nat.le_succ _)))).sub
        (contDiff_sourcePolynomialTest
          (sourceTaylorPolynomial (outerWeightCosineFeature fixed trainable k i) M) 10)) ≤
      √(∑ m : Fin 11,
        sourceTaylorH10DerivativeEnvelope M
          (outerWeightCosineDerivativeEnvelope fixed trainable k i (M + 1)) m ^ 2) := by
  exact normalizedIntervalH10Norm_sub_sourceTaylorPolynomial_le_of_rescaled_envelope
    M hM (outerWeightCosineDerivativeEnvelope_nonneg fixed trainable k i (M + 1))
    (contDiff_sourceTaylorRescaled_outerWeightCosineFeature (M + 1) fixed trainable k i)
    (fun y hy =>
      norm_iteratedDerivWithin_sourceTaylorRescaled_outerWeightCosineFeature_le
        (M + 1) fixed trainable k i y hy)

end

end MMNNTrain
