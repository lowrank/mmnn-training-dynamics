import MMNNTrain.Model.Target.TargetRegularity
import MMNNTrain.Model.Target.TrigonometricCrossOrthogonality
import MMNNTrain.Model.Target.TrigonometricMeanZero

/-!
Exact normalized pairings which recover the positive Fourier coefficients of
`RealTrigPolynomial`.  This is finite mode-by-mode algebra, not Parseval.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

private theorem integrable_normalized_of_continuous {f : ℝ → ℝ}
    (hf : Continuous f) : Integrable f normalizedIntervalMeasure := by
  rw [normalizedIntervalMeasure]
  exact hf.integrableOn_Icc.smul_measure (by norm_num)

namespace RealTrigPolynomial

/-- Pairing a target with its positive cosine mode recovers one half of the
corresponding cosine coefficient. -/
theorem normalized_integral_eval_mul_cos_pi_succ_eq_half_cosine
    (target : RealTrigPolynomial) (k : Fin target.degree) :
    (∫ x, target.eval x *
      Real.cos (Real.pi * ((k : ℝ) + 1) * x) ∂normalizedIntervalMeasure) =
      (1 / 2 : ℝ) * target.cosine k.succ := by
  let c : Fin target.degree → ℝ → ℝ := fun i x =>
    target.cosine i.succ * Real.cos (Real.pi * ((i : ℝ) + 1) * x)
  let s : Fin target.degree → ℝ → ℝ := fun i x =>
    target.sine i * Real.sin (Real.pi * ((i : ℝ) + 1) * x)
  let mode : ℝ → ℝ := fun x => Real.cos (Real.pi * ((k : ℝ) + 1) * x)
  let C : ℝ → ℝ := fun x => ∑ i, c i x
  let S : ℝ → ℝ := fun x => ∑ i, s i x
  have hCcont : Continuous C := by
    dsimp [C, c]
    fun_prop
  have hScont : Continuous S := by
    dsimp [S, s]
    fun_prop
  have hmodeCont : Continuous mode := by
    dsimp [mode]
    fun_prop
  have hCPairInt (i : Fin target.degree) :
      Integrable (fun x => c i x * mode x) normalizedIntervalMeasure := by
    apply integrable_normalized_of_continuous
    dsimp [c, mode]
    fun_prop
  have hSPairInt (i : Fin target.degree) :
      Integrable (fun x => s i x * mode x) normalizedIntervalMeasure := by
    apply integrable_normalized_of_continuous
    dsimp [s, mode]
    fun_prop
  have hCPair (i : Fin target.degree) :
      (∫ x, c i x * mode x ∂normalizedIntervalMeasure) =
        if i = k then (1 / 2 : ℝ) * target.cosine k.succ else 0 := by
    by_cases hik : i = k
    · subst i
      dsimp [c, mode]
      rw [show (fun x =>
          (target.cosine k.succ * Real.cos (Real.pi * ((k : ℝ) + 1) * x)) *
            Real.cos (Real.pi * ((k : ℝ) + 1) * x)) =
          fun x => target.cosine k.succ *
            Real.cos (Real.pi * ((k : ℝ) + 1) * x) ^ 2 by
              funext x; ring]
      rw [integral_const_mul]
      have hsq := normalized_integral_cos_pi_nat_sq (k.val + 1)
        (Nat.succ_pos k.val)
      simp only [Nat.cast_add, Nat.cast_one] at hsq
      rw [hsq]
      simp
      ring
    · dsimp [c, mode]
      rw [show (fun x =>
          (target.cosine i.succ * Real.cos (Real.pi * ((i : ℝ) + 1) * x)) *
            Real.cos (Real.pi * ((k : ℝ) + 1) * x)) =
          fun x => target.cosine i.succ *
            (Real.cos (Real.pi * ((i : ℝ) + 1) * x) *
              Real.cos (Real.pi * ((k : ℝ) + 1) * x)) by
              funext x; ring]
      rw [integral_const_mul]
      have hne : i.val + 1 ≠ k.val + 1 := by omega
      have hzero := normalized_integral_cos_pi_nat_mul_cos_pi_nat_eq_zero
        (i.val + 1) (k.val + 1) (Nat.succ_pos i.val) (Nat.succ_pos k.val) hne
      simp only [Nat.cast_add, Nat.cast_one] at hzero
      rw [hzero, mul_zero]
      simp [hik]
  have hSPair (i : Fin target.degree) :
      (∫ x, s i x * mode x ∂normalizedIntervalMeasure) = 0 := by
    dsimp [s, mode]
    rw [show (fun x =>
        (target.sine i * Real.sin (Real.pi * ((i : ℝ) + 1) * x)) *
          Real.cos (Real.pi * ((k : ℝ) + 1) * x)) =
        fun x => target.sine i *
          (Real.sin (Real.pi * ((i : ℝ) + 1) * x) *
            Real.cos (Real.pi * ((k : ℝ) + 1) * x)) by
              funext x; ring]
    rw [integral_const_mul]
    have hzero := normalized_integral_sin_pi_nat_mul_cos_pi_nat_eq_zero
      (i.val + 1) (k.val + 1)
    simp only [Nat.cast_add, Nat.cast_one] at hzero
    rw [hzero, mul_zero]
  have hCMode : (∫ x, C x * mode x ∂normalizedIntervalMeasure) =
      (1 / 2 : ℝ) * target.cosine k.succ := by
    rw [show C = fun x => ∑ i, c i x by rfl]
    calc
      (∫ x, (∑ i, c i x) * mode x ∂normalizedIntervalMeasure) =
          ∫ x, ∑ i, c i x * mode x ∂normalizedIntervalMeasure := by
        apply integral_congr_ae
        filter_upwards [] with x
        rw [Finset.sum_mul]
      _ = ∑ i, ∫ x, c i x * mode x ∂normalizedIntervalMeasure := by
        rw [integral_finsetSum]
        intro i _
        exact hCPairInt i
      _ = (1 / 2 : ℝ) * target.cosine k.succ := by
        rw [Finset.sum_eq_single k]
        · simp [hCPair]
        · intro i _ hik
          rw [hCPair]
          simp [hik]
        · simp
  have hSMode : (∫ x, S x * mode x ∂normalizedIntervalMeasure) = 0 := by
    rw [show S = fun x => ∑ i, s i x by rfl]
    calc
      (∫ x, (∑ i, s i x) * mode x ∂normalizedIntervalMeasure) =
          ∫ x, ∑ i, s i x * mode x ∂normalizedIntervalMeasure := by
        apply integral_congr_ae
        filter_upwards [] with x
        rw [Finset.sum_mul]
      _ = ∑ i, ∫ x, s i x * mode x ∂normalizedIntervalMeasure := by
        rw [integral_finsetSum]
        intro i _
        exact hSPairInt i
      _ = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        exact hSPair i
  have hEval (x : ℝ) : target.eval x = (target.cosine 0 + C x) + S x := by
    unfold eval
    rw [Fin.sum_univ_succ]
    norm_num [Fin.val_zero]
    dsimp [C, S, c, s]
  have hConstMode :
      (∫ x, target.cosine 0 * mode x ∂normalizedIntervalMeasure) = 0 := by
    dsimp [mode]
    rw [integral_const_mul]
    have hzero := normalized_integral_cos_pi_nat_eq_zero (k.val + 1)
      (Nat.succ_pos k.val)
    simpa only [Nat.cast_add, Nat.cast_one] using
      (show target.cosine 0 *
          (∫ x, Real.cos (Real.pi * ((k.val + 1 : ℕ) : ℝ) * x)
            ∂normalizedIntervalMeasure) = 0 by rw [hzero, mul_zero])
  rw [show target.eval = fun x => (target.cosine 0 + C x) + S x by
    funext x
    exact hEval x]
  calc
    (∫ x, ((target.cosine 0 + C x) + S x) * mode x
      ∂normalizedIntervalMeasure) =
        (∫ x, (target.cosine 0 + C x) * mode x ∂normalizedIntervalMeasure) +
        ∫ x, S x * mode x ∂normalizedIntervalMeasure := by
      rw [show (fun x => ((target.cosine 0 + C x) + S x) * mode x) =
          fun x => (target.cosine 0 + C x) * mode x + S x * mode x by
            funext x; ring]
      exact integral_add
        (integrable_normalized_of_continuous ((continuous_const.add hCcont).mul hmodeCont))
        (integrable_normalized_of_continuous (hScont.mul hmodeCont))
    _ = ((∫ x, target.cosine 0 * mode x ∂normalizedIntervalMeasure) +
        ∫ x, C x * mode x ∂normalizedIntervalMeasure) +
        ∫ x, S x * mode x ∂normalizedIntervalMeasure := by
      rw [show (fun x => (target.cosine 0 + C x) * mode x) =
          fun x => target.cosine 0 * mode x + C x * mode x by
            funext x; ring]
      have hAdd := integral_add
        (f := fun x => target.cosine 0 * mode x)
        (g := fun x => C x * mode x)
        (integrable_normalized_of_continuous (continuous_const.mul hmodeCont))
        (integrable_normalized_of_continuous (hCcont.mul hmodeCont))
      rw [hAdd]
    _ = (1 / 2 : ℝ) * target.cosine k.succ := by
      rw [hConstMode, hCMode, hSMode]
      ring

/-- Pairing a target with its positive sine mode recovers one half of the
corresponding sine coefficient. -/
theorem normalized_integral_eval_mul_sin_pi_succ_eq_half_sine
    (target : RealTrigPolynomial) (k : Fin target.degree) :
    (∫ x, target.eval x *
      Real.sin (Real.pi * ((k : ℝ) + 1) * x) ∂normalizedIntervalMeasure) =
      (1 / 2 : ℝ) * target.sine k := by
  let c : Fin target.degree → ℝ → ℝ := fun i x =>
    target.cosine i.succ * Real.cos (Real.pi * ((i : ℝ) + 1) * x)
  let s : Fin target.degree → ℝ → ℝ := fun i x =>
    target.sine i * Real.sin (Real.pi * ((i : ℝ) + 1) * x)
  let mode : ℝ → ℝ := fun x => Real.sin (Real.pi * ((k : ℝ) + 1) * x)
  let C : ℝ → ℝ := fun x => ∑ i, c i x
  let S : ℝ → ℝ := fun x => ∑ i, s i x
  have hCcont : Continuous C := by
    dsimp [C, c]
    fun_prop
  have hScont : Continuous S := by
    dsimp [S, s]
    fun_prop
  have hmodeCont : Continuous mode := by
    dsimp [mode]
    fun_prop
  have hCPairInt (i : Fin target.degree) :
      Integrable (fun x => c i x * mode x) normalizedIntervalMeasure := by
    apply integrable_normalized_of_continuous
    dsimp [c, mode]
    fun_prop
  have hSPairInt (i : Fin target.degree) :
      Integrable (fun x => s i x * mode x) normalizedIntervalMeasure := by
    apply integrable_normalized_of_continuous
    dsimp [s, mode]
    fun_prop
  have hCPair (i : Fin target.degree) :
      (∫ x, c i x * mode x ∂normalizedIntervalMeasure) = 0 := by
    dsimp [c, mode]
    rw [show (fun x =>
        (target.cosine i.succ * Real.cos (Real.pi * ((i : ℝ) + 1) * x)) *
          Real.sin (Real.pi * ((k : ℝ) + 1) * x)) =
        fun x => target.cosine i.succ *
          (Real.sin (Real.pi * ((k : ℝ) + 1) * x) *
            Real.cos (Real.pi * ((i : ℝ) + 1) * x)) by
              funext x; ring]
    rw [integral_const_mul]
    have hzero := normalized_integral_sin_pi_nat_mul_cos_pi_nat_eq_zero
      (k.val + 1) (i.val + 1)
    simp only [Nat.cast_add, Nat.cast_one] at hzero
    rw [hzero, mul_zero]
  have hSPair (i : Fin target.degree) :
      (∫ x, s i x * mode x ∂normalizedIntervalMeasure) =
        if i = k then (1 / 2 : ℝ) * target.sine k else 0 := by
    by_cases hik : i = k
    · subst i
      dsimp [s, mode]
      rw [show (fun x =>
          (target.sine k * Real.sin (Real.pi * ((k : ℝ) + 1) * x)) *
            Real.sin (Real.pi * ((k : ℝ) + 1) * x)) =
          fun x => target.sine k *
            Real.sin (Real.pi * ((k : ℝ) + 1) * x) ^ 2 by
              funext x; ring]
      rw [integral_const_mul]
      have hsq := normalized_integral_sin_pi_nat_sq (k.val + 1)
        (Nat.succ_pos k.val)
      simp only [Nat.cast_add, Nat.cast_one] at hsq
      rw [hsq]
      simp
      ring
    · dsimp [s, mode]
      rw [show (fun x =>
          (target.sine i * Real.sin (Real.pi * ((i : ℝ) + 1) * x)) *
            Real.sin (Real.pi * ((k : ℝ) + 1) * x)) =
          fun x => target.sine i *
            (Real.sin (Real.pi * ((i : ℝ) + 1) * x) *
              Real.sin (Real.pi * ((k : ℝ) + 1) * x)) by
              funext x; ring]
      rw [integral_const_mul]
      have hne : i.val + 1 ≠ k.val + 1 := by omega
      have hzero := normalized_integral_sin_pi_nat_mul_sin_pi_nat_eq_zero
        (i.val + 1) (k.val + 1) (Nat.succ_pos i.val) (Nat.succ_pos k.val) hne
      simp only [Nat.cast_add, Nat.cast_one] at hzero
      rw [hzero, mul_zero]
      simp [hik]
  have hCMode : (∫ x, C x * mode x ∂normalizedIntervalMeasure) = 0 := by
    rw [show C = fun x => ∑ i, c i x by rfl]
    calc
      (∫ x, (∑ i, c i x) * mode x ∂normalizedIntervalMeasure) =
          ∫ x, ∑ i, c i x * mode x ∂normalizedIntervalMeasure := by
        apply integral_congr_ae
        filter_upwards [] with x
        rw [Finset.sum_mul]
      _ = ∑ i, ∫ x, c i x * mode x ∂normalizedIntervalMeasure := by
        rw [integral_finsetSum]
        intro i _
        exact hCPairInt i
      _ = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        exact hCPair i
  have hSMode : (∫ x, S x * mode x ∂normalizedIntervalMeasure) =
      (1 / 2 : ℝ) * target.sine k := by
    rw [show S = fun x => ∑ i, s i x by rfl]
    calc
      (∫ x, (∑ i, s i x) * mode x ∂normalizedIntervalMeasure) =
          ∫ x, ∑ i, s i x * mode x ∂normalizedIntervalMeasure := by
        apply integral_congr_ae
        filter_upwards [] with x
        rw [Finset.sum_mul]
      _ = ∑ i, ∫ x, s i x * mode x ∂normalizedIntervalMeasure := by
        rw [integral_finsetSum]
        intro i _
        exact hSPairInt i
      _ = (1 / 2 : ℝ) * target.sine k := by
        rw [Finset.sum_eq_single k]
        · simp [hSPair]
        · intro i _ hik
          rw [hSPair]
          simp [hik]
        · simp
  have hEval (x : ℝ) : target.eval x = (target.cosine 0 + C x) + S x := by
    unfold eval
    rw [Fin.sum_univ_succ]
    norm_num [Fin.val_zero]
    dsimp [C, S, c, s]
  have hConstMode :
      (∫ x, target.cosine 0 * mode x ∂normalizedIntervalMeasure) = 0 := by
    dsimp [mode]
    rw [integral_const_mul]
    have hzero := normalized_integral_sin_pi_nat_eq_zero (k.val + 1)
      (Nat.succ_pos k.val)
    simpa only [Nat.cast_add, Nat.cast_one] using
      (show target.cosine 0 *
          (∫ x, Real.sin (Real.pi * ((k.val + 1 : ℕ) : ℝ) * x)
            ∂normalizedIntervalMeasure) = 0 by rw [hzero, mul_zero])
  rw [show target.eval = fun x => (target.cosine 0 + C x) + S x by
    funext x
    exact hEval x]
  calc
    (∫ x, ((target.cosine 0 + C x) + S x) * mode x
      ∂normalizedIntervalMeasure) =
        (∫ x, (target.cosine 0 + C x) * mode x ∂normalizedIntervalMeasure) +
        ∫ x, S x * mode x ∂normalizedIntervalMeasure := by
      rw [show (fun x => ((target.cosine 0 + C x) + S x) * mode x) =
          fun x => (target.cosine 0 + C x) * mode x + S x * mode x by
            funext x; ring]
      exact integral_add
        (integrable_normalized_of_continuous ((continuous_const.add hCcont).mul hmodeCont))
        (integrable_normalized_of_continuous (hScont.mul hmodeCont))
    _ = ((∫ x, target.cosine 0 * mode x ∂normalizedIntervalMeasure) +
        ∫ x, C x * mode x ∂normalizedIntervalMeasure) +
        ∫ x, S x * mode x ∂normalizedIntervalMeasure := by
      rw [show (fun x => (target.cosine 0 + C x) * mode x) =
          fun x => target.cosine 0 * mode x + C x * mode x by
            funext x; ring]
      have hAdd := integral_add
        (f := fun x => target.cosine 0 * mode x)
        (g := fun x => C x * mode x)
        (integrable_normalized_of_continuous (continuous_const.mul hmodeCont))
        (integrable_normalized_of_continuous (hCcont.mul hmodeCont))
      rw [hAdd]
    _ = (1 / 2 : ℝ) * target.sine k := by
      rw [hConstMode, hCMode, hSMode]
      ring

end RealTrigPolynomial

end

end MMNNTrain
