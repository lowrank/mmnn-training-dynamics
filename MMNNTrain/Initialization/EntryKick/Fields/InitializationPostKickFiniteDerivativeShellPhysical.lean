import MMNNTrain.Initialization.EntryKick.Fields.InitializationPostKickFiniteDerivativeShell

/-!
# Physical-coordinate post-kick derivative shell

The source Taylor coordinate is the affine parametrization `t ↦ 2t - 1` of the
physical interval.  This file records its exact iterated-derivative scaling and removes
the auxiliary `2^m` from the finite post-kick derivative shell.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- Exact affine-chain-rule bridge between the Taylor coordinate on `[0,1]` and the
physical source coordinate on `[-1,1]`. -/
theorem iteratedDerivWithin_sourceTaylorRescaled_hiddenCoordinate_eq_pow_mul_physical
    {n r : ℕ} (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (i : Fin r) (m : ℕ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    iteratedDerivWithin m
        (sourceTaylorRescaled (hiddenCoordinate fixed trainable i)) (Icc (0 : ℝ) 1)
        ((x + 1) / 2) =
      (2 : ℝ) ^ m *
        iteratedDerivWithin m (hiddenCoordinate fixed trainable i) (Icc (-1 : ℝ) 1) x := by
  let f := hiddenCoordinate fixed trainable i
  have hf : ContDiff ℝ m f := by
    dsimp only [f]
    unfold hiddenCoordinate innerFeature
    fun_prop
  have hrescaled : ContDiff ℝ m (sourceTaylorRescaled f) := by
    simpa only [f] using contDiff_sourceTaylorRescaled_hiddenCoordinate m fixed trainable i
  have ht : (x + 1) / 2 ∈ Icc (0 : ℝ) 1 := by
    rcases hx with ⟨hxLower, hxUpper⟩
    constructor <;> linarith
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num))
      hrescaled.contDiffAt ht,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num))
      hf.contDiffAt hx]
  have hshift : ContDiff ℝ m (fun u : ℝ ↦ f (u - 1)) := hf.comp (by fun_prop)
  have haffine : sourceTaylorRescaled f = fun t : ℝ ↦ (fun u : ℝ ↦ f (u - 1)) (2 * t) := by
    funext t
    unfold sourceTaylorRescaled
    congr 1
  rw [haffine, iteratedDeriv_comp_const_mul hshift (2 : ℝ),
    iteratedDeriv_comp_sub_const]
  ring

/-- Literal physical-coordinate post-kick hidden-curve derivative vector. -/
noncomputable def initializationPostFirstKickPhysicalHiddenDerivativeVector
    {n r : ℕ} (target : RealTrigPolynomial) (expansion : ℝ)
    (z : InitializationCoordinate n r → ℝ) (m : ℕ) (x : ℝ) :
    EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 (fun i ↦
    iteratedDerivWithin m
      (hiddenCoordinate (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
          (etaKick n r expansion)) i)
      (Icc (-1 : ℝ) 1) x)

theorem initializationPostFirstKickPhysicalHiddenDerivativeVector_apply
    {n r : ℕ} (target : RealTrigPolynomial) (expansion : ℝ)
    (z : InitializationCoordinate n r → ℝ) (m : ℕ) (x : ℝ) (i : Fin r) :
    initializationPostFirstKickPhysicalHiddenDerivativeVector target expansion z m x i =
      iteratedDerivWithin m
        (hiddenCoordinate (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
            (etaKick n r expansion)) i)
        (Icc (-1 : ℝ) 1) x := by
  rfl

/-- Vector form of the affine-chain-rule identity. -/
theorem initializationPostFirstKickSourceRescaledHiddenDerivativeVector_half_add_eq_smul_physical
    {n r : ℕ} (target : RealTrigPolynomial) (expansion : ℝ)
    (z : InitializationCoordinate n r → ℝ) (m : ℕ) {x : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) :
    initializationPostFirstKickSourceRescaledHiddenDerivativeVector
        target expansion z m ((x + 1) / 2) =
      ((2 : ℝ) ^ m) •
        initializationPostFirstKickPhysicalHiddenDerivativeVector target expansion z m x := by
  ext i
  change iteratedDerivWithin m
      (sourceTaylorRescaled (hiddenCoordinate (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
          (etaKick n r expansion)) i))
      (Icc (0 : ℝ) 1) ((x + 1) / 2) =
    (2 : ℝ) ^ m * iteratedDerivWithin m
      (hiddenCoordinate (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
          (etaKick n r expansion)) i)
      (Icc (-1 : ℝ) 1) x
  exact iteratedDerivWithin_sourceTaylorRescaled_hiddenCoordinate_eq_pow_mul_physical
    (decodeInitialization z).1
    (simultaneousStep (decodeInitialization z).2
      (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
      (etaKick n r expansion)) i m hx

/-- The source-rescaled norm is exactly `2^m` times the physical derivative norm. -/
theorem norm_initializationPostFirstKickSourceRescaledHiddenDerivativeVector_half_add
    {n r : ℕ} (target : RealTrigPolynomial) (expansion : ℝ)
    (z : InitializationCoordinate n r → ℝ) (m : ℕ) {x : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) :
    ‖initializationPostFirstKickSourceRescaledHiddenDerivativeVector
      target expansion z m ((x + 1) / 2)‖ =
      (2 : ℝ) ^ m *
        ‖initializationPostFirstKickPhysicalHiddenDerivativeVector target expansion z m x‖ := by
  rw [initializationPostFirstKickSourceRescaledHiddenDerivativeVector_half_add_eq_smul_physical
    target expansion z m hx, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (by norm_num) m)]

/-- Full entry gives a physical-coordinate derivative bound with no auxiliary `2^m` loss. -/
theorem fullEntryEvent_norm_postFirstKick_physicalHiddenDerivative_le
    {n r : ℕ} (B A W H : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hH : 0 ≤ H)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) (expansion : ℝ)
    (m : ℕ) (hm : 0 < m) (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) :
    ‖initializationPostFirstKickPhysicalHiddenDerivativeVector target expansion z m x‖ ≤
      Real.sqrt (r : ℝ) *
        ((n : ℝ) * postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion) := by
  have ht : (x + 1) / 2 ∈ Icc (0 : ℝ) 1 := by
    rcases hx with ⟨hxLower, hxUpper⟩
    constructor <;> linarith
  have hrescaled := fullEntryEvent_norm_postFirstKick_sourceRescaledHiddenDerivative_le
    B A W H hB hA hW hH z hz target expansion m hm ((x + 1) / 2) ht
  have hnorm :=
    norm_initializationPostFirstKickSourceRescaledHiddenDerivativeVector_half_add
      target expansion z m hx
  have hpow : 0 < (2 : ℝ) ^ m := pow_pos (by norm_num) m
  apply (mul_le_mul_iff_of_pos_left hpow).mp
  calc
    (2 : ℝ) ^ m *
        ‖initializationPostFirstKickPhysicalHiddenDerivativeVector target expansion z m x‖ =
        ‖initializationPostFirstKickSourceRescaledHiddenDerivativeVector
          target expansion z m ((x + 1) / 2)‖ := hnorm.symm
    _ ≤ Real.sqrt (r : ℝ) *
        ((n : ℝ) * postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion *
          (2 : ℝ) ^ m) := hrescaled
    _ = (2 : ℝ) ^ m * (Real.sqrt (r : ℝ) *
        ((n : ℝ) * postFirstKickHiddenWeightCoordinateUpper
          n r B A W H target expansion)) := by ring

/-- The order-two-through-eight derivative shell in the manuscript's physical source
coordinate. -/
def initializationPostFirstKickFinitePhysicalDerivativeShellEvent
    (n r : ℕ) (B A W H : ℝ) (target : RealTrigPolynomial) (expansion : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  {z | ∀ m : ℕ, 2 ≤ m → m ≤ 8 → ∀ x ∈ Icc (-1 : ℝ) 1,
    ‖initializationPostFirstKickPhysicalHiddenDerivativeVector target expansion z m x‖ ≤
      Real.sqrt (r : ℝ) *
        ((n : ℝ) * postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion)}

/-- Full entry deterministically implies the literal physical derivative shell for all
manuscript orders `2 ≤ m ≤ 8`. -/
theorem fullEntryEvent_subset_initializationPostFirstKickFinitePhysicalDerivativeShellEvent
    {n r : ℕ} (B A W H : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hH : 0 ≤ H) (target : RealTrigPolynomial) (expansion : ℝ) :
    fullEntryEvent n r B A W H ⊆
      initializationPostFirstKickFinitePhysicalDerivativeShellEvent
        n r B A W H target expansion := by
  intro z hz m _hmLower _hmUpper x hx
  have hm : 0 < m := lt_of_lt_of_le (by norm_num) _hmLower
  exact fullEntryEvent_norm_postFirstKick_physicalHiddenDerivative_le
    B A W H hB hA hW hH z hz target expansion m hm x hx

end

end MMNNTrain
