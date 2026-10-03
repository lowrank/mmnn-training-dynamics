import MMNNTrain.Initialization.EntryKick.Output.InitializationFirstKickTrainableBounds
import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenCoordinateTaylor
import MMNNTrain.Dynamics.Schedules.ScheduleParameters

/-!
# Finite post-kick hidden-derivative shell

The manuscript needs uniform hidden-curve derivative bounds for orders two through eight
after the first kick.  Lean's source Taylor coordinate parametrizes `[-1,1]` by `[0,1]`,
so its `m`th derivative contains the explicit harmless factor `2^m`.  Full entry bounds
every post-kick hidden-weight coordinate, and unit-frequency support then gives a common
finite-order Euclidean derivative shell without any additional probabilistic input.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- The common post-kick hidden-weight coordinate envelope on full entry. -/
def postFirstKickHiddenWeightCoordinateUpper
    (n r : ℕ) (B A W H : ℝ) (target : RealTrigPolynomial) (expansion : ℝ) : ℝ :=
  H + |etaKick n r expansion| * ((n : ℝ) * A * W) *
    (B + (n : ℝ) * A + target.coefficientSum)

theorem postFirstKickHiddenWeightCoordinateUpper_nonneg
    (n r : ℕ) (B A W H : ℝ) (target : RealTrigPolynomial) (expansion : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H) :
    0 ≤ postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion := by
  unfold postFirstKickHiddenWeightCoordinateUpper
  exact add_nonneg hH (mul_nonneg
    (mul_nonneg (abs_nonneg _) (mul_nonneg
      (mul_nonneg (Nat.cast_nonneg n) hA) hW))
    (add_nonneg (add_nonneg hB (mul_nonneg (Nat.cast_nonneg n) hA))
      target.coefficientSum_nonneg))

/-- The source-rescaled post-kick hidden-curve derivative as a Euclidean vector. -/
noncomputable def initializationPostFirstKickSourceRescaledHiddenDerivativeVector
    {n r : ℕ} (target : RealTrigPolynomial) (expansion : ℝ)
    (z : InitializationCoordinate n r → ℝ) (m : ℕ) (t : ℝ) :
    EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 (fun i ↦
    iteratedDerivWithin m
      (sourceTaylorRescaled (hiddenCoordinate (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
          (etaKick n r expansion)) i))
      (Icc (0 : ℝ) 1) t)

theorem initializationPostFirstKickSourceRescaledHiddenDerivativeVector_apply
    {n r : ℕ} (target : RealTrigPolynomial) (expansion : ℝ)
    (z : InitializationCoordinate n r → ℝ) (m : ℕ) (t : ℝ) (i : Fin r) :
    initializationPostFirstKickSourceRescaledHiddenDerivativeVector target expansion z m t i =
      iteratedDerivWithin m
        (sourceTaylorRescaled (hiddenCoordinate (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
            (etaKick n r expansion)) i))
        (Icc (0 : ℝ) 1) t := by
  rfl

/-- The Euclidean norm is the square root of the finite coordinate energy. -/
theorem norm_initializationPostFirstKickSourceRescaledHiddenDerivativeVector
    {n r : ℕ} (target : RealTrigPolynomial) (expansion : ℝ)
    (z : InitializationCoordinate n r → ℝ) (m : ℕ) (t : ℝ) :
    ‖initializationPostFirstKickSourceRescaledHiddenDerivativeVector
      target expansion z m t‖ =
      Real.sqrt (∑ i, |iteratedDerivWithin m
        (sourceTaylorRescaled (hiddenCoordinate (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
            (etaKick n r expansion)) i))
        (Icc (0 : ℝ) 1) t| ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp [initializationPostFirstKickSourceRescaledHiddenDerivativeVector,
    Real.norm_eq_abs]

/-- A full-entry sample has the expected `n * weightCap * 2^m` bound for every
coordinate of every positive-order post-kick source derivative. -/
theorem fullEntryEvent_abs_postFirstKick_sourceRescaledHiddenDerivative_le
    {n r : ℕ} (B A W H : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hH : 0 ≤ H)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) (expansion : ℝ)
    (m : ℕ) (hm : 0 < m) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (i : Fin r) :
    |iteratedDerivWithin m
        (sourceTaylorRescaled (hiddenCoordinate (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
            (etaKick n r expansion)) i))
        (Icc (0 : ℝ) 1) t| ≤
      (n : ℝ) * postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion *
        (2 : ℝ) ^ m := by
  let fixed := (decodeInitialization z).1
  let post := simultaneousStep (decodeInitialization z).2
    (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
    (etaKick n r expansion)
  let P := postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion
  have hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1 := by
    intro j
    exact abs_le.mpr
      ((fullEntryEvent_decoded_fixed_mem_compactUniformFixedBlock B A W H z hz).1 j)
  have hweight (j : Fin n) : |post.hiddenWeight i j| ≤ P := by
    simpa only [post, P, postFirstKickHiddenWeightCoordinateUpper] using
      fullEntryEvent_abs_populationGradientStep_hiddenWeight_le
        B A W H (etaKick n r expansion) hB hA hW z hz target i j
  have hP : 0 ≤ P := by
    simpa only [P] using postFirstKickHiddenWeightCoordinateUpper_nonneg
      n r B A W H target expansion hB hA hW hH
  have hterm (j : Fin n) :
      |post.hiddenWeight i j| * |2 * fixed.innerFrequency j| ^ m ≤
        P * (2 : ℝ) ^ m := by
    have htwo : |2 * fixed.innerFrequency j| ≤ (2 : ℝ) := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      nlinarith [hfrequency j, abs_nonneg (fixed.innerFrequency j)]
    exact mul_le_mul (hweight j) (pow_le_pow_left₀ (by positivity) htwo m)
      (pow_nonneg (abs_nonneg _) _) hP
  rw [← Real.norm_eq_abs]
  calc
    ‖iteratedDerivWithin m
        (sourceTaylorRescaled (hiddenCoordinate fixed post i)) (Icc (0 : ℝ) 1) t‖ ≤
        ∑ j, |post.hiddenWeight i j| * |2 * fixed.innerFrequency j| ^ m :=
      norm_iteratedDerivWithin_sourceTaylorRescaled_hiddenCoordinate_le
        m hm fixed post i t ht
    _ ≤ ∑ _j : Fin n, P * (2 : ℝ) ^ m := by
      apply Finset.sum_le_sum
      intro j _
      exact hterm j
    _ = (n : ℝ) * P * (2 : ℝ) ^ m := by
      simp [mul_assoc]

/-- Generic Euclidean post-kick derivative bound at every positive order. -/
theorem fullEntryEvent_norm_postFirstKick_sourceRescaledHiddenDerivative_le
    {n r : ℕ} (B A W H : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hH : 0 ≤ H)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) (expansion : ℝ)
    (m : ℕ) (hm : 0 < m) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖initializationPostFirstKickSourceRescaledHiddenDerivativeVector
      target expansion z m t‖ ≤
      Real.sqrt (r : ℝ) *
        ((n : ℝ) * postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion *
          (2 : ℝ) ^ m) := by
  let D := (n : ℝ) * postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion *
    (2 : ℝ) ^ m
  have hcoordinate (i : Fin r) :
      |iteratedDerivWithin m
        (sourceTaylorRescaled (hiddenCoordinate (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
            (etaKick n r expansion)) i))
        (Icc (0 : ℝ) 1) t| ≤ D := by
    simpa only [D] using
      fullEntryEvent_abs_postFirstKick_sourceRescaledHiddenDerivative_le
        B A W H hB hA hW hH z hz target expansion m hm t ht i
  have hP : 0 ≤ postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion := by
    exact postFirstKickHiddenWeightCoordinateUpper_nonneg
      n r B A W H target expansion hB hA hW hH
  have hD : 0 ≤ D := by
    dsimp only [D]
    positivity
  have henergy : (∑ i, |iteratedDerivWithin m
      (sourceTaylorRescaled (hiddenCoordinate (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
          (etaKick n r expansion)) i))
      (Icc (0 : ℝ) 1) t| ^ 2) ≤ (r : ℝ) * D ^ 2 := by
    calc
      (∑ i, |iteratedDerivWithin m
          (sourceTaylorRescaled (hiddenCoordinate (decodeInitialization z).1
            (simultaneousStep (decodeInitialization z).2
              (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
              (etaKick n r expansion)) i))
          (Icc (0 : ℝ) 1) t| ^ 2) ≤ ∑ _i : Fin r, D ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        exact pow_le_pow_left₀ (abs_nonneg _) (hcoordinate i) 2
      _ = (r : ℝ) * D ^ 2 := by simp
  rw [norm_initializationPostFirstKickSourceRescaledHiddenDerivativeVector]
  calc
    Real.sqrt (∑ i, |iteratedDerivWithin m
        (sourceTaylorRescaled (hiddenCoordinate (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
            (etaKick n r expansion)) i))
        (Icc (0 : ℝ) 1) t| ^ 2) ≤ Real.sqrt ((r : ℝ) * D ^ 2) :=
      Real.sqrt_le_sqrt henergy
    _ = Real.sqrt (r : ℝ) * D := by
      rw [Real.sqrt_mul (Nat.cast_nonneg r), Real.sqrt_sq_eq_abs, abs_of_nonneg hD]
    _ = Real.sqrt (r : ℝ) *
        ((n : ℝ) * postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion *
          (2 : ℝ) ^ m) := by rfl

/-- The concrete finite shell used for manuscript derivative orders two through eight. -/
def initializationPostFirstKickFiniteDerivativeShellEvent
    (n r : ℕ) (B A W H : ℝ) (target : RealTrigPolynomial) (expansion : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  {z | ∀ m : ℕ, 2 ≤ m → m ≤ 8 → ∀ t ∈ Icc (0 : ℝ) 1,
    ‖initializationPostFirstKickSourceRescaledHiddenDerivativeVector
      target expansion z m t‖ ≤
      Real.sqrt (r : ℝ) *
        ((n : ℝ) * postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion *
          (2 : ℝ) ^ 8)}

/-- Full entry deterministically implies the complete order-`2` through order-`8`
post-kick derivative shell. -/
theorem fullEntryEvent_subset_initializationPostFirstKickFiniteDerivativeShellEvent
    {n r : ℕ} (B A W H : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hH : 0 ≤ H)
    (target : RealTrigPolynomial) (expansion : ℝ) :
    fullEntryEvent n r B A W H ⊆
      initializationPostFirstKickFiniteDerivativeShellEvent
        n r B A W H target expansion := by
  intro z hz m hmLower hmUpper t ht
  have hmPos : 0 < m := lt_of_lt_of_le (by norm_num) hmLower
  have hmPow : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ 8 :=
    pow_le_pow_right₀ (by norm_num) hmUpper
  have hP : 0 ≤ postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion := by
    exact postFirstKickHiddenWeightCoordinateUpper_nonneg
      n r B A W H target expansion hB hA hW hH
  calc
    ‖initializationPostFirstKickSourceRescaledHiddenDerivativeVector
        target expansion z m t‖ ≤
      Real.sqrt (r : ℝ) *
        ((n : ℝ) * postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion *
          (2 : ℝ) ^ m) :=
      fullEntryEvent_norm_postFirstKick_sourceRescaledHiddenDerivative_le
        B A W H hB hA hW hH z hz target expansion m hmPos t ht
    _ ≤ Real.sqrt (r : ℝ) *
        ((n : ℝ) * postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion *
          (2 : ℝ) ^ 8) := by
      gcongr

end

end MMNNTrain
