import MMNNTrain.Initialization.Compression.Taylor.InitializationHiddenTaylorFixedOrderTail
import MMNNTrain.Initialization.ProbabilityBounds.InitializationParametricConditionalLaw

/-!
The exact conditional Gaussian law of an initialized hidden-coordinate chord.

After the complete complementary environment of one hidden-weight row is
fixed, the hidden bias cancels in a source chord.  What remains is a finite
linear form in that independent Gaussian row.  This module records that raw
product identity and its literal variance only; it makes no uniform chord,
small-ball, shell, or adaptive-dynamics assertion.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

noncomputable section

/-- Apply an environment-dependent coefficient vector to one hidden-weight
row. -/
def hiddenWeightRowParametricLinearFunctional {E : Type*} (n : ℕ)
    (a : E → Fin n → ℝ) : E × (Fin n → ℝ) → ℝ :=
  fun er => ∑ j, a er.1 j * er.2 j

/-- Measurability of the environment-dependent hidden-row linear form. -/
theorem measurable_hiddenWeightRowParametricLinearFunctional
    {E : Type*} [MeasurableSpace E] (n : ℕ) (a : E → Fin n → ℝ)
    (ha : Measurable a) :
    Measurable (hiddenWeightRowParametricLinearFunctional n a) := by
  unfold hiddenWeightRowParametricLinearFunctional
  apply Finset.measurable_sum
  intro j _
  exact ((measurable_pi_apply j).comp (ha.comp measurable_fst)).mul
    ((measurable_pi_apply j).comp measurable_snd)

/-- The conditional kernel obtained by reading a hidden-row coefficient
vector from its complete complementary initialization environment. -/
def initializationHiddenWeightRowParametricLinearConditionalKernel
    (n r : ℕ) (i : Fin r)
    (a : ((Finset.univ \ initializationHiddenWeightRowCoordinates n r i :
      Finset (InitializationCoordinate n r)) → ℝ) → Fin n → ℝ) :
    Kernel ((Finset.univ \ initializationHiddenWeightRowCoordinates n r i :
      Finset (InitializationCoordinate n r)) → ℝ) ℝ :=
  ((Kernel.id ×ₖ Kernel.const _
    ((initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
      (initializationHiddenWeightRowVector n r i))).map
    (hiddenWeightRowParametricLinearFunctional n a))

/-- The hidden-row linear form with measurable complementary-environment
coefficients has the displayed conditional law. -/
theorem initialization_hiddenWeightRowParametricLinearFunctional_hasCondDistrib
    (n r : ℕ) (i : Fin r)
    (a : ((Finset.univ \ initializationHiddenWeightRowCoordinates n r i :
      Finset (InitializationCoordinate n r)) → ℝ) → Fin n → ℝ)
    (ha : Measurable a) :
    HasCondDistrib
      (fun z : InitializationCoordinate n r → ℝ =>
        hiddenWeightRowParametricLinearFunctional n a
          (hiddenWeightRowEnvironmentTuple n r i z,
            initializationHiddenWeightRowVector n r i z))
      (hiddenWeightRowEnvironmentTuple n r i)
      (initializationHiddenWeightRowParametricLinearConditionalKernel n r i a)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  exact IndepFun.hasCondDistrib_parametric_map
    (initialization_hiddenWeightRowVector_indepFun_environment n r i)
    (by
      unfold hiddenWeightRowEnvironmentTuple
      exact measurable_pi_lambda _
        (fun j => measurable_pi_apply (j : InitializationCoordinate n r)))
    (by
      unfold initializationHiddenWeightRowVector
      exact measurable_pi_lambda _ fun j => measurable_pi_apply _)
    (hiddenWeightRowParametricLinearFunctional n a)
    (measurable_hiddenWeightRowParametricLinearFunctional n a ha)

/-- Evaluating the hidden-row parametric kernel at an environment leaves the
unconditional Gaussian row law pushed through that environment's coefficient
vector. -/
theorem initializationHiddenWeightRowParametricLinearConditionalKernel_apply
    (n r : ℕ) (i : Fin r)
    (a : ((Finset.univ \ initializationHiddenWeightRowCoordinates n r i :
      Finset (InitializationCoordinate n r)) → ℝ) → Fin n → ℝ)
    (ha : Measurable a)
    (e : (Finset.univ \ initializationHiddenWeightRowCoordinates n r i :
      Finset (InitializationCoordinate n r)) → ℝ) :
    initializationHiddenWeightRowParametricLinearConditionalKernel n r i a e =
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
        (fun z => hiddenWeightRowParametricLinearFunctional n a
          (e, initializationHiddenWeightRowVector n r i z)) := by
  unfold initializationHiddenWeightRowParametricLinearConditionalKernel
  rw [Kernel.map_apply _
    (measurable_hiddenWeightRowParametricLinearFunctional n a ha),
    Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod]
  have hmk : Measurable (fun row : Fin n → ℝ => (e, row)) :=
    measurable_const.prodMk measurable_id
  have hfun := measurable_hiddenWeightRowParametricLinearFunctional n a ha
  have hrow : Measurable (initializationHiddenWeightRowVector n r i) := by
    unfold initializationHiddenWeightRowVector
    exact measurable_pi_lambda _ fun j => measurable_pi_apply _
  rw [Measure.map_map hfun hmk]
  rw [Measure.map_map (hfun.comp hmk) hrow]
  rfl

/-- A deterministic linear combination of one initialized hidden-weight row
has a centered Gaussian law. -/
theorem initialization_hiddenWeight_row_weighted_hasGaussianLaw
    (n r : ℕ) (i : Fin r) (a : Fin n → ℝ) :
    HasGaussianLaw (fun z : InitializationCoordinate n r → ℝ =>
      ∑ j, a j * z (.hiddenWeight i j))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) :=
    initializationProbabilitySpace n r
  have hRaw : iIndepFun (fun j (z : InitializationCoordinate n r → ℝ) =>
      z (.hiddenWeight i j)) μ := by
    apply (initialization_iIndepFun n r).precomp
    intro j k hjk
    injection hjk
  have hScaled : iIndepFun (fun j (z : InitializationCoordinate n r → ℝ) =>
      a j * z (.hiddenWeight i j)) μ := by
    change iIndepFun (fun j => (fun x => a j * x) ∘
      fun z : InitializationCoordinate n r → ℝ => z (.hiddenWeight i j)) μ
    exact hRaw.comp (fun j x => a j * x) (fun j => measurable_const_mul (a j))
  simpa only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] using
    hScaled.hasGaussianLaw_fun_sum (fun j =>
      (initialization_hiddenWeight_hasLaw n r i j).hasGaussianLaw.fun_smul (a j))

/-- A deterministic linear combination of one initialized hidden-weight row
has mean zero. -/
theorem initialization_hiddenWeight_row_weighted_mean
    (n r : ℕ) (i : Fin r) (a : Fin n → ℝ) :
    ∫ z, (∑ j, a j * z (.hiddenWeight i j))
      ∂(initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) = 0 := by
  rw [integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro j _
    rw [integral_const_mul, (initialization_hiddenWeight_hasLaw n r i j).integral_eq]
    rw [integral_id_gaussianReal]
    ring
  · intro j _
    exact (initialization_hiddenWeight_hasLaw n r i j).hasGaussianLaw.integrable.const_mul (a j)

/-- The variance of a deterministic linear combination of one initialized
hidden-weight row is the common coordinate variance times the squared
coefficient norm. -/
theorem initialization_hiddenWeight_row_weighted_variance
    (n r : ℕ) (i : Fin r) (a : Fin n → ℝ) :
    Var[(fun z : InitializationCoordinate n r → ℝ =>
      ∑ j, a j * z (.hiddenWeight i j));
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))] =
      (trainableVariance n : ℝ) * ∑ j, a j ^ 2 := by
  let μ : Measure (InitializationCoordinate n r → ℝ) :=
    initializationProbabilitySpace n r
  have hRaw : iIndepFun (fun j (z : InitializationCoordinate n r → ℝ) =>
      z (.hiddenWeight i j)) μ := by
    apply (initialization_iIndepFun n r).precomp
    intro j k hjk
    injection hjk
  have hScaled : iIndepFun (fun j (z : InitializationCoordinate n r → ℝ) =>
      a j * z (.hiddenWeight i j)) μ := by
    change iIndepFun (fun j => (fun x => a j * x) ∘
      fun z : InitializationCoordinate n r → ℝ => z (.hiddenWeight i j)) μ
    exact hRaw.comp (fun j x => a j * x) (fun j => measurable_const_mul (a j))
  have hmem (j : Fin n) : MemLp
      (fun z : InitializationCoordinate n r → ℝ => a j * z (.hiddenWeight i j)) 2 μ :=
    (initialization_hiddenWeight_hasSubgaussianMGF n r i j).memLp 2 |>.const_mul (a j)
  have hpair : Set.Pairwise (↑(Finset.univ : Finset (Fin n)))
      (fun j k => (fun z : InitializationCoordinate n r → ℝ =>
        a j * z (.hiddenWeight i j)) ⟂ᵢ[μ]
        (fun z : InitializationCoordinate n r → ℝ =>
          a k * z (.hiddenWeight i k))) := by
    intro j hj k hk hjk
    exact hScaled.indepFun hjk
  change Var[(fun z : InitializationCoordinate n r → ℝ =>
    ∑ j, a j * z (.hiddenWeight i j)); μ] = _
  calc
    Var[(fun z : InitializationCoordinate n r → ℝ =>
        ∑ j, a j * z (.hiddenWeight i j)); μ] =
        Var[∑ j, (fun z : InitializationCoordinate n r → ℝ =>
          a j * z (.hiddenWeight i j)); μ] := by
          congr 1
          funext z
          simp only [Finset.sum_apply]
    _ = ∑ j, Var[(fun z : InitializationCoordinate n r → ℝ =>
          a j * z (.hiddenWeight i j)); μ] :=
      IndepFun.variance_sum (s := Finset.univ) (fun j _ => hmem j) hpair
    _ = ∑ j, a j ^ 2 * (trainableVariance n : ℝ) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [variance_const_mul,
        (initialization_hiddenWeight_hasLaw n r i j).variance_eq,
        variance_id_gaussianReal]
    _ = (trainableVariance n : ℝ) * ∑ j, a j ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring

/-- Pointwise in its complementary environment, the hidden-row conditional
kernel is exactly the centered Gaussian with the stated row-linear variance. -/
theorem initializationHiddenWeightRowParametricLinearConditionalKernel_apply_eq_gaussianReal
    (n r : ℕ) (i : Fin r)
    (a : ((Finset.univ \ initializationHiddenWeightRowCoordinates n r i :
      Finset (InitializationCoordinate n r)) → ℝ) → Fin n → ℝ)
    (ha : Measurable a)
    (e : (Finset.univ \ initializationHiddenWeightRowCoordinates n r i :
      Finset (InitializationCoordinate n r)) → ℝ) :
    initializationHiddenWeightRowParametricLinearConditionalKernel n r i a e =
      gaussianReal 0 (Real.toNNReal ((trainableVariance n : ℝ) *
        ∑ j, (a e j) ^ 2)) := by
  rw [initializationHiddenWeightRowParametricLinearConditionalKernel_apply n r i a ha e]
  change (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
      (fun z => ∑ j, a e j * z (.hiddenWeight i j)) = _
  rw [(initialization_hiddenWeight_row_weighted_hasGaussianLaw n r i (a e)).map_eq_gaussianReal]
  rw [initialization_hiddenWeight_row_weighted_mean,
    initialization_hiddenWeight_row_weighted_variance]

/-- Embed a coordinate outside hidden-weight row `i` into the corresponding
complete complementary environment. -/
def hiddenWeightRowEnvironmentCoordinate {n r : ℕ} (i : Fin r)
    (c : InitializationCoordinate n r)
    (hc : ∀ j : Fin n, c ≠ .hiddenWeight i j) :
    (Finset.univ \ initializationHiddenWeightRowCoordinates n r i :
      Finset (InitializationCoordinate n r)) :=
  ⟨c, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
    intro h
    rcases Finset.mem_image.mp h with ⟨j, -, rfl⟩
    exact hc j rfl⟩⟩

/-- The inner feature at a real source point, read from the complete
complementary environment of a hidden-weight row. -/
def hiddenWeightRowEnvironmentInnerFeature (n r : ℕ) (i : Fin r) (x : ℝ) :
    ((Finset.univ \ initializationHiddenWeightRowCoordinates n r i :
      Finset (InitializationCoordinate n r)) → ℝ) → Fin n → ℝ :=
  fun e j => Real.sin
    (e (hiddenWeightRowEnvironmentCoordinate i (.innerFrequency j) (by simp)) * x +
      e (hiddenWeightRowEnvironmentCoordinate i (.innerPhase j) (by simp)))

/-- The environment-defined inner-feature vector is measurable. -/
theorem measurable_hiddenWeightRowEnvironmentInnerFeature
    (n r : ℕ) (i : Fin r) (x : ℝ) :
    Measurable (hiddenWeightRowEnvironmentInnerFeature n r i x) := by
  apply measurable_pi_lambda _
  intro j
  unfold hiddenWeightRowEnvironmentInnerFeature
  let hfrequency : Measurable (fun e :
      (Finset.univ \ initializationHiddenWeightRowCoordinates n r i :
        Finset (InitializationCoordinate n r)) → ℝ =>
      e (hiddenWeightRowEnvironmentCoordinate i (.innerFrequency j) (by simp))) :=
    measurable_pi_apply _
  let hphase : Measurable (fun e :
      (Finset.univ \ initializationHiddenWeightRowCoordinates n r i :
        Finset (InitializationCoordinate n r)) → ℝ =>
      e (hiddenWeightRowEnvironmentCoordinate i (.innerPhase j) (by simp))) :=
    measurable_pi_apply _
  exact ((hfrequency.mul_const x).add hphase).sin

/-- Reading an inner feature from the hidden-row complementary environment
recovers the corresponding fixed inner feature of the raw sample. -/
theorem hiddenWeightRowEnvironmentInnerFeature_apply_environment
    (n r : ℕ) (i : Fin r) (x : ℝ)
    (z : InitializationCoordinate n r → ℝ) (j : Fin n) :
    hiddenWeightRowEnvironmentInnerFeature n r i x
      (hiddenWeightRowEnvironmentTuple n r i z) j =
      innerFeature (decodeInitialization z).1 j x := by
  rfl

/-- The coefficient vector of a hidden-coordinate source chord, read from
the complete complementary hidden-row environment. -/
def hiddenWeightRowInnerFeatureChordCoefficient
    (n r : ℕ) (i : Fin r) (x y : ℝ) :
    ((Finset.univ \ initializationHiddenWeightRowCoordinates n r i :
      Finset (InitializationCoordinate n r)) → ℝ) → Fin n → ℝ :=
  fun e j => hiddenWeightRowEnvironmentInnerFeature n r i x e j -
    hiddenWeightRowEnvironmentInnerFeature n r i y e j

/-- The hidden-coordinate chord coefficient is measurable in the complete
complementary hidden-row environment. -/
theorem measurable_hiddenWeightRowInnerFeatureChordCoefficient
    (n r : ℕ) (i : Fin r) (x y : ℝ) :
    Measurable (hiddenWeightRowInnerFeatureChordCoefficient n r i x y) := by
  apply measurable_pi_lambda _
  intro j
  exact ((measurable_pi_apply j).comp
    (measurable_hiddenWeightRowEnvironmentInnerFeature n r i x)).sub
    ((measurable_pi_apply j).comp
      (measurable_hiddenWeightRowEnvironmentInnerFeature n r i y))

/-- On a raw initialization sample, the hidden-coordinate source chord is
exactly the row-linear functional with the environment-read feature chord
coefficients. -/
theorem initialization_hiddenCoordinate_sub_eq_hiddenWeightRowInnerFeatureChord
    (n r : ℕ) (i : Fin r) (x y : ℝ)
    (z : InitializationCoordinate n r → ℝ) :
    hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x -
      hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i y =
      hiddenWeightRowParametricLinearFunctional n
        (hiddenWeightRowInnerFeatureChordCoefficient n r i x y)
        (hiddenWeightRowEnvironmentTuple n r i z,
          initializationHiddenWeightRowVector n r i z) := by
  unfold hiddenWeightRowParametricLinearFunctional
  calc
    hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x -
        hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i y =
        (∑ j, z (.hiddenWeight i j) * innerFeature (decodeInitialization z).1 j x) -
          ∑ j, z (.hiddenWeight i j) * innerFeature (decodeInitialization z).1 j y := by
            simp only [hiddenCoordinate, decodeInitialization_hiddenBias,
              decodeInitialization_hiddenWeight, add_sub_add_left_eq_sub]
    _ = ∑ j, (innerFeature (decodeInitialization z).1 j x -
          innerFeature (decodeInitialization z).1 j y) * z (.hiddenWeight i j) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← hiddenWeightRowEnvironmentInnerFeature_apply_environment n r i x z j,
        ← hiddenWeightRowEnvironmentInnerFeature_apply_environment n r i y z j]
      rfl

/-- The initialized hidden-coordinate source chord has the exact conditional
law obtained by integrating only its hidden-weight row. -/
theorem initialization_hiddenCoordinate_sub_hasCondDistrib_hiddenWeightRow
    (n r : ℕ) (i : Fin r) (x y : ℝ) :
    HasCondDistrib
      (fun z : InitializationCoordinate n r → ℝ =>
        hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x -
          hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i y)
      (hiddenWeightRowEnvironmentTuple n r i)
      (initializationHiddenWeightRowParametricLinearConditionalKernel n r i
        (hiddenWeightRowInnerFeatureChordCoefficient n r i x y))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  rw [show (fun z : InitializationCoordinate n r → ℝ =>
      hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x -
        hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i y) =
      (fun z => hiddenWeightRowParametricLinearFunctional n
        (hiddenWeightRowInnerFeatureChordCoefficient n r i x y)
        (hiddenWeightRowEnvironmentTuple n r i z,
          initializationHiddenWeightRowVector n r i z)) by
      funext z
      exact initialization_hiddenCoordinate_sub_eq_hiddenWeightRowInnerFeatureChord
        n r i x y z]
  exact initialization_hiddenWeightRowParametricLinearFunctional_hasCondDistrib n r i
    (hiddenWeightRowInnerFeatureChordCoefficient n r i x y)
    (measurable_hiddenWeightRowInnerFeatureChordCoefficient n r i x y)

/-- Pointwise in the complete complementary hidden-row environment, the
initial hidden-coordinate chord is a centered Gaussian with variance
`trainableVariance n * ∑_j (innerFeature_j x - innerFeature_j y)^2`. -/
theorem initializationHiddenCoordinateChordConditionalKernel_apply_eq_gaussianReal
    (n r : ℕ) (i : Fin r) (x y : ℝ)
    (e : (Finset.univ \ initializationHiddenWeightRowCoordinates n r i :
      Finset (InitializationCoordinate n r)) → ℝ) :
    initializationHiddenWeightRowParametricLinearConditionalKernel n r i
      (hiddenWeightRowInnerFeatureChordCoefficient n r i x y) e =
      gaussianReal 0 (Real.toNNReal ((trainableVariance n : ℝ) * ∑ j,
        (hiddenWeightRowEnvironmentInnerFeature n r i x e j -
          hiddenWeightRowEnvironmentInnerFeature n r i y e j) ^ 2)) := by
  simpa only [hiddenWeightRowInnerFeatureChordCoefficient] using
    initializationHiddenWeightRowParametricLinearConditionalKernel_apply_eq_gaussianReal
      n r i (hiddenWeightRowInnerFeatureChordCoefficient n r i x y)
      (measurable_hiddenWeightRowInnerFeatureChordCoefficient n r i x y) e

end

end MMNNTrain
