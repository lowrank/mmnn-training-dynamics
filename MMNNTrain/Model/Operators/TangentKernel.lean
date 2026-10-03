import MMNNTrain.Model.Operators.TangentAlgebra
import Mathlib.Tactic

/-!
The finite pointwise Gram kernel of the MMNN tangent feature.  This is the
algebraic core of the later tangent-operator argument; no normalization or
probabilistic lower bound is built into this module.
-/

namespace MMNNTrain

noncomputable section

/-- The pointwise Euclidean/Frobenius Gram kernel of two MMNN tangent
features. -/
def tangentKernel {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) (x y : ℝ) : ℝ :=
  trainableInner (networkTangentFeature fixed parameters x)
    (networkTangentFeature fixed parameters y)

/-- A finite linear combination of pointwise tangent features, kept in the
four-block trainable-parameter representation. -/
def tangentFeatureCombination {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) {ι : Type*} [Fintype ι]
    (coefficient : ι → ℝ) (point : ι → ℝ) : TrainableParameters n r where
  outputBias := ∑ a, coefficient a *
    (networkTangentFeature fixed parameters (point a)).outputBias
  outputAmplitude := fun k => ∑ a, coefficient a *
    (networkTangentFeature fixed parameters (point a)).outputAmplitude k
  hiddenBias := fun i => ∑ a, coefficient a *
    (networkTangentFeature fixed parameters (point a)).hiddenBias i
  hiddenWeight := fun i j => ∑ a, coefficient a *
    (networkTangentFeature fixed parameters (point a)).hiddenWeight i j

/-- The tangent Gram kernel is symmetric. -/
theorem tangentKernel_comm {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) (x y : ℝ) :
    tangentKernel fixed parameters x y = tangentKernel fixed parameters y x :=
  trainableInner_comm _ _

/-- Pairing a finite tangent-feature combination in the left slot distributes
over its coefficients. -/
theorem trainableInner_tangentFeatureCombination_left
    {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) {ι : Type*} [Fintype ι]
    (coefficient : ι → ℝ) (point : ι → ℝ) (u : TrainableParameters n r) :
    trainableInner (tangentFeatureCombination fixed parameters coefficient point) u =
      ∑ a, coefficient a *
        trainableInner (networkTangentFeature fixed parameters (point a)) u := by
  classical
  have hBias :
      (∑ a, coefficient a *
        (networkTangentFeature fixed parameters (point a)).outputBias) * u.outputBias =
      ∑ a, coefficient a *
        ((networkTangentFeature fixed parameters (point a)).outputBias * u.outputBias) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    ring
  have hAmplitude :
      (∑ k, (∑ a, coefficient a *
        (networkTangentFeature fixed parameters (point a)).outputAmplitude k) *
          u.outputAmplitude k) =
      ∑ a, coefficient a * ∑ k,
        (networkTangentFeature fixed parameters (point a)).outputAmplitude k *
          u.outputAmplitude k := by
    calc
      (∑ k, (∑ a, coefficient a *
        (networkTangentFeature fixed parameters (point a)).outputAmplitude k) *
          u.outputAmplitude k) =
          ∑ k, ∑ a, (coefficient a *
            (networkTangentFeature fixed parameters (point a)).outputAmplitude k) *
              u.outputAmplitude k := by
            apply Finset.sum_congr rfl
            intro k _
            rw [Finset.sum_mul]
      _ = ∑ a, ∑ k, (coefficient a *
            (networkTangentFeature fixed parameters (point a)).outputAmplitude k) *
              u.outputAmplitude k := by
            rw [Finset.sum_comm]
      _ = ∑ a, coefficient a * ∑ k,
          (networkTangentFeature fixed parameters (point a)).outputAmplitude k *
            u.outputAmplitude k := by
            apply Finset.sum_congr rfl
            intro a _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro k _
            ring
  have hHiddenBias :
      (∑ i, (∑ a, coefficient a *
        (networkTangentFeature fixed parameters (point a)).hiddenBias i) *
          u.hiddenBias i) =
      ∑ a, coefficient a * ∑ i,
        (networkTangentFeature fixed parameters (point a)).hiddenBias i * u.hiddenBias i := by
    calc
      (∑ i, (∑ a, coefficient a *
        (networkTangentFeature fixed parameters (point a)).hiddenBias i) *
          u.hiddenBias i) =
          ∑ i, ∑ a, (coefficient a *
            (networkTangentFeature fixed parameters (point a)).hiddenBias i) *
              u.hiddenBias i := by
            apply Finset.sum_congr rfl
            intro i _
            rw [Finset.sum_mul]
      _ = ∑ a, ∑ i, (coefficient a *
            (networkTangentFeature fixed parameters (point a)).hiddenBias i) *
              u.hiddenBias i := by
            rw [Finset.sum_comm]
      _ = ∑ a, coefficient a * ∑ i,
          (networkTangentFeature fixed parameters (point a)).hiddenBias i * u.hiddenBias i := by
            apply Finset.sum_congr rfl
            intro a _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            ring
  have hHiddenWeight :
      (∑ i, ∑ j, (∑ a, coefficient a *
        (networkTangentFeature fixed parameters (point a)).hiddenWeight i j) *
          u.hiddenWeight i j) =
      ∑ a, coefficient a * ∑ i, ∑ j,
        (networkTangentFeature fixed parameters (point a)).hiddenWeight i j *
          u.hiddenWeight i j := by
    calc
      (∑ i, ∑ j, (∑ a, coefficient a *
        (networkTangentFeature fixed parameters (point a)).hiddenWeight i j) *
          u.hiddenWeight i j) =
          ∑ i, ∑ j, ∑ a, (coefficient a *
            (networkTangentFeature fixed parameters (point a)).hiddenWeight i j) *
              u.hiddenWeight i j := by
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro j _
            rw [Finset.sum_mul]
      _ = ∑ i, ∑ a, ∑ j, (coefficient a *
            (networkTangentFeature fixed parameters (point a)).hiddenWeight i j) *
              u.hiddenWeight i j := by
            apply Finset.sum_congr rfl
            intro i _
            rw [Finset.sum_comm]
      _ = ∑ a, ∑ i, ∑ j, (coefficient a *
            (networkTangentFeature fixed parameters (point a)).hiddenWeight i j) *
              u.hiddenWeight i j := by
            rw [Finset.sum_comm]
      _ = ∑ a, coefficient a * ∑ i, ∑ j,
          (networkTangentFeature fixed parameters (point a)).hiddenWeight i j *
            u.hiddenWeight i j := by
            apply Finset.sum_congr rfl
            intro a _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            ring
  unfold tangentFeatureCombination trainableInner
  rw [hBias, hAmplitude, hHiddenBias, hHiddenWeight]
  simp only [mul_add, Finset.sum_add_distrib]

/-- Pairing a finite tangent-feature combination in the right slot also
distributes over its coefficients. -/
theorem trainableInner_tangentFeatureCombination_right
    {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) {ι : Type*} [Fintype ι]
    (coefficient : ι → ℝ) (point : ι → ℝ) (u : TrainableParameters n r) :
    trainableInner u (tangentFeatureCombination fixed parameters coefficient point) =
      ∑ a, coefficient a *
        trainableInner u (networkTangentFeature fixed parameters (point a)) := by
  rw [trainableInner_comm, trainableInner_tangentFeatureCombination_left]
  apply Finset.sum_congr rfl
  intro a _
  rw [trainableInner_comm]

/-- The finite quadratic form of the tangent kernel is exactly the squared
trainable norm of the corresponding tangent-feature combination. -/
theorem tangentKernel_quadraticForm_eq_trainableNormSq
    {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) {ι : Type*} [Fintype ι]
    (coefficient : ι → ℝ) (point : ι → ℝ) :
    (∑ a, ∑ b, coefficient a * coefficient b *
      tangentKernel fixed parameters (point a) (point b)) =
      trainableNormSq (tangentFeatureCombination fixed parameters coefficient point) := by
  classical
  calc
    (∑ a, ∑ b, coefficient a * coefficient b *
      tangentKernel fixed parameters (point a) (point b)) =
        ∑ a, coefficient a * ∑ b, coefficient b *
          tangentKernel fixed parameters (point a) (point b) := by
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro b _
          ring
    _ = ∑ a, coefficient a *
        trainableInner (networkTangentFeature fixed parameters (point a))
          (tangentFeatureCombination fixed parameters coefficient point) := by
          apply Finset.sum_congr rfl
          intro a _
          change coefficient a * ∑ b, coefficient b *
              trainableInner (networkTangentFeature fixed parameters (point a))
                (networkTangentFeature fixed parameters (point b)) =
            coefficient a * trainableInner
              (networkTangentFeature fixed parameters (point a))
              (tangentFeatureCombination fixed parameters coefficient point)
          exact congrArg (coefficient a * ·)
            (trainableInner_tangentFeatureCombination_right fixed parameters coefficient point
              (networkTangentFeature fixed parameters (point a))).symm
    _ = trainableInner (tangentFeatureCombination fixed parameters coefficient point)
        (tangentFeatureCombination fixed parameters coefficient point) := by
          symm
          exact trainableInner_tangentFeatureCombination_left fixed parameters coefficient point _
    _ = trainableNormSq (tangentFeatureCombination fixed parameters coefficient point) := rfl

/-- Finite positive semidefiniteness of the pointwise MMNN tangent kernel. -/
theorem tangentKernel_quadraticForm_nonneg
    {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) {ι : Type*} [Fintype ι]
    (coefficient : ι → ℝ) (point : ι → ℝ) :
    0 ≤ ∑ a, ∑ b, coefficient a * coefficient b *
      tangentKernel fixed parameters (point a) (point b) := by
  rw [tangentKernel_quadraticForm_eq_trainableNormSq]
  exact trainableNormSq_nonneg _

end

end MMNNTrain
