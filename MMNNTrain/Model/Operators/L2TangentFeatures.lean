import MMNNTrain.Model.Operators.TangentIntegrability
import Mathlib.MeasureTheory.Function.L2Space

/-!
The scalar coordinate functions of the MMNN tangent feature as concrete
elements of the normalized source `L²` space.  This is deliberately only a
finite-coordinate realization: it does not introduce a covariance operator
or make a spectral assertion.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- One finite coordinate type for the four tangent-feature blocks. -/
inductive TangentCoordinate (n r : ℕ) where
  | outputBias : TangentCoordinate n r
  | outputAmplitude : Fin n → TangentCoordinate n r
  | hiddenBias : Fin r → TangentCoordinate n r
  | hiddenWeight : Fin r → Fin n → TangentCoordinate n r
  deriving Fintype, DecidableEq

/-- The four tangent-coordinate blocks as an explicit iterated sum.  This
equivalence lets finite `L²` energy sums return to the named MMNN blocks
without introducing a global coordinate space for trainable parameters. -/
def tangentCoordinateEquiv (n r : ℕ) :
    TangentCoordinate n r ≃ Unit ⊕ Fin n ⊕ Fin r ⊕ (Fin r × Fin n) where
  toFun
    | .outputBias => .inl ()
    | .outputAmplitude k => .inr (.inl k)
    | .hiddenBias i => .inr (.inr (.inl i))
    | .hiddenWeight i j => .inr (.inr (.inr (i, j)))
  invFun
    | .inl _ => .outputBias
    | .inr (.inl k) => .outputAmplitude k
    | .inr (.inr (.inl i)) => .hiddenBias i
    | .inr (.inr (.inr (i, j))) => .hiddenWeight i j
  left_inv c := by cases c <;> rfl
  right_inv q := by
    rcases q with _ | ⟨k | ⟨i | ⟨i, j⟩⟩⟩ <;> rfl

/-- Read a trainable four-block vector at a tangent-coordinate index. -/
def tangentFeatureCoordinateValue {n r : ℕ} (u : TrainableParameters n r) :
    TangentCoordinate n r → ℝ
  | .outputBias => u.outputBias
  | .outputAmplitude k => u.outputAmplitude k
  | .hiddenBias i => u.hiddenBias i
  | .hiddenWeight i j => u.hiddenWeight i j

/-- The scalar tangent feature belonging to one trainable coordinate. -/
def tangentCoordinateFeature {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) (c : TangentCoordinate n r) (x : ℝ) : ℝ :=
  tangentFeatureCoordinateValue (networkTangentFeature fixed parameters x) c

/-- The scalar coordinate expansion of the four-block tangent feature. -/
theorem tangentCoordinateFeature_eq_coordinateValue {n r : ℕ}
    (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    (c : TangentCoordinate n r) (x : ℝ) :
    tangentCoordinateFeature fixed parameters c x =
      tangentFeatureCoordinateValue (networkTangentFeature fixed parameters x) c := rfl

/-- Every scalar tangent coordinate is continuous in the source variable. -/
theorem continuous_tangentCoordinateFeature {n r : ℕ}
    (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    (c : TangentCoordinate n r) :
    Continuous (tangentCoordinateFeature fixed parameters c) := by
  cases c with
  | outputBias =>
      change Continuous (fun x => (networkTangentFeature fixed parameters x).outputBias)
      exact continuous_networkTangentFeature_outputBias fixed parameters
  | outputAmplitude k =>
      change Continuous (fun x => (networkTangentFeature fixed parameters x).outputAmplitude k)
      exact continuous_networkTangentFeature_outputAmplitude fixed parameters k
  | hiddenBias i =>
      change Continuous (fun x => (networkTangentFeature fixed parameters x).hiddenBias i)
      exact continuous_networkTangentFeature_hiddenBias fixed parameters i
  | hiddenWeight i j =>
      change Continuous (fun x => (networkTangentFeature fixed parameters x).hiddenWeight i j)
      exact continuous_networkTangentFeature_hiddenWeight fixed parameters i j

/-- Each scalar tangent coordinate belongs to the normalized source `L²`
space. -/
theorem tangentCoordinateFeature_memLpTwo {n r : ℕ}
    (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    (c : TangentCoordinate n r) :
    MemLp (tangentCoordinateFeature fixed parameters c) 2 normalizedIntervalMeasure := by
  rw [memLp_two_iff_integrable_sq
    (continuous_tangentCoordinateFeature fixed parameters c).aestronglyMeasurable]
  rw [normalizedIntervalMeasure]
  exact ((continuous_tangentCoordinateFeature fixed parameters c).pow 2).integrableOn_Icc
    |>.smul_measure (by norm_num)

/-- The concrete normalized `L²` representative of one tangent coordinate. -/
def tangentCoordinateFeatureL2 {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) (c : TangentCoordinate n r) :
    Lp ℝ 2 normalizedIntervalMeasure :=
  (tangentCoordinateFeature_memLpTwo fixed parameters c).toLp
    (tangentCoordinateFeature fixed parameters c)

/-- The `L²` representative agrees almost everywhere with the pointwise
tangent-coordinate feature. -/
theorem tangentCoordinateFeatureL2_coeFn_ae {n r : ℕ}
    (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    (c : TangentCoordinate n r) :
    tangentCoordinateFeatureL2 fixed parameters c =ᵐ[normalizedIntervalMeasure]
      tangentCoordinateFeature fixed parameters c :=
  (tangentCoordinateFeature_memLpTwo fixed parameters c).coeFn_toLp

end

end MMNNTrain
