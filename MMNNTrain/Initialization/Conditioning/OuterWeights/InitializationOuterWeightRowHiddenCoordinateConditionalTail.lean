import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightRowParametricLinearTail

/-!
The exact conditional Gaussian tail for one outer-weight row paired with the
actual hidden-coordinate vector at one fixed real source point.  The
coefficient vector is read from the complementary row environment, which
contains every coordinate used by a hidden coordinate.  No outer bias, outer
sine, complex circle, uniform-in-source, all-row, or dynamics claim is made.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- Embed an initialization coordinate known not to lie in outer-weight row
`k` into that row's complementary finite environment. -/
def outerWeightRowEnvironmentCoordinate {n r : ℕ} (k : Fin n)
    (c : InitializationCoordinate n r)
    (hc : ∀ i : Fin r, c ≠ .outerWeight k i) :
    (Finset.univ \ initializationOuterWeightRowCoordinates n r k :
      Finset (InitializationCoordinate n r)) :=
  ⟨c, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
    intro h
    rcases Finset.mem_image.mp h with ⟨i, -, rfl⟩
    exact hc i rfl⟩⟩

def outerWeightRowEnvironmentInnerFrequency {n r : ℕ} (k : Fin n)
    (j : Fin n) :
    ((Finset.univ \ initializationOuterWeightRowCoordinates n r k :
      Finset (InitializationCoordinate n r)) → ℝ) → ℝ :=
  fun e => e (outerWeightRowEnvironmentCoordinate k (.innerFrequency j) (by simp))

def outerWeightRowEnvironmentInnerPhase {n r : ℕ} (k : Fin n)
    (j : Fin n) :
    ((Finset.univ \ initializationOuterWeightRowCoordinates n r k :
      Finset (InitializationCoordinate n r)) → ℝ) → ℝ :=
  fun e => e (outerWeightRowEnvironmentCoordinate k (.innerPhase j) (by simp))

def outerWeightRowEnvironmentHiddenBias {n r : ℕ} (k : Fin n)
    (i : Fin r) :
    ((Finset.univ \ initializationOuterWeightRowCoordinates n r k :
      Finset (InitializationCoordinate n r)) → ℝ) → ℝ :=
  fun e => e (outerWeightRowEnvironmentCoordinate k (.hiddenBias i) (by simp))

def outerWeightRowEnvironmentHiddenWeight {n r : ℕ} (k : Fin n)
    (i : Fin r) (j : Fin n) :
    ((Finset.univ \ initializationOuterWeightRowCoordinates n r k :
      Finset (InitializationCoordinate n r)) → ℝ) → ℝ :=
  fun e => e (outerWeightRowEnvironmentCoordinate k (.hiddenWeight i j) (by simp))

/-- The actual hidden-coordinate vector at a fixed real source point,
evaluated entirely from the environment complementary to outer-weight row
`k`. -/
def outerWeightRowHiddenCoordinateCoefficient (n r : ℕ) (k : Fin n) (x : ℝ) :
    ((Finset.univ \ initializationOuterWeightRowCoordinates n r k :
      Finset (InitializationCoordinate n r)) → ℝ) → Fin r → ℝ :=
  fun e i => outerWeightRowEnvironmentHiddenBias k i e +
    ∑ j, outerWeightRowEnvironmentHiddenWeight k i j e *
      Real.sin (outerWeightRowEnvironmentInnerFrequency k j e * x +
        outerWeightRowEnvironmentInnerPhase k j e)

/-- The environment-defined coefficient vector is measurable. -/
theorem measurable_outerWeightRowHiddenCoordinateCoefficient
    (n r : ℕ) (k : Fin n) (x : ℝ) :
    Measurable (outerWeightRowHiddenCoordinateCoefficient n r k x) := by
  apply measurable_pi_lambda _
  intro i
  unfold outerWeightRowHiddenCoordinateCoefficient
    outerWeightRowEnvironmentHiddenBias outerWeightRowEnvironmentHiddenWeight
    outerWeightRowEnvironmentInnerFrequency outerWeightRowEnvironmentInnerPhase
  apply (measurable_pi_apply
    (outerWeightRowEnvironmentCoordinate k (.hiddenBias i) (by simp))).add
  apply Finset.measurable_sum
  intro j _
  let hweight : Measurable (fun e :
      (Finset.univ \ initializationOuterWeightRowCoordinates n r k :
        Finset (InitializationCoordinate n r)) → ℝ =>
      e (outerWeightRowEnvironmentCoordinate k (.hiddenWeight i j) (by simp))) :=
    measurable_pi_apply _
  let hfrequency : Measurable (fun e :
      (Finset.univ \ initializationOuterWeightRowCoordinates n r k :
        Finset (InitializationCoordinate n r)) → ℝ =>
      e (outerWeightRowEnvironmentCoordinate k (.innerFrequency j) (by simp))) :=
    measurable_pi_apply _
  let hphase : Measurable (fun e :
      (Finset.univ \ initializationOuterWeightRowCoordinates n r k :
        Finset (InitializationCoordinate n r)) → ℝ =>
      e (outerWeightRowEnvironmentCoordinate k (.innerPhase j) (by simp))) :=
    measurable_pi_apply _
  exact hweight.mul ((hfrequency.mul_const x).add hphase).sin

/-- Reading the coefficient vector from an actual sample's complementary
outer-row environment recovers its literal hidden-coordinate vector. -/
theorem outerWeightRowHiddenCoordinateCoefficient_apply_environment
    (n r : ℕ) (k : Fin n) (x : ℝ)
    (z : InitializationCoordinate n r → ℝ) (i : Fin r) :
    outerWeightRowHiddenCoordinateCoefficient n r k x
      (outerWeightRowEnvironmentTuple n r k z) i =
      hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x := by
  rfl

/-- The actual outer-row source linear functional at `x` has the parametric
conditional Gaussian law obtained by conditioning on every coordinate outside
that row. -/
theorem initialization_outerWeightRowHiddenCoordinateLinearFunctional_hasCondDistrib
    (n r : ℕ) (k : Fin n) (x : ℝ) :
    HasCondDistrib
      (fun z : InitializationCoordinate n r → ℝ =>
        ∑ i, hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x *
          z (.outerWeight k i))
      (outerWeightRowEnvironmentTuple n r k)
      (initializationOuterWeightRowParametricLinearConditionalKernel n r k
        (outerWeightRowHiddenCoordinateCoefficient n r k x))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  rw [show (fun z : InitializationCoordinate n r → ℝ =>
      ∑ i, hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x *
        z (.outerWeight k i)) =
      (fun z => outerWeightRowLinearFunctional r
        (outerWeightRowHiddenCoordinateCoefficient n r k x
          (outerWeightRowEnvironmentTuple n r k z))
        (initializationOuterWeightRowVector n r k z)) by
      funext z
      unfold outerWeightRowLinearFunctional initializationOuterWeightRowVector
      apply Finset.sum_congr rfl
      intro i _
      rw [outerWeightRowHiddenCoordinateCoefficient_apply_environment]]
  exact initialization_outerWeightRowParametricLinearFunctional_hasCondDistrib n r k
    (outerWeightRowHiddenCoordinateCoefficient n r k x)
    (measurable_outerWeightRowHiddenCoordinateCoefficient n r k x)

/-- Pointwise in the complementary outer-row environment, the actual
fixed-source hidden-coordinate weighted row has the exact two-sided Gaussian
tail with its literal coefficient-dependent variance proxy. -/
theorem initializationOuterWeightRowHiddenCoordinateConditionalKernel_absTail_measure_le
    (n r : ℕ) (k : Fin n) (x : ℝ)
    (e : (Finset.univ \ initializationOuterWeightRowCoordinates n r k :
      Finset (InitializationCoordinate n r)) → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (initializationOuterWeightRowParametricLinearConditionalKernel n r k
      (outerWeightRowHiddenCoordinateCoefficient n r k x) e).real
      {y | ε ≤ |y|} ≤
      2 * Real.exp (-ε ^ 2 / (2 *
        (outerWeightLinearVarianceProxy r
          (outerWeightRowHiddenCoordinateCoefficient n r k x e) : ℝ))) := by
  exact initializationOuterWeightRowParametricLinearConditionalKernel_absTail_measure_le
    n r k (outerWeightRowHiddenCoordinateCoefficient n r k x)
    (measurable_outerWeightRowHiddenCoordinateCoefficient n r k x) e hε

end

end MMNNTrain
