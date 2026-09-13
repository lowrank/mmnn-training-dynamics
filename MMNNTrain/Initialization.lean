import MMNNTrain.PopulationLoss
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.UniformOn

/-!
The manuscript's finite-index initialization law.

Mathlib's `ProbabilityTheory.uniformOn` is a normalized *counting* measure
and is therefore not the continuous uniform law on a real interval.  The
continuous laws below use normalized restricted Lebesgue measure instead.
For the Gaussian coordinates we use Mathlib's actual `gaussianReal 0 v`.
The finite product is represented on a coordinate-function sample space;
`decodeInitialization` turns one sample into the fixed and trainable MMNN
parameter blocks.
-/

namespace MMNNTrain

open MeasureTheory
open ProbabilityTheory
open scoped NNReal ENNReal

noncomputable section

/-- The full-period continuous uniform law used for each fixed outer phase. -/
def fullPeriodUniformMeasure : Measure ℝ :=
  (ENNReal.ofReal (2 * Real.pi))⁻¹ •
    volume.restrict (Set.Icc (-Real.pi) Real.pi)

/-- The full-period law has total mass one. -/
theorem fullPeriodUniformMeasure_univ : fullPeriodUniformMeasure Set.univ = 1 := by
  rw [fullPeriodUniformMeasure, Measure.smul_apply, Measure.restrict_apply_univ,
    Real.volume_Icc]
  rw [show Real.pi - -Real.pi = 2 * Real.pi by ring]
  exact ENNReal.inv_mul_cancel (by positivity) (by finiteness)

/-- The continuous uniform law on `[-1,1]` as a probability-measure value. -/
def unitIntervalUniform : ProbabilityMeasure ℝ :=
  ⟨normalizedIntervalMeasure, IsProbabilityMeasure.mk normalizedIntervalMeasure_univ⟩

/-- The continuous uniform law on `[-π,π]` as a probability-measure value. -/
def fullPeriodUniform : ProbabilityMeasure ℝ :=
  ⟨fullPeriodUniformMeasure, IsProbabilityMeasure.mk fullPeriodUniformMeasure_univ⟩

/-- The manuscript's variance `(3 r)^{-1}` for outer Gaussian rows. -/
def outerWeightVariance (r : ℕ) : ℝ≥0 := 1 / (3 * (r : ℝ≥0))

/-- The manuscript's variance `(3 n)^{-1}` for all initially trainable
Gaussian coordinates. -/
def trainableVariance (n : ℕ) : ℝ≥0 := 1 / (3 * (n : ℝ≥0))

/-- The outer-row scale has the displayed real value whenever the rank is
positive. -/
theorem outerWeightVariance_coe (r : ℕ) :
    (outerWeightVariance r : ℝ) = 1 / (3 * (r : ℝ)) := by
  simp only [outerWeightVariance, NNReal.coe_div, NNReal.coe_one, NNReal.coe_mul,
    NNReal.coe_ofNat, NNReal.coe_natCast]

/-- The trainable scale has the displayed real value whenever width is
positive. -/
theorem trainableVariance_coe (n : ℕ) :
    (trainableVariance n : ℝ) = 1 / (3 * (n : ℝ)) := by
  simp only [trainableVariance, NNReal.coe_div, NNReal.coe_one, NNReal.coe_mul,
    NNReal.coe_ofNat, NNReal.coe_natCast]

/-- The actual centered Gaussian marginal for an outer weight. -/
def outerWeightGaussian (r : ℕ) : ProbabilityMeasure ℝ :=
  ⟨gaussianReal 0 (outerWeightVariance r), by infer_instance⟩

/-- The actual centered Gaussian marginal for an initially trainable
coordinate. -/
def trainableGaussian (n : ℕ) : ProbabilityMeasure ℝ :=
  ⟨gaussianReal 0 (trainableVariance n), by infer_instance⟩

/-- One tag for each independent scalar random coordinate in the manuscript
initialization. -/
inductive InitializationCoordinate (n r : ℕ) where
  | innerFrequency : Fin n → InitializationCoordinate n r
  | innerPhase : Fin n → InitializationCoordinate n r
  | outerWeight : Fin n → Fin r → InitializationCoordinate n r
  | outerBias : Fin n → InitializationCoordinate n r
  | outputBias : InitializationCoordinate n r
  | outputAmplitude : Fin n → InitializationCoordinate n r
  | hiddenBias : Fin r → InitializationCoordinate n r
  | hiddenWeight : Fin r → Fin n → InitializationCoordinate n r
  deriving Fintype, DecidableEq

/-- The source-faithful marginal law selected by every coordinate tag. -/
def initializationMarginal (n r : ℕ) :
    InitializationCoordinate n r → ProbabilityMeasure ℝ
  | .innerFrequency _ => unitIntervalUniform
  | .innerPhase _ => unitIntervalUniform
  | .outerWeight _ _ => outerWeightGaussian r
  | .outerBias _ => fullPeriodUniform
  | .outputBias => trainableGaussian n
  | .outputAmplitude _ => trainableGaussian n
  | .hiddenBias _ => trainableGaussian n
  | .hiddenWeight _ _ => trainableGaussian n

/-- The independent finite product probability space for all initialization
coordinates. -/
def initializationProbabilitySpace (n r : ℕ) :
    ProbabilityMeasure (InitializationCoordinate n r → ℝ) :=
  ProbabilityMeasure.pi (initializationMarginal n r)

/-- Decode a coordinate sample into the model's fixed and trainable blocks. -/
def decodeInitialization {n r : ℕ} (z : InitializationCoordinate n r → ℝ) :
    FixedParameters n r × TrainableParameters n r :=
  ({ innerFrequency := fun j => z (.innerFrequency j)
     innerPhase := fun j => z (.innerPhase j)
     outerWeight := fun k i => z (.outerWeight k i)
     outerBias := fun k => z (.outerBias k) },
   { outputBias := z .outputBias
     outputAmplitude := fun k => z (.outputAmplitude k)
     hiddenBias := fun i => z (.hiddenBias i)
     hiddenWeight := fun i j => z (.hiddenWeight i j) })

/-- The canonical random map on the coordinate product space is the decoder
itself.  Its input law is `initializationProbabilitySpace`; a pushforward law
on the parameter structures awaits a chosen measurable-space equivalence for
those named record types. -/
def initializationRandomMap {n r : ℕ} :
    (InitializationCoordinate n r → ℝ) → FixedParameters n r × TrainableParameters n r :=
  decodeInitialization

end

end MMNNTrain
