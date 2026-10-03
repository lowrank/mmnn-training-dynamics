import MMNNTrain.Model.Calculus.PopulationLoss
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.UniformOn

/-!
## Mathematical correspondence

Role: MMNN initialization-definition scaffold.
Mathematical content: The finite product of the specified Gaussian and uniform marginal laws defines
the actual initialization probability space.
Lean entry: `initializationProbabilitySpace`.
Manuscript references (secondary): `eq: initialization introduction`.
A supporting module is not by itself a proof of the full referenced paper statement.
-/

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

/-- Under the finite product law, projecting any coordinate has exactly its
selected manuscript marginal. -/
theorem initializationCoordinate_measurePreserving (n r : ℕ)
    (i : InitializationCoordinate n r) :
    MeasurePreserving (Function.eval i)
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationMarginal n r i : Measure ℝ) := by
  simpa only [initializationProbabilitySpace, ProbabilityMeasure.toMeasure_pi] using
    (measurePreserving_eval (fun i => (initializationMarginal n r i : Measure ℝ)) i)

/-- Equivalently, every coordinate evaluation has the prescribed standard
Mathlib distribution. -/
theorem initializationCoordinate_hasLaw (n r : ℕ)
    (i : InitializationCoordinate n r) :
    HasLaw (Function.eval i) (initializationMarginal n r i : Measure ℝ)
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) :=
  (initializationCoordinate_measurePreserving n r i).hasLaw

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

/-- Decoding returns the sampled inner frequency coordinate. -/
theorem decodeInitialization_innerFrequency {n r : ℕ}
    (z : InitializationCoordinate n r → ℝ) (j : Fin n) :
    (decodeInitialization z).1.innerFrequency j = z (.innerFrequency j) := rfl

/-- Decoding returns the sampled inner phase coordinate. -/
theorem decodeInitialization_innerPhase {n r : ℕ}
    (z : InitializationCoordinate n r → ℝ) (j : Fin n) :
    (decodeInitialization z).1.innerPhase j = z (.innerPhase j) := rfl

/-- Decoding returns the sampled outer matrix coordinate. -/
theorem decodeInitialization_outerWeight {n r : ℕ}
    (z : InitializationCoordinate n r → ℝ) (k : Fin n) (i : Fin r) :
    (decodeInitialization z).1.outerWeight k i = z (.outerWeight k i) := rfl

/-- Decoding returns the sampled full-period outer phase. -/
theorem decodeInitialization_outerBias {n r : ℕ}
    (z : InitializationCoordinate n r → ℝ) (k : Fin n) :
    (decodeInitialization z).1.outerBias k = z (.outerBias k) := rfl

/-- Decoding returns the sampled output bias. -/
theorem decodeInitialization_outputBias {n r : ℕ}
    (z : InitializationCoordinate n r → ℝ) :
    (decodeInitialization z).2.outputBias = z .outputBias := rfl

/-- Decoding returns the sampled output amplitude. -/
theorem decodeInitialization_outputAmplitude {n r : ℕ}
    (z : InitializationCoordinate n r → ℝ) (k : Fin n) :
    (decodeInitialization z).2.outputAmplitude k = z (.outputAmplitude k) := rfl

/-- Decoding returns the sampled hidden bias. -/
theorem decodeInitialization_hiddenBias {n r : ℕ}
    (z : InitializationCoordinate n r → ℝ) (i : Fin r) :
    (decodeInitialization z).2.hiddenBias i = z (.hiddenBias i) := rfl

/-- Decoding returns the sampled hidden weight. -/
theorem decodeInitialization_hiddenWeight {n r : ℕ}
    (z : InitializationCoordinate n r → ℝ) (i : Fin r) (j : Fin n) :
    (decodeInitialization z).2.hiddenWeight i j = z (.hiddenWeight i j) := rfl

end

end MMNNTrain
