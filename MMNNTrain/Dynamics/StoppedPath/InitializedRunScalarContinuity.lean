import MMNNTrain.Dynamics.Interfaces.InitializedMainTheorem
import MMNNTrain.Model.Initialization.InitializationDecodedJointRegularity

/-!
## Mathematical correspondence

Role: Actual-run measurability scaffold; no standalone manuscript label.
Mathematical content: At every finite time, the actual initialized GD iterate and its scalar loss
are continuous functions of the initialization sample.
Lean entry: `continuous_initializedPopulationGradientRun_lossTrace`.
Manuscript references (secondary): `thm: main`.
A supporting module is not by itself a proof of the full referenced paper statement.
-/

/-!
# Scalar continuity of the exact initialized population-gradient run

Reuse decoded gradient continuity through the concrete recurrence, without
adding topological instances to the named parameter records.
-/

namespace MMNNTrain

noncomputable section

/-- Encode the fixed sample and the actual trainable iterate in the existing
finite coordinate space. This is not a second dynamics. -/
def initializedRunCoordinateSample {n r : ℕ} (target : RealTrigPolynomial)
    (kick late : ℝ) (m : ℕ) (z : InitializationCoordinate n r → ℝ) :
    InitializationCoordinate n r → ℝ
  | .innerFrequency j => z (.innerFrequency j)
  | .innerPhase j => z (.innerPhase j)
  | .outerWeight k i => z (.outerWeight k i)
  | .outerBias k => z (.outerBias k)
  | .outputBias => (initializedPopulationGradientRun target kick late z).trajectory m |>.outputBias
  | .outputAmplitude k =>
      ((initializedPopulationGradientRun target kick late z).trajectory m).outputAmplitude k
  | .hiddenBias i =>
      ((initializedPopulationGradientRun target kick late z).trajectory m).hiddenBias i
  | .hiddenWeight i j =>
      ((initializedPopulationGradientRun target kick late z).trajectory m).hiddenWeight i j

theorem decode_initializedRunCoordinateSample {n r : ℕ} (target : RealTrigPolynomial)
    (kick late : ℝ) (m : ℕ) (z : InitializationCoordinate n r → ℝ) :
    decodeInitialization (initializedRunCoordinateSample target kick late m z) =
      ((decodeInitialization z).1,
        (initializedPopulationGradientRun target kick late z).trajectory m) := rfl

/-- Every exact finite iterate depends continuously on the initialization
sample, in its finite-coordinate encoding. -/
theorem continuous_initializedRunCoordinateSample {n r : ℕ} (target : RealTrigPolynomial)
    (kick late : ℝ) (m : ℕ) :
    Continuous (initializedRunCoordinateSample (n := n) (r := r) target kick late m) := by
  induction m with
  | zero =>
      have h : initializedRunCoordinateSample (n := n) (r := r) target kick late 0 =
          id := by
        funext z c
        cases c <;> rfl
      rw [h]
      exact continuous_id
  | succ m ih =>
      let Z := initializedRunCoordinateSample (n := n) (r := r) target kick late m
      have heq := decode_initializedRunCoordinateSample (n := n) (r := r) target kick late m
      apply continuous_pi
      intro c
      cases c with
      | innerFrequency j => exact continuous_apply _
      | innerPhase j => exact continuous_apply _
      | outerWeight k i => exact continuous_apply _
      | outerBias k => exact continuous_apply _
      | outputBias =>
          have hg := continuous_decoded_populationGradient_outputBias Z ih target.continuous_eval
          simp only [Z, heq] at hg
          change Continuous (fun z ↦
            ((initializedPopulationGradientRun target kick late z).trajectory m).outputBias -
              learningRate kick late m * (populationGradient (decodeInitialization z).1
                ((initializedPopulationGradientRun target kick late z).trajectory m)
                target.eval).outputBias)
          exact ((continuous_apply .outputBias).comp ih).sub (continuous_const.mul hg)
      | outputAmplitude k =>
          have hg := continuous_decoded_populationGradient_outputAmplitude Z ih
            target.continuous_eval k
          simp only [Z, heq] at hg
          change Continuous (fun z ↦
            ((initializedPopulationGradientRun target kick late z).trajectory m).outputAmplitude k -
              learningRate kick late m * (populationGradient (decodeInitialization z).1
                ((initializedPopulationGradientRun target kick late z).trajectory m)
                target.eval).outputAmplitude k)
          exact ((continuous_apply (.outputAmplitude k)).comp ih).sub (continuous_const.mul hg)
      | hiddenBias i =>
          have hg := continuous_decoded_populationGradient_hiddenBias Z ih target.continuous_eval i
          simp only [Z, heq] at hg
          change Continuous (fun z ↦
            ((initializedPopulationGradientRun target kick late z).trajectory m).hiddenBias i -
              learningRate kick late m * (populationGradient (decodeInitialization z).1
                ((initializedPopulationGradientRun target kick late z).trajectory m)
                target.eval).hiddenBias i)
          exact ((continuous_apply (.hiddenBias i)).comp ih).sub (continuous_const.mul hg)
      | hiddenWeight i j =>
          have hg := continuous_decoded_populationGradient_hiddenWeight Z ih
            target.continuous_eval i j
          simp only [Z, heq] at hg
          change Continuous (fun z ↦
            ((initializedPopulationGradientRun target kick late z).trajectory m).hiddenWeight i j -
              learningRate kick late m * (populationGradient (decodeInitialization z).1
                ((initializedPopulationGradientRun target kick late z).trajectory m)
                target.eval).hiddenWeight i j)
          exact ((continuous_apply (.hiddenWeight i j)).comp ih).sub (continuous_const.mul hg)

/-- The actual population loss at every source iterate is a continuous scalar
random variable, not merely a formally defined outer-measure event. -/
theorem continuous_initializedPopulationGradientRun_lossTrace {n r : ℕ}
    (target : RealTrigPolynomial) (kick late : ℝ) (m : ℕ) :
    Continuous (fun z : InitializationCoordinate n r → ℝ ↦
      (initializedPopulationGradientRun target kick late z).lossTrace m) := by
  let Z := initializedRunCoordinateSample (n := n) (r := r) target kick late m
  have hZ := continuous_initializedRunCoordinateSample (n := n) (r := r) target kick late m
  have hr := continuous_uncurry_decoded_residual Z hZ target.continuous_eval
  have hi := continuous_parametric_normalizedInterval_integral_of_continuous
    (fun z x ↦ residual (decodeInitialization (Z z)).1
      (decodeInitialization (Z z)).2 target.eval x ^ 2)
    (by
      apply (hr.pow 2).congr
      intro px
      rfl)
  simp only [Z, decode_initializedRunCoordinateSample] at hi
  change Continuous (fun z ↦ (1 / 2 : ℝ) * ∫ x,
    residual (decodeInitialization z).1
      ((initializedPopulationGradientRun target kick late z).trajectory m) target.eval x ^ 2
        ∂normalizedIntervalMeasure)
  exact continuous_const.mul hi

#print axioms continuous_initializedRunCoordinateSample
#print axioms continuous_initializedPopulationGradientRun_lossTrace

end

end MMNNTrain
