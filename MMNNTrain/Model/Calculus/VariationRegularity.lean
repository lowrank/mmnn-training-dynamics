import MMNNTrain.Model.Calculus.FirstVariation
import MMNNTrain.Model.Calculus.ResidualRegularity

/-!
Source-variable regularity for the exact MMNN first variation.  These finite
sum arguments provide the compact-interval integrability required before a
population-loss derivative can be interchanged with its source integral.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- A directional hidden-coordinate variation is continuous in the source. -/
theorem continuous_hiddenDirectionalVariation {n r : ℕ} (fixed : FixedParameters n r)
    (direction : TrainableParameters n r) (i : Fin r) :
    Continuous (hiddenDirectionalVariation fixed direction i) := by
  unfold hiddenDirectionalVariation
  apply continuous_const.add
  exact continuous_finsetSum Finset.univ fun j _ =>
    continuous_const.mul (continuous_innerFeature fixed j)

/-- Every directional outer-phase variation is continuous in the source. -/
theorem continuous_outerPhaseDirectionalVariation {n r : ℕ}
    (fixed : FixedParameters n r) (direction : TrainableParameters n r)
    (k : Fin n) :
    Continuous (outerPhaseDirectionalVariation fixed direction k) := by
  unfold outerPhaseDirectionalVariation
  exact continuous_finsetSum Finset.univ fun i _ =>
    continuous_const.mul (continuous_hiddenDirectionalVariation fixed direction i)

/-- The base-point first variation is continuous in the source variable. -/
theorem continuous_networkFirstVariation {n r : ℕ} (fixed : FixedParameters n r)
    (parameters direction : TrainableParameters n r) :
    Continuous (networkFirstVariation fixed parameters direction) := by
  unfold networkFirstVariation
  apply continuous_const.add
  exact continuous_finsetSum Finset.univ fun k _ =>
    (continuous_const.mul (continuous_outerFeature fixed parameters k)).add
      (continuous_const.mul
        ((Real.continuous_cos.comp (continuous_outerPhase fixed parameters k)).mul
          (continuous_outerPhaseDirectionalVariation fixed direction k)))

/-- At every fixed parameter-line time, the first variation remains
continuous in the source variable. -/
theorem continuous_networkFirstVariationAlong {n r : ℕ}
    (fixed : FixedParameters n r) (parameters direction : TrainableParameters n r)
    (t : ℝ) :
    Continuous (networkFirstVariationAlong fixed parameters direction t) := by
  unfold networkFirstVariationAlong
  apply continuous_const.add
  exact continuous_finsetSum Finset.univ fun k _ =>
    (continuous_const.mul
      (continuous_outerFeature fixed (parameterPerturb parameters direction t) k)).add
      (continuous_const.mul
        ((Real.continuous_cos.comp
          (continuous_outerPhase fixed (parameterPerturb parameters direction t) k)).mul
          (continuous_outerPhaseDirectionalVariation fixed direction k)))

/-- The first variation is jointly continuous in parameter-line time and
source.  This is the compact-domain form used for uniform domination. -/
theorem continuous_networkFirstVariationAlong_joint {n r : ℕ}
    (fixed : FixedParameters n r) (parameters direction : TrainableParameters n r) :
    Continuous (fun z : ℝ × ℝ =>
      networkFirstVariationAlong fixed parameters direction z.1 z.2) := by
  have hhidden (i : Fin r) : Continuous (fun z : ℝ × ℝ =>
      hiddenCoordinate fixed (parameterPerturb parameters direction z.1) i z.2) := by
    change Continuous (fun z : ℝ × ℝ =>
      parameters.hiddenBias i - (-z.1) * direction.hiddenBias i +
        ∑ j, (parameters.hiddenWeight i j - (-z.1) * direction.hiddenWeight i j) *
          innerFeature fixed j z.2)
    apply (continuous_const.sub (continuous_fst.neg.mul continuous_const)).add
    apply continuous_finsetSum Finset.univ
    intro j _
    exact (continuous_const.sub (continuous_fst.neg.mul continuous_const)).mul
      ((continuous_innerFeature fixed j).comp continuous_snd)
  have hphase (k : Fin n) : Continuous (fun z : ℝ × ℝ =>
      outerPhase fixed (parameterPerturb parameters direction z.1) k z.2) := by
    unfold outerPhase hiddenCurve
    apply continuous_const.add
    exact continuous_finsetSum Finset.univ fun i _ =>
      continuous_const.mul (hhidden i)
  have hfeature (k : Fin n) : Continuous (fun z : ℝ × ℝ =>
      outerFeature fixed (parameterPerturb parameters direction z.1) k z.2) := by
    unfold outerFeature
    exact Real.continuous_sin.comp (hphase k)
  have houtputAmplitude (k : Fin n) : Continuous (fun z : ℝ × ℝ =>
      (parameterPerturb parameters direction z.1).outputAmplitude k) := by
    change Continuous (fun z : ℝ × ℝ =>
      parameters.outputAmplitude k - (-z.1) * direction.outputAmplitude k)
    exact continuous_const.sub (continuous_fst.neg.mul continuous_const)
  have hdirectionalPhase (k : Fin n) : Continuous (fun z : ℝ × ℝ =>
      outerPhaseDirectionalVariation fixed direction k z.2) :=
    (continuous_outerPhaseDirectionalVariation fixed direction k).comp continuous_snd
  unfold networkFirstVariationAlong
  apply continuous_const.add
  exact continuous_finsetSum Finset.univ fun k _ =>
    (continuous_const.mul (hfeature k)).add
      ((houtputAmplitude k).mul ((Real.continuous_cos.comp (hphase k)).mul
        (hdirectionalPhase k)))

/-- Against a continuous target, the residual times the base first variation
is continuous in the source variable. -/
theorem continuous_residual_mul_networkFirstVariation {n r : ℕ}
    (fixed : FixedParameters n r) (parameters direction : TrainableParameters n r)
    {target : ℝ → ℝ} (htarget : Continuous target) :
    Continuous (fun x => residual fixed parameters target x *
      networkFirstVariation fixed parameters direction x) :=
  (continuous_residual fixed parameters htarget).mul
    (continuous_networkFirstVariation fixed parameters direction)

/-- The residual-first-variation product is integrable for the normalized
source measure whenever the target is continuous. -/
theorem integrable_residual_mul_networkFirstVariation_normalizedIntervalMeasure
    {n r : ℕ} (fixed : FixedParameters n r)
    (parameters direction : TrainableParameters n r) {target : ℝ → ℝ}
    (htarget : Continuous target) :
    Integrable (fun x => residual fixed parameters target x *
      networkFirstVariation fixed parameters direction x) normalizedIntervalMeasure := by
  rw [normalizedIntervalMeasure]
  have hI : IntegrableOn (fun x => residual fixed parameters target x *
      networkFirstVariation fixed parameters direction x) (Set.Icc (-1 : ℝ) 1) volume :=
    (continuous_residual_mul_networkFirstVariation fixed parameters direction htarget).integrableOn_Icc
  exact hI.smul_measure (by norm_num)

end

end MMNNTrain
