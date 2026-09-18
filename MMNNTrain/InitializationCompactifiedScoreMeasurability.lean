import MMNNTrain.InitializationCompactifiedQuadraticRemainderL2Bound
import MMNNTrain.InitializationHiddenQuadraticRankCertificateCandidate

/-!
Joint measurability of the literal compactified first-kick score.

The score is an integral definition, but for a continuous target its existing
finite amplitude-polynomial expansion is the economical measurable form: its
linear and quadratic coefficients are already measurable in the exposed
non-amplitude environment.
-/

namespace MMNNTrain

noncomputable section

/-- The exact compactified score is jointly measurable in the exposed
non-amplitude environment and physical output-amplitude vector. -/
theorem measurable_uncurry_initialHiddenKickCompactifiedChordScore
    {n r : ℕ} (target : ℝ → ℝ) (fixed : FixedParameters n r) (x y : ℝ) (i : Fin r)
    (htarget : Continuous target) :
    Measurable (fun ea : NonAmplitudeEnvironment n r × (Fin n → ℝ) ↦
      initialHiddenKickCompactifiedChordScore ea.1 target ea.2 fixed x y i) := by
  let v : ℝ → ℝ := innerKernelCompactifiedChord fixed x y
  have hv : Continuous v := continuous_innerKernelCompactifiedChord_right fixed x y
  have hformula :
      (fun ea : NonAmplitudeEnvironment n r × (Fin n → ℝ) ↦
        initialHiddenKickCompactifiedChordScore ea.1 target ea.2 fixed x y i) =
        fun ea ↦
          (∑ l, ea.2 l * initialHiddenKickScoreLinearCoefficient ea.1 target v i l) +
            ∑ k, ∑ l, ea.2 k * ea.2 l *
              initialHiddenKickScoreQuadraticCoefficient ea.1 v i k l := by
    funext ea
    unfold initialHiddenKickCompactifiedChordScore
    exact initialHiddenKickScore_eq_amplitude_linear_add_quadratic_of_continuous
      ea.1 target ea.2 v i htarget hv
  rw [hformula]
  apply Measurable.add
  · apply Finset.measurable_sum
    intro l _
    exact ((measurable_pi_apply l).comp measurable_snd).mul
      ((measurable_initialHiddenKickScoreLinearCoefficient target v i l htarget.measurable
        hv.measurable).comp measurable_fst)
  · apply Finset.measurable_sum
    intro k _
    apply Finset.measurable_sum
    intro l _
    exact (((measurable_pi_apply k).comp measurable_snd).mul
      ((measurable_pi_apply l).comp measurable_snd)).mul
        ((measurable_initialHiddenKickScoreQuadraticCoefficient v i k l hv.measurable).comp
          measurable_fst)

/-- The physical amplitude map from standardized Euclidean coordinates is
measurable coordinatewise. -/
theorem measurable_physicalInitialAmplitudeOfEuclidean {n : ℕ} :
    Measurable (physicalInitialAmplitudeOfEuclidean :
      InitialAmplitudeEuclideanSpace n → Fin n → ℝ) := by
  unfold physicalInitialAmplitudeOfEuclidean
  refine measurable_pi_lambda _ fun k ↦ ?_
  change Measurable (fun xi : InitialAmplitudeEuclideanSpace n ↦
    (Real.sqrt (n : ℝ))⁻¹ * (EuclideanSpace.equiv (Fin n) ℝ xi) k)
  exact measurable_const.mul
    ((measurable_pi_apply k).comp
      (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.continuous.measurable)

/-- The literal compactified score after splitting a standardized amplitude
into exposed high and complementary Euclidean blocks is jointly measurable. -/
theorem measurable_initialHiddenKickCompactifiedChordScore_physicalHighComplement
    {n r : ℕ} (target : ℝ → ℝ) (fixed : FixedParameters n r) (x y : ℝ) (i : Fin r)
    (htarget : Continuous target) :
    Measurable (fun p : (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) ×
      InitialAmplitudeEuclideanSpace n ↦
      initialHiddenKickCompactifiedChordScore p.1.1 target
        (physicalInitialAmplitudeOfEuclidean p.1.2 + physicalInitialAmplitudeOfEuclidean p.2)
        fixed x y i) := by
  have hscore := measurable_uncurry_initialHiddenKickCompactifiedChordScore
    target fixed x y i htarget
  have hphysical := measurable_physicalInitialAmplitudeOfEuclidean (n := n)
  have hamp : Measurable (fun p :
      (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) ×
        InitialAmplitudeEuclideanSpace n ↦
      physicalInitialAmplitudeOfEuclidean p.1.2 + physicalInitialAmplitudeOfEuclidean p.2) := by
    refine measurable_pi_lambda _ fun k ↦ ?_
    have hhigh : Measurable (fun p :
        (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) ×
          InitialAmplitudeEuclideanSpace n ↦ physicalInitialAmplitudeOfEuclidean p.1.2 k) :=
      ((measurable_pi_apply k).comp hphysical).comp (measurable_snd.comp measurable_fst)
    have hcomplement : Measurable (fun p :
        (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) ×
          InitialAmplitudeEuclideanSpace n ↦ physicalInitialAmplitudeOfEuclidean p.2 k) :=
      ((measurable_pi_apply k).comp hphysical).comp measurable_snd
    exact hhigh.add hcomplement
  exact hscore.comp ((measurable_fst.comp measurable_fst).prodMk hamp)

/-- The literal compactified score of only the exposed high Euclidean block
is jointly measurable with its environment. -/
theorem measurable_initialHiddenKickCompactifiedChordScore_physicalHigh
    {n r : ℕ} (target : ℝ → ℝ) (fixed : FixedParameters n r) (x y : ℝ) (i : Fin r)
    (htarget : Continuous target) :
    Measurable (fun p : (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) ×
      InitialAmplitudeEuclideanSpace n ↦
      initialHiddenKickCompactifiedChordScore p.1.1 target
        (physicalInitialAmplitudeOfEuclidean p.1.2) fixed x y i) := by
  have hscore := measurable_uncurry_initialHiddenKickCompactifiedChordScore
    target fixed x y i htarget
  exact hscore.comp ((measurable_fst.comp measurable_fst).prodMk
    (measurable_physicalInitialAmplitudeOfEuclidean.comp (measurable_snd.comp measurable_fst)))

end

end MMNNTrain
