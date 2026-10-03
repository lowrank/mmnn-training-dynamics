import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedBlockHiddenChordProfileHoeffding

/-!
The exact deterministic center of the uniform-block sine-chord profile.

Each hidden frequency/phase pair has the same two-coordinate uniform law.
Consequently the finite profile mean is exactly width times one fixed
two-uniform-coordinate chord integral.  This is the normalization needed for
the diagonal Gaussian-chord limit; no limiting claim is made here.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The common squared sine-chord expectation of one independent initial
frequency/phase pair. -/
def uniformSineChordSqMean (x y : ℝ) : ℝ :=
  ∫ u : Fin 2 → ℝ,
    (Real.sin (u 0 * x + u 1) - Real.sin (u 0 * y + u 1)) ^ 2
    ∂Measure.pi (fun _ : Fin 2 ↦ normalizedIntervalMeasure)

/-- One initial frequency/phase pair has the product of the two normalized
interval laws. -/
theorem initialization_uniformFixedBlockChordPair_hasLaw
    (n r : ℕ) (j : Fin n) :
    HasLaw (fun z q ↦ z (initializationUniformFixedBlockChordCoordinate n r j q))
      (Measure.pi (fun _ : Fin 2 ↦ normalizedIntervalMeasure))
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have hblock : iIndepFun
      (fun q (z : InitializationCoordinate n r → ℝ) ↦
        z (initializationUniformFixedBlockChordCoordinate n r j q)) μ := by
    apply (initialization_iIndepFun n r).precomp
    intro q s hqs
    fin_cases q <;> fin_cases s <;>
      simp only [initializationUniformFixedBlockChordCoordinate] at hqs
    all_goals aesop
  exact hblock.hasLaw_pi
    (fun q ↦ initialization_uniformFixedBlockChordCoordinate_hasLaw n r j q)

/-- Every summand of the finite uniform-block sine-chord profile has the
common deterministic chord mean. -/
theorem integral_initializationUniformFixedBlockHiddenChordProfileSummand_eq
    (n r : ℕ) (x y : ℝ) (j : Fin n) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))[
      initializationUniformFixedBlockHiddenChordProfileSummand n r x y j] =
      uniformSineChordSqMean x y := by
  let F : (Fin 2 → ℝ) → ℝ := fun u ↦
    (Real.sin (u 0 * x + u 1) - Real.sin (u 0 * y + u 1)) ^ 2
  have hF : AEStronglyMeasurable F
      (Measure.pi (fun _ : Fin 2 ↦ normalizedIntervalMeasure)) := by
    apply Measurable.aestronglyMeasurable
    dsimp only [F]
    fun_prop
  have hlaw := initialization_uniformFixedBlockChordPair_hasLaw n r j
  change (∫ z, F (fun q ↦ z (initializationUniformFixedBlockChordCoordinate n r j q))
    ∂(initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))) =
      ∫ u, F u ∂Measure.pi (fun _ : Fin 2 ↦ normalizedIntervalMeasure)
  simpa only [F, Function.comp_apply] using hlaw.integral_comp hF

/-- The deterministic finite profile center is width times the common
two-uniform-coordinate squared sine-chord expectation. -/
theorem initializationUniformFixedBlockHiddenChordProfileMean_eq_width_mul
    (n r : ℕ) (x y : ℝ) :
    initializationUniformFixedBlockHiddenChordProfileMean n r x y =
      (n : ℝ) * uniformSineChordSqMean x y := by
  unfold initializationUniformFixedBlockHiddenChordProfileMean
  calc
    ∑ j, (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))[
        initializationUniformFixedBlockHiddenChordProfileSummand n r x y j] =
        ∑ _j : Fin n, uniformSineChordSqMean x y := by
          apply Finset.sum_congr rfl
          intro j _
          exact integral_initializationUniformFixedBlockHiddenChordProfileSummand_eq n r x y j
    _ = (n : ℝ) * uniformSineChordSqMean x y := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end

end MMNNTrain
