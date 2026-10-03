import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightFlatGaussianLaw
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightEnvironmentHiddenTaylorGramSelector

/-!
# Normal-matrix conditional law as a projected flat Gaussian

The phase-exposed conditional normal matrix is the pushforward of the
independent flat outer-weight Gaussian by the fixed normal projector of that
environment. This is the law identity needed to transfer a finite synthesis
tail to the actual conditional fiber.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- Apply the environment's selected normal projection to each row of a
flattened outer-weight matrix. -/
def outerWeightNormalFlatMap (n r M : ℕ)
    (e : OuterWeightMatrixEnvironment n r) :
    EuclideanSpace ℝ (Fin n × Fin r) → (Fin n → Fin r → ℝ) :=
  fun x k i ↦ ∑ j : Fin r,
    outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M e i j * x (k, j)

/-- The flat normal projection is measurable. -/
theorem measurable_outerWeightNormalFlatMap (n r M : ℕ)
    (e : OuterWeightMatrixEnvironment n r) :
    Measurable (outerWeightNormalFlatMap n r M e) := by
  unfold outerWeightNormalFlatMap
  refine measurable_pi_lambda _ fun k ↦ measurable_pi_lambda _ fun i ↦ ?_
  exact Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (by fun_prop)

/-- The actual normal conditional kernel is exactly the fixed normal
projection of the independent flat Gaussian entry law. -/
theorem initialization_hiddenTaylorNormalConditionalKernel_eq_flatGaussian_map
    (n r M : ℕ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) :
    initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel
        n r M ep =
      ((Measure.pi (fun _ : Fin n × Fin r ↦
        gaussianReal 0 (outerWeightVariance r))).map (WithLp.toLp 2)).map
        (outerWeightNormalFlatMap n r M ep.1) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) :=
    initializationProbabilitySpace n r
  let G : (InitializationCoordinate n r → ℝ) →
      (Fin n → Fin r → ℝ) × (Fin n → Fin r → ℝ) := fun z ↦
    outerWeightMatrixParametricMatrixPairFunctional n r
      (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M)
      (outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M)
      (ep.1, initializationOuterWeightMatrix n r z)
  let F : (InitializationCoordinate n r → ℝ) → Fin n → Fin r → ℝ :=
    fun z ↦ (G z).snd
  let X : (InitializationCoordinate n r → ℝ) → EuclideanSpace ℝ (Fin n × Fin r) :=
    fun z ↦ WithLp.toLp 2 (fun p ↦ initializationOuterWeightMatrix n r z p.1 p.2)
  have hG : Measurable G := by
    exact (measurable_outerWeightMatrixParametricMatrixPairFunctional n r
      (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M)
      (outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M)
      (measurable_outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M)
      (measurable_outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M)).comp
        (measurable_const.prodMk (measurable_initializationOuterWeightMatrix n r))
  have hF : Measurable F := measurable_snd.comp hG
  have hX : Measurable X := by
    unfold X
    have hflat : Measurable (fun z ↦ (fun p : Fin n × Fin r ↦
        initializationOuterWeightMatrix n r z p.1 p.2)) := by
      refine measurable_pi_lambda _ fun p ↦ ?_
      have hrow : Measurable (fun z ↦ initializationOuterWeightMatrix n r z p.1) :=
        (measurable_pi_apply p.1).comp (measurable_initializationOuterWeightMatrix n r)
      exact (measurable_pi_apply p.2).comp hrow
    exact (by fun_prop : Measurable (WithLp.toLp 2 :
      (Fin n × Fin r → ℝ) → EuclideanSpace ℝ (Fin n × Fin r))).comp hflat
  have hkernel :
      initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel
        n r M ep = μ.map F := by
    unfold initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel
      initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionConditionalKernel
    rw [Kernel.prodMkRight_apply, Kernel.snd_apply,
      initializationOuterWeightMatrixParametricMatrixPairConditionalKernel_apply n r
        (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M)
        (outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M)
        (measurable_outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M)
        (measurable_outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M)]
    change (μ.map G).map Prod.snd = μ.map F
    rw [Measure.map_map measurable_snd hG]
    rfl
  have hFX : F = outerWeightNormalFlatMap n r M ep.1 ∘ X := by
    funext z
    rfl
  rw [hkernel, hFX, ← Measure.map_map
    (measurable_outerWeightNormalFlatMap n r M ep.1) hX]
  rw [initialization_outerWeightMatrixEuclidean_map_eq_pi_gaussian n r]

#print axioms initialization_hiddenTaylorNormalConditionalKernel_eq_flatGaussian_map

end

end MMNNTrain
