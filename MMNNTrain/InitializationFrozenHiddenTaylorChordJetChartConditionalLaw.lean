import MMNNTrain.InitializationFrozenHiddenTaylorChordJetProjectedL2Covariance
import MMNNTrain.InitializationOuterWeightNormalFlatGaussianLaw

/-!
# Conditional chart-L² law of the actual frozen normal chord jet

The phase-exposed normal outer-weight matrix is sent through the concrete
finite chart synthesis. Its conditional law is the pushforward of the raw
independent Gaussian source by the environment-selected normal projection.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

instance (r : ℕ) : MeasurableSpace (FrozenChordJetChartL2 r) := borel _
instance (r : ℕ) : BorelSpace (FrozenChordJetChartL2 r) := ⟨rfl⟩

/-- The actual conditional law of the normal-projected ten-component chart
field, represented in the product-chart `L²` Hilbert space. -/
def actualFrozenChordJetChartL2ConditionalLaw
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target) :
    Measure (FrozenChordJetChartL2 r) :=
  (initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel
    n r M (e, A)).map
      (fun B ↦ frozenChordJetChartSynthesis (M := M)
        fixed hn hfrequency e A target htarget
          (outerWeightMatrixEuclideanCoordinates n r B))

/-- The actual conditional chart law is a finite linear image of the
independent flat raw outer-weight Gaussian law. -/
theorem actualFrozenChordJetChartL2ConditionalLaw_eq_flatGaussian_map
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target) :
    actualFrozenChordJetChartL2ConditionalLaw
      (M := M) fixed hn hfrequency e A target htarget =
      ((Measure.pi (fun _ : Fin n × Fin r ↦
        gaussianReal 0 (outerWeightVariance r))).map (WithLp.toLp 2)).map
          (fun x ↦ frozenChordJetChartSynthesis (M := M)
            fixed hn hfrequency e A target htarget
              (chordJetNormalSourceProjection n r M e x)) := by
  let S := frozenChordJetChartSynthesis (M := M)
    fixed hn hfrequency e A target htarget
  let C := outerWeightMatrixEuclideanCoordinates n r
  let N := outerWeightNormalFlatMap n r M e
  let μ := (Measure.pi (fun _ : Fin n × Fin r ↦
    gaussianReal 0 (outerWeightVariance r))).map (WithLp.toLp 2)
  have hSC : Measurable (fun B ↦ S (C B)) := S.measurable.comp C.measurable
  have hN : Measurable N := measurable_outerWeightNormalFlatMap n r M e
  unfold actualFrozenChordJetChartL2ConditionalLaw
  rw [initialization_hiddenTaylorNormalConditionalKernel_eq_flatGaussian_map]
  rw [Measure.map_map hSC hN]
  change μ.map ((fun B ↦ S (C B)) ∘ N) =
    μ.map (fun x ↦ S (chordJetNormalSourceProjection n r M e x))
  congr 1
  funext x
  exact congrArg S (chordJetNormalSourceProjection_eq_normalFlatMap n r M e x).symm

#print axioms actualFrozenChordJetChartL2ConditionalLaw_eq_flatGaussian_map

end

end MMNNTrain
