import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightRowsFiberIndependence

/-!
# Flat Gaussian law of the raw outer-weight matrix

The matrix entries are independent Gaussians before the environment-selected
normal projection.  Flattening them into a Euclidean source preserves that
exact product law; this is the source law for a chart-Hilbert synthesis.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The actual raw outer-weight matrix has the product law of all its
independent scalar entries, in flat coordinates. -/
theorem initialization_outerWeightMatrixEuclidean_map_eq_pi_gaussian
    (n r : ℕ) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
        (fun z ↦ WithLp.toLp 2 (fun p : Fin n × Fin r ↦
          initializationOuterWeightMatrix n r z p.1 p.2)) =
      (Measure.pi (fun _ : Fin n × Fin r ↦
        gaussianReal 0 (outerWeightVariance r))).map (WithLp.toLp 2) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) :=
    initializationProbabilitySpace n r
  let X : (Fin n × Fin r) → (InitializationCoordinate n r → ℝ) → ℝ :=
    fun p z ↦ z (.outerWeight p.1 p.2)
  have hIndep : iIndepFun X μ := by
    apply (initialization_iIndepFun n r).precomp
    intro p q hpq
    injection hpq with h₁ h₂
    exact Prod.ext h₁ h₂
  have hLaw : HasLaw (fun z p ↦ X p z)
      (Measure.pi (fun _ : Fin n × Fin r ↦
        gaussianReal 0 (outerWeightVariance r))) μ := by
    exact hIndep.hasLaw_pi
      (fun p ↦ initialization_outerWeight_hasLaw n r p.1 p.2)
  have hX : Measurable (fun z ↦ (fun p ↦ X p z)) := by
    exact measurable_pi_lambda _ fun p ↦ measurable_pi_apply _
  calc
    μ.map (fun z ↦ WithLp.toLp 2 (fun p : Fin n × Fin r ↦
        initializationOuterWeightMatrix n r z p.1 p.2)) =
      (μ.map (fun z ↦ fun p ↦ X p z)).map (WithLp.toLp 2) := by
        rw [Measure.map_map (by fun_prop) hX]
        rfl
    _ = (Measure.pi (fun _ : Fin n × Fin r ↦
          gaussianReal 0 (outerWeightVariance r))).map (WithLp.toLp 2) := by
      rw [hLaw.map_eq]

#print axioms initialization_outerWeightMatrixEuclidean_map_eq_pi_gaussian

end

end MMNNTrain
