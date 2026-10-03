import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetNodeNormTail
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightNormalFlatGaussianLaw
import MMNNTrain.Initialization.Fields.ChordJets.InitializationChordJetActualNormalTensorChernoff

/-!
# Raw flat Gaussian law for a sampled normal chord node

The conditional normal matrix is a projected flat Gaussian.  The sampled
normal chord node applies that same projection, so projecting the input once
more leaves its value unchanged.  This identifies its conditional law with a
direct pushforward of the unprojected flat Gaussian source.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- Convert a flat Euclidean outer-weight source to its row matrix. -/
def chordNodeFlatMatrix (n r : ℕ) (x : EuclideanSpace ℝ (Fin n × Fin r)) :
    Fin n → Fin r → ℝ := fun k i ↦ x (k, i)

theorem measurable_chordNodeFlatMatrix (n r : ℕ) :
    Measurable (chordNodeFlatMatrix n r) := by
  unfold chordNodeFlatMatrix
  fun_prop

/-- The sampled normal chord vector is unchanged when each input row is
projected onto the selected normal complement first. -/
theorem chordNodeSampledNormalVector_normalFlatMap_eq_flatMatrix
    (n r M : ℕ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))
    (target : ℝ → ℝ) (u v : ℝ)
    (x : EuclideanSpace ℝ (Fin n × Fin r)) :
    chordNodeSampledNormalVector n r M ep target u v
      (outerWeightNormalFlatMap n r M ep.1 x) =
    chordNodeSampledNormalVector n r M ep target u v
      (chordNodeFlatMatrix n r x) := by
  let V := outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1
  let Q := outerWeightNormalProjection r V
  let d := chordNodeCoefficient (M := M) ep.1 ep.2 target u v
  have hrow (k : Fin n) :
      (EuclideanSpace.equiv (Fin r) ℝ).symm
        (outerWeightNormalFlatMap n r M ep.1 x k) =
      Q ((EuclideanSpace.equiv (Fin r) ℝ).symm (chordNodeFlatMatrix n r x k)) := by
    ext i
    exact outerWeightNormalFlatMap_row_eq_projection n r M ep.1 x k i
  have hnode (A : Fin n → Fin r → ℝ) :
      chordNodeSampledNormalVector n r M ep target u v A =
      Q (∑ k, d k • (EuclideanSpace.equiv (Fin r) ℝ).symm (A k)) :=
    frozenChordSampledNormalJet_zero_vector_eq_projectedResponse
      n r M ep.1 ep.2 A target u v
  rw [hnode, hnode]
  simp_rw [hrow]
  simp_rw [← map_smul]
  rw [← map_sum]
  have hmem : Q (∑ k, d k •
      (EuclideanSpace.equiv (Fin r) ℝ).symm (chordNodeFlatMatrix n r x k)) ∈ Vᗮ := by
    change (Vᗮ).starProjection _ ∈ Vᗮ
    exact Submodule.starProjection_apply_mem _ _
  change Q (Q _) = Q _
  change (Vᗮ).starProjection ((Vᗮ).starProjection _) = _
  exact Submodule.starProjection_eq_self_iff.mpr hmem

#print axioms chordNodeSampledNormalVector_normalFlatMap_eq_flatMatrix

/-- The unprojected Euclidean flat Gaussian source law. -/
def chordNodeFlatGaussianLaw (n r : ℕ) :
    Measure (EuclideanSpace ℝ (Fin n × Fin r)) :=
  (Measure.pi (fun _ : Fin n × Fin r ↦
    gaussianReal 0 (outerWeightVariance r))).map (WithLp.toLp 2)

/-- The selected conditional sampled-vector law is exactly the direct
pushforward of the raw flat Gaussian source.  The intermediate normal
projection disappears by the pointwise invariance above. -/
theorem chordNodeSampledNormalConditionalLaw_eq_flatGaussian_map
    (n r M : ℕ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))
    (target : ℝ → ℝ) (u v : ℝ) :
    chordNodeSampledNormalConditionalLaw n r M ep target u v =
      (chordNodeFlatGaussianLaw n r).map
        (fun x ↦ chordNodeSampledNormalVector n r M ep target u v
          (chordNodeFlatMatrix n r x)) := by
  let sample := chordNodeSampledNormalVector n r M ep target u v
  have hsample : Measurable sample :=
    measurable_chordNodeSampledNormalVector n r M ep target u v
  have hnormal : Measurable (outerWeightNormalFlatMap n r M ep.1) :=
    measurable_outerWeightNormalFlatMap n r M ep.1
  change ((initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel
    n r M) ep).map sample = _
  rw [initialization_hiddenTaylorNormalConditionalKernel_eq_flatGaussian_map]
  change ((chordNodeFlatGaussianLaw n r).map
    (outerWeightNormalFlatMap n r M ep.1)).map sample = _
  rw [Measure.map_map hsample hnormal]
  congr 1
  funext x
  exact chordNodeSampledNormalVector_normalFlatMap_eq_flatMatrix
    n r M ep target u v x

#print axioms chordNodeSampledNormalConditionalLaw_eq_flatGaussian_map

/-- A fixed-node rank-dimensional small-ball estimate directly under the
unprojected flat Gaussian source, with explicit covariance and energy data. -/
theorem measureReal_chordNode_flatGaussian_sampledNorm_energyFloor_le
    (n r M : ℕ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))
    (target : ℝ → ℝ) (u v : ℝ)
    (hrank : 2 * (M + 3) < r)
    (variance : NNReal) (hvariancePositive : 0 < variance)
    (hvariance : (variance : ℝ) = (outerWeightVariance r : ℝ) *
      ∑ k, chordNodeCoefficient (M := M) ep.1 ep.2 target u v k ^ 2)
    (energyFloor : ℝ)
    (hfloor : energyFloor ≤
      ∑ k, chordNodeCoefficient (M := M) ep.1 ep.2 target u v k ^ 2) :
    ((chordNodeFlatGaussianLaw n r).map
      (fun x ↦ chordNodeSampledNormalVector n r M ep target u v
        (chordNodeFlatMatrix n r x))).real
      {y | ‖y‖ ^ 2 ≤ energyFloor / 100} ≤
      Real.exp (-(r : ℝ) / 32) := by
  rw [← chordNodeSampledNormalConditionalLaw_eq_flatGaussian_map]
  exact measureReal_chordNode_sampledNorm_energyFloor_le
    n r M ep target u v hrank variance hvariancePositive hvariance energyFloor hfloor

#print axioms measureReal_chordNode_flatGaussian_sampledNorm_energyFloor_le

/-- Equivalent entrywise formulation under the independent product Gaussian,
before equipping the flat source with its Euclidean norm. -/
theorem measureReal_chordNode_piGaussian_sampledNorm_energyFloor_le
    (n r M : ℕ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))
    (target : ℝ → ℝ) (u v : ℝ)
    (hrank : 2 * (M + 3) < r)
    (variance : NNReal) (hvariancePositive : 0 < variance)
    (hvariance : (variance : ℝ) = (outerWeightVariance r : ℝ) *
      ∑ k, chordNodeCoefficient (M := M) ep.1 ep.2 target u v k ^ 2)
    (energyFloor : ℝ)
    (hfloor : energyFloor ≤
      ∑ k, chordNodeCoefficient (M := M) ep.1 ep.2 target u v k ^ 2) :
    ((Measure.pi (fun _ : Fin n × Fin r ↦
      gaussianReal 0 (outerWeightVariance r))).map
        (fun z ↦ chordNodeSampledNormalVector n r M ep target u v
          (chordNodeFlatMatrix n r (WithLp.toLp 2 z)))).real
      {y | ‖y‖ ^ 2 ≤ energyFloor / 100} ≤
      Real.exp (-(r : ℝ) / 32) := by
  have hsample : Measurable (fun x ↦ chordNodeSampledNormalVector n r M ep target u v
      (chordNodeFlatMatrix n r x)) :=
    (measurable_chordNodeSampledNormalVector n r M ep target u v).comp
      (measurable_chordNodeFlatMatrix n r)
  have htoLp : Measurable (WithLp.toLp 2 :
      (Fin n × Fin r → ℝ) → EuclideanSpace ℝ (Fin n × Fin r)) := by fun_prop
  have hbound := measureReal_chordNode_flatGaussian_sampledNorm_energyFloor_le
    n r M ep target u v hrank variance hvariancePositive hvariance energyFloor hfloor
  unfold chordNodeFlatGaussianLaw at hbound
  rw [Measure.map_map hsample htoLp] at hbound
  exact hbound

#print axioms measureReal_chordNode_piGaussian_sampledNorm_energyFloor_le

end

end MMNNTrain
