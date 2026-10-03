import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetNodeRankTail

/-!
# Sampled normal chord node as the full-rank Gaussian response

The orthonormal normal-coordinate response and the literal sampled chord
vector have equal squared norms at every matrix input.  Therefore the
rank-dimensional conditional small ball applies to the sampled vector
without replacing it by a five-coordinate proxy.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The literal zeroth sampled chord vector, driven by a supplied outer
matrix and frozen environment/phase. -/
def chordNodeSampledNormalVector (n r M : ℕ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))
    (target : ℝ → ℝ) (u v : ℝ) (A : Fin n → Fin r → ℝ) :
    OuterWeightRowEuclideanSpace r :=
  WithLp.toLp 2 (fun i : Fin r ↦ frozenChordSampledNormalJet (M := M)
    (fixedParametersOfUniformFixedBlock (r := r)
      (uniformFixedBlockFromOuterWeightMatrixEnvironment n r ep.1))
    ep.1 ep.2 target (outerWeightMatrixEuclideanCoordinates n r A) i 0 (u, v))

/-- The node vector is measurable as a finite linear image of the input
matrix. -/
theorem measurable_chordNodeSampledNormalVector (n r M : ℕ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))
    (target : ℝ → ℝ) (u v : ℝ) :
    Measurable (chordNodeSampledNormalVector n r M ep target u v) := by
  have hprojection : Measurable (fun A : Fin n → Fin r → ℝ ↦
      ∑ k, chordNodeCoefficient (M := M) ep.1 ep.2 target u v k •
        ((EuclideanSpace.equiv (Fin r) ℝ).symm (A k))) := by
    apply Finset.measurable_sum
    intro k _
    fun_prop
  have heq : chordNodeSampledNormalVector n r M ep target u v =
      fun A ↦ outerWeightNormalProjection r
        (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)
        (∑ k, chordNodeCoefficient (M := M) ep.1 ep.2 target u v k •
          ((EuclideanSpace.equiv (Fin r) ℝ).symm (A k))) := by
    funext A
    exact frozenChordSampledNormalJet_zero_vector_eq_projectedResponse
      n r M ep.1 ep.2 A target u v
  rw [heq]
  exact (outerWeightNormalProjection r
    (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)).continuous.measurable.comp
      hprojection

/-- Every selected basis response is the corresponding inner product of
the sampled normal vector. -/
theorem chordNode_basisResponse_eq_inner_sampled
    (n r M : ℕ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))
    (target : ℝ → ℝ) (u v : ℝ)
    (A : Fin n → Fin r → ℝ)
    (i : Fin (Module.finrank ℝ
      (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)ᗮ)) :
    let V := outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1
    let b := stdOrthonormalBasis ℝ Vᗮ
    outerWeightMatrixNormalResponseAction n r (Module.finrank ℝ Vᗮ)
      (fun _ ↦ chordNodeCoefficient (M := M) ep.1 ep.2 target u v)
      (fun j ↦ (EuclideanSpace.equiv (Fin r) ℝ)
        (b j : OuterWeightRowEuclideanSpace r)) A i =
      inner ℝ (b i : OuterWeightRowEuclideanSpace r)
        (chordNodeSampledNormalVector n r M ep target u v A) := by
  intro V b
  let d := chordNodeCoefficient (M := M) ep.1 ep.2 target u v
  let W : OuterWeightRowEuclideanSpace r :=
    ∑ k, d k • (EuclideanSpace.equiv (Fin r) ℝ).symm (A k)
  have hnode : chordNodeSampledNormalVector n r M ep target u v A =
      outerWeightNormalProjection r V W := by
    exact frozenChordSampledNormalJet_zero_vector_eq_projectedResponse
      n r M ep.1 ep.2 A target u v
  rw [hnode]
  have hproj : inner ℝ (b i : OuterWeightRowEuclideanSpace r)
      (outerWeightNormalProjection r V W) = inner ℝ (b i : OuterWeightRowEuclideanSpace r) W := by
    change inner ℝ (b i : OuterWeightRowEuclideanSpace r)
      ((Vᗮ).starProjection W) = _
    rw [Submodule.starProjection_apply]
    exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (b i) W
  rw [hproj, inner_sum]
  simp only [outerWeightMatrixNormalResponseAction_apply, inner_smul_right]
  apply Finset.sum_congr rfl
  intro k _
  rw [PiLp.inner_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Real.inner_apply]
  simp [d]
  ring

#print axioms chordNode_basisResponse_eq_inner_sampled

/-- Pointwise Parseval identifies the entire normal-basis response energy
with the squared norm of the literal sampled chord vector. -/
theorem chordNode_basisResponse_sq_sum_eq_sampled_norm_sq
    (n r M : ℕ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))
    (target : ℝ → ℝ) (u v : ℝ)
    (A : Fin n → Fin r → ℝ) :
    let V := outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1
    let b := stdOrthonormalBasis ℝ Vᗮ
    let d := chordNodeCoefficient (M := M) ep.1 ep.2 target u v
    ∑ i, (outerWeightMatrixNormalResponseAction n r (Module.finrank ℝ Vᗮ)
      (fun _ ↦ d)
      (fun j ↦ (EuclideanSpace.equiv (Fin r) ℝ)
        (b j : OuterWeightRowEuclideanSpace r)) A i) ^ 2 =
      ‖chordNodeSampledNormalVector n r M ep target u v A‖ ^ 2 := by
  intro V b d
  calc
    _ = ∑ i, (inner ℝ (b i : OuterWeightRowEuclideanSpace r)
        (chordNodeSampledNormalVector n r M ep target u v A)) ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [chordNode_basisResponse_eq_inner_sampled]
    _ = _ := by
      have hnode := frozenChordSampledNormalJet_zero_vector_eq_projectedResponse
        n r M ep.1 ep.2 A target u v
      change chordNodeSampledNormalVector n r M ep target u v A = _ at hnode
      rw [hnode]
      exact chordNode_normalBasis_projected_norm_sq n r M ep.1 d A

#print axioms chordNode_basisResponse_sq_sum_eq_sampled_norm_sq

/-- The selected normal conditional law of the literal sampled chord node
vector, with the environment and phase frozen at `ep`. -/
def chordNodeSampledNormalConditionalLaw (n r M : ℕ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))
    (target : ℝ → ℝ) (u v : ℝ) :
    Measure (OuterWeightRowEuclideanSpace r) :=
  ((initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel
    n r M) ep).map (chordNodeSampledNormalVector n r M ep target u v)

/-- The rank-dimensional Gaussian lower-tail bound for the *actual sampled
normal chord vector* at one fixed node. -/
theorem measureReal_chordNode_sampledNorm_energyFloor_le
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
    (chordNodeSampledNormalConditionalLaw n r M ep target u v).real
      {x | ‖x‖ ^ 2 ≤ energyFloor / 100} ≤
      Real.exp (-(r : ℝ) / 32) := by
  let V := outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1
  let b := stdOrthonormalBasis ℝ Vᗮ
  let response := outerWeightMatrixNormalResponseAction n r (Module.finrank ℝ Vᗮ)
    (fun _ ↦ chordNodeCoefficient (M := M) ep.1 ep.2 target u v)
    (fun j ↦ (EuclideanSpace.equiv (Fin r) ℝ)
      (b j : OuterWeightRowEuclideanSpace r))
  let sample := chordNodeSampledNormalVector n r M ep target u v
  let κ := (initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel
    n r M) ep
  have hsample : Measurable sample := measurable_chordNodeSampledNormalVector
    n r M ep target u v
  have hresponse : Measurable response := by
    exact (outerWeightMatrixNormalResponseAction n r (Module.finrank ℝ Vᗮ)
      (fun _ ↦ chordNodeCoefficient (M := M) ep.1 ep.2 target u v)
      (fun j ↦ (EuclideanSpace.equiv (Fin r) ℝ)
        (b j : OuterWeightRowEuclideanSpace r))).measurable
  have htarget : MeasurableSet {x : OuterWeightRowEuclideanSpace r |
      ‖x‖ ^ 2 ≤ energyFloor / 100} :=
    measurableSet_le (by fun_prop) measurable_const
  have hsource : MeasurableSet {y : Fin (Module.finrank ℝ Vᗮ) → ℝ |
      ∑ i, (y i) ^ 2 ≤ energyFloor / 100} :=
    measurableSet_le (by fun_prop) measurable_const
  have hevents : (κ.map sample) {x | ‖x‖ ^ 2 ≤ energyFloor / 100} =
      (κ.map response) {y | ∑ i, (y i) ^ 2 ≤ energyFloor / 100} := by
    rw [Measure.map_apply hsample htarget, Measure.map_apply hresponse hsource]
    congr 1
    ext A
    exact Iff.of_eq (congrArg (· ≤ energyFloor / 100)
      (chordNode_basisResponse_sq_sum_eq_sampled_norm_sq n r M ep target u v A).symm)
  have hbound := measureReal_chordNode_normalBasis_energyFloor_le
    n r M ep target u v hrank variance hvariancePositive hvariance energyFloor hfloor
  change (κ.map sample).real _ ≤ _
  dsimp only [chordNodeNormalBasisKernel,
    initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalResponseConditionalKernel]
    at hbound
  have hkernel :
      (((initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel
        n r M).map response) ep)
        {y | ∑ i, (y i) ^ 2 ≤ energyFloor / 100} =
      (κ.map response) {y | ∑ i, (y i) ^ 2 ≤ energyFloor / 100} := by
    rw [Kernel.map_apply' _ hresponse ep hsource,
      Measure.map_apply hresponse hsource]
  have hbound' : (κ.map response).real
      {y | ∑ i, (y i) ^ 2 ≤ energyFloor / 100} ≤
      Real.exp (-(r : ℝ) / 32) := by
    change ((κ.map response)
      {y | ∑ i, (y i) ^ 2 ≤ energyFloor / 100}).toReal ≤ _
    rw [← congrArg ENNReal.toReal hkernel]
    exact hbound
  have heventsReal : (κ.map sample).real {x | ‖x‖ ^ 2 ≤ energyFloor / 100} =
      (κ.map response).real {y | ∑ i, (y i) ^ 2 ≤ energyFloor / 100} :=
    congrArg ENNReal.toReal hevents
  rw [heventsReal]
  exact hbound'

#print axioms measureReal_chordNode_sampledNorm_energyFloor_le

end

end MMNNTrain
