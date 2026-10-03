import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationAmplitudeConditionalLaw

/-!
Exact reconstruction of an initialization sample from its complete non-amplitude
environment and its output-amplitude vector.  This is the deterministic map
behind conditioning on phases/non-amplitude coordinates before treating the
amplitude block as random.  It does not assert any additional conditional
independence or concentration theorem.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- Reinsert a physical output-amplitude vector into a complete non-amplitude
initialization environment. -/
def nonAmplitudeEnvironmentAmplitudeLift (n r : ℕ) (e : NonAmplitudeEnvironment n r)
    (a : Fin n → ℝ) : InitializationCoordinate n r → ℝ
  | .outputAmplitude k => a k
  | .innerFrequency j => e ⟨.innerFrequency j, by simp [initializationOutputAmplitudeCoordinates]⟩
  | .innerPhase j => e ⟨.innerPhase j, by simp [initializationOutputAmplitudeCoordinates]⟩
  | .outerWeight k i => e ⟨.outerWeight k i, by simp [initializationOutputAmplitudeCoordinates]⟩
  | .outerBias k => e ⟨.outerBias k, by simp [initializationOutputAmplitudeCoordinates]⟩
  | .outputBias => e ⟨.outputBias, by simp [initializationOutputAmplitudeCoordinates]⟩
  | .hiddenBias i => e ⟨.hiddenBias i, by simp [initializationOutputAmplitudeCoordinates]⟩
  | .hiddenWeight i j => e ⟨.hiddenWeight i j, by simp [initializationOutputAmplitudeCoordinates]⟩

/-- Removing amplitudes after reinsertion recovers the environment. -/
theorem nonAmplitudeEnvironmentTuple_nonAmplitudeEnvironmentAmplitudeLift
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (a : Fin n → ℝ) :
    nonAmplitudeEnvironmentTuple n r (nonAmplitudeEnvironmentAmplitudeLift n r e a) = e := by
  funext q
  rcases q with ⟨c, hc⟩
  cases c with
  | outputAmplitude k =>
      exact False.elim ((Finset.mem_sdiff.mp hc).2
        (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩))
  | innerFrequency j => rfl
  | innerPhase j => rfl
  | outerWeight k i => rfl
  | outerBias k => rfl
  | outputBias => rfl
  | hiddenBias i => rfl
  | hiddenWeight i j => rfl

/-- The physical amplitude vector of the reinserted sample is exactly the
specified vector. -/
theorem initializationOutputAmplitudeVector_nonAmplitudeEnvironmentAmplitudeLift
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (a : Fin n → ℝ) :
    initializationOutputAmplitudeVector n r (nonAmplitudeEnvironmentAmplitudeLift n r e a) = a := by
  funext k
  rfl

/-- Every raw initialization sample is reconstructed exactly from its
non-amplitude environment and output-amplitude vector. -/
theorem nonAmplitudeEnvironmentAmplitudeLift_reconstruct
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) :
    nonAmplitudeEnvironmentAmplitudeLift n r (nonAmplitudeEnvironmentTuple n r z)
      (initializationOutputAmplitudeVector n r z) = z := by
  funext c
  cases c <;> rfl

/-- The standardization of a reinserted physical amplitude vector is the
literal coordinatewise `sqrt n` rescaling. -/
theorem initializationStandardizedOutputAmplitudeVector_nonAmplitudeEnvironmentAmplitudeLift
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (a : Fin n → ℝ) :
    initializationStandardizedOutputAmplitudeVector n r
      (nonAmplitudeEnvironmentAmplitudeLift n r e a) =
      Real.sqrt (n : ℝ) • a := by
  rw [initializationStandardizedOutputAmplitudeVector,
    initializationOutputAmplitudeVector_nonAmplitudeEnvironmentAmplitudeLift]
  rfl

/-- Reinserting amplitudes is a measurable finite-coordinate map. -/
theorem measurable_nonAmplitudeEnvironmentAmplitudeLift (n r : ℕ) :
    Measurable (fun ea : NonAmplitudeEnvironment n r × (Fin n → ℝ) ↦
      nonAmplitudeEnvironmentAmplitudeLift n r ea.1 ea.2) := by
  refine measurable_pi_lambda _ fun c ↦ ?_
  cases c
  · exact (measurable_pi_apply _).comp measurable_fst
  · exact (measurable_pi_apply _).comp measurable_fst
  · exact (measurable_pi_apply _).comp measurable_fst
  · exact (measurable_pi_apply _).comp measurable_fst
  · exact (measurable_pi_apply _).comp measurable_fst
  · exact (measurable_pi_apply _).comp measurable_snd
  · exact (measurable_pi_apply _).comp measurable_fst
  · exact (measurable_pi_apply _).comp measurable_fst

/-- Given the complete non-amplitude environment, the physical output-amplitude
vector has its unconditional product law.  This is the unstandardized form of
the amplitude conditioning step; it has no adaptive-environment content. -/
theorem initialization_outputAmplitudeVector_hasCondDistrib_nonAmplitudeEnvironmentTuple
    (n r : ℕ) :
    HasCondDistrib
      (initializationOutputAmplitudeVector n r)
      (nonAmplitudeEnvironmentTuple n r)
      (Kernel.const (NonAmplitudeEnvironment n r)
        ((initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOutputAmplitudeVector n r)))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  have hEnvironment : Measurable (nonAmplitudeEnvironmentTuple n r) := by
    unfold nonAmplitudeEnvironmentTuple
    exact measurable_pi_lambda _ fun j ↦ measurable_pi_apply (j : InitializationCoordinate n r)
  have hAmplitude : Measurable (initializationOutputAmplitudeVector n r) := by
    change Measurable (fun z : InitializationCoordinate n r → ℝ =>
      fun k => z (.outputAmplitude k))
    exact measurable_pi_lambda _ fun k ↦ measurable_pi_apply _
  refine ⟨(hEnvironment.prodMk hAmplitude).aemeasurable, ?_⟩
  change (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
      (fun z ↦ (nonAmplitudeEnvironmentTuple n r z,
        initializationOutputAmplitudeVector n r z)) = _
  rw [Measure.compProd_const]
  exact (initialization_outputAmplitudeVector_indepFun_nonAmplitudeEnvironmentTuple n r).symm
    |>.map_prod_eq_prod_map_map hEnvironment.aemeasurable hAmplitude.aemeasurable

/-- Given the complete non-amplitude environment, the standardized amplitude
coordinates also retain their unconditional Gaussian product law. -/
theorem initialization_standardizedOutputAmplitudeVector_hasCondDistrib_nonAmplitudeEnvironmentTuple
    (n r : ℕ) :
    HasCondDistrib
      (initializationStandardizedOutputAmplitudeVector n r)
      (nonAmplitudeEnvironmentTuple n r)
      (Kernel.const (NonAmplitudeEnvironment n r)
        ((initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).map
          (initializationStandardizedOutputAmplitudeVector n r)))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  have hEnvironment : Measurable (nonAmplitudeEnvironmentTuple n r) := by
    unfold nonAmplitudeEnvironmentTuple
    exact measurable_pi_lambda _ fun j ↦ measurable_pi_apply (j : InitializationCoordinate n r)
  have hPhysical : Measurable (initializationOutputAmplitudeVector n r) := by
    change Measurable (fun z : InitializationCoordinate n r → ℝ =>
      fun k => z (.outputAmplitude k))
    exact measurable_pi_lambda _ fun k ↦ measurable_pi_apply _
  have hAmplitude : Measurable (initializationStandardizedOutputAmplitudeVector n r) :=
    (initialAmplitudeStandardizationContinuousLinearMap n).continuous.measurable.comp hPhysical
  have hIndep : IndepFun (initializationStandardizedOutputAmplitudeVector n r)
      (nonAmplitudeEnvironmentTuple n r)
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) := by
    exact (initialization_outputAmplitudeVector_indepFun_nonAmplitudeEnvironmentTuple n r).comp
      (initialAmplitudeStandardizationContinuousLinearMap n).continuous.measurable measurable_id
  refine ⟨(hEnvironment.prodMk hAmplitude).aemeasurable, ?_⟩
  change (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
      (fun z ↦ (nonAmplitudeEnvironmentTuple n r z,
        initializationStandardizedOutputAmplitudeVector n r z)) = _
  rw [Measure.compProd_const]
  exact hIndep.symm.map_prod_eq_prod_map_map hEnvironment.aemeasurable hAmplitude.aemeasurable

end

end MMNNTrain
