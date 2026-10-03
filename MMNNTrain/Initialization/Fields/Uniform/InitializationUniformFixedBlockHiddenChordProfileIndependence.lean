import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedBlockHiddenChordQuadraticProfile
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSupport
import Mathlib.Probability.ProductMeasure

/-!
Joint independence of the per-neuron uniform-block sine-chord profile.

Each profile summand uses exactly one independent frequency/phase pair.  The
finite-product calculation is grouped with `MeasurableEquiv.curry`, avoiding
any new probabilistic assumption or a hand-built product space.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- The two uniform initialization coordinates attached to one hidden neuron. -/
def initializationUniformFixedBlockChordCoordinate
    (n r : ℕ) (j : Fin n) (q : Fin 2) : InitializationCoordinate n r :=
  if q = 0 then .innerFrequency j else .innerPhase j

/-- The squared sine-chord summand supplied by one uniform fixed-block pair. -/
def initializationUniformFixedBlockHiddenChordProfileSummand
    (n r : ℕ) (x y : ℝ) (j : Fin n) (z : InitializationCoordinate n r → ℝ) : ℝ :=
  (Real.sin (z (.innerFrequency j) * x + z (.innerPhase j)) -
    Real.sin (z (.innerFrequency j) * y + z (.innerPhase j))) ^ 2

/-- The raw initialized uniform-block quadratic sine-chord profile. -/
def initializationUniformFixedBlockHiddenChordProfile
    (n r : ℕ) (x y : ℝ) (z : InitializationCoordinate n r → ℝ) : ℝ :=
  ∑ j, initializationUniformFixedBlockHiddenChordProfileSummand n r x y j z

/-- Each paired uniform coordinate has the common normalized interval law. -/
theorem initialization_uniformFixedBlockChordCoordinate_hasLaw
    (n r : ℕ) (j : Fin n) (q : Fin 2) :
    HasLaw (Function.eval (initializationUniformFixedBlockChordCoordinate n r j q))
      normalizedIntervalMeasure
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) := by
  fin_cases q
  · simpa [initializationUniformFixedBlockChordCoordinate] using
      initialization_innerFrequency_hasLaw n r j
  · simpa [initializationUniformFixedBlockChordCoordinate] using
      initialization_innerPhase_hasLaw n r j

/-- The frequency/phase pairs are jointly independent under the exact raw
initialization product measure. -/
theorem initialization_uniformFixedBlockHiddenChordBlock_iIndepFun (n r : ℕ) :
    iIndepFun
      (fun j z q => z (initializationUniformFixedBlockChordCoordinate n r j q))
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have : IsProbabilityMeasure normalizedIntervalMeasure :=
    IsProbabilityMeasure.mk normalizedIntervalMeasure_univ
  have hEntry : iIndepFun (fun (p : Fin n × Fin 2)
      (z : InitializationCoordinate n r → ℝ) =>
      z (initializationUniformFixedBlockChordCoordinate n r p.1 p.2)) μ := by
    apply (initialization_iIndepFun n r).precomp
    intro p q hpq
    rcases p with ⟨j, s⟩
    rcases q with ⟨k, t⟩
    fin_cases s <;> fin_cases t <;>
      simp only [initializationUniformFixedBlockChordCoordinate] at hpq
    all_goals aesop
  have hBlock (j : Fin n) : iIndepFun (fun q
      (z : InitializationCoordinate n r → ℝ) =>
      z (initializationUniformFixedBlockChordCoordinate n r j q)) μ := by
    exact hEntry.precomp (g := fun q : Fin 2 => (j, q)) (by
      intro q t hqt
      injection hqt)
  have hEntryLaw : HasLaw (fun z (p : Fin n × Fin 2) =>
      z (initializationUniformFixedBlockChordCoordinate n r p.1 p.2))
      (Measure.pi fun _ : Fin n × Fin 2 => normalizedIntervalMeasure) μ := by
    exact hEntry.hasLaw_pi (fun p =>
      initialization_uniformFixedBlockChordCoordinate_hasLaw n r p.1 p.2)
  have hBlockLaw (j : Fin n) : HasLaw (fun z q =>
      z (initializationUniformFixedBlockChordCoordinate n r j q))
      (Measure.pi fun _ : Fin 2 => normalizedIntervalMeasure) μ := by
    exact (hBlock j).hasLaw_pi (fun q =>
      initialization_uniformFixedBlockChordCoordinate_hasLaw n r j q)
  rw [iIndepFun_iff_hasLaw_pi_pi hBlockLaw]
  refine ⟨?_, ?_⟩
  · exact (measurable_pi_lambda _ fun _ =>
      measurable_pi_lambda _ fun _ => measurable_pi_apply _).aemeasurable
  · change μ.map (fun z j q =>
      z (initializationUniformFixedBlockChordCoordinate n r j q)) =
        Measure.pi (fun _ : Fin n =>
          Measure.pi fun _ : Fin 2 => normalizedIntervalMeasure)
    calc
      μ.map (fun z j q => z (initializationUniformFixedBlockChordCoordinate n r j q)) =
          (μ.map (fun z (p : Fin n × Fin 2) =>
            z (initializationUniformFixedBlockChordCoordinate n r p.1 p.2))).map
            (MeasurableEquiv.curry (Fin n) (Fin 2) ℝ) := by
          rw [Measure.map_map (MeasurableEquiv.curry (Fin n) (Fin 2) ℝ).measurable
            (measurable_pi_lambda _ fun p => measurable_pi_apply _)]
          rfl
      _ = (Measure.pi fun _ : Fin n × Fin 2 => normalizedIntervalMeasure).map
            (MeasurableEquiv.curry (Fin n) (Fin 2) ℝ) := by
          rw [hEntryLaw.map_eq]
      _ = Measure.infinitePi (fun _ : Fin n =>
            Measure.infinitePi fun _ : Fin 2 => normalizedIntervalMeasure) := by
          rw [← Measure.infinitePi_eq_pi]
          exact Measure.infinitePi_map_curry (fun _ _ => normalizedIntervalMeasure)
      _ = Measure.pi (fun _ : Fin n =>
            Measure.pi fun _ : Fin 2 => normalizedIntervalMeasure) := by
          rw [Measure.infinitePi_eq_pi]
          congr with j
          rw [Measure.infinitePi_eq_pi]

/-- Each raw profile summand is measurable. -/
theorem measurable_initializationUniformFixedBlockHiddenChordProfileSummand
    (n r : ℕ) (x y : ℝ) (j : Fin n) :
    Measurable (initializationUniformFixedBlockHiddenChordProfileSummand n r x y j) := by
  unfold initializationUniformFixedBlockHiddenChordProfileSummand
  fun_prop

/-- The raw uniform-block sine-chord profile summands are jointly independent. -/
theorem initialization_uniformFixedBlockHiddenChordProfileSummand_iIndepFun
    (n r : ℕ) (x y : ℝ) :
    iIndepFun (fun j z =>
      initializationUniformFixedBlockHiddenChordProfileSummand n r x y j z)
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) := by
  refine (initialization_uniformFixedBlockHiddenChordBlock_iIndepFun n r).comp
    (fun _ v => (Real.sin (v 0 * x + v 1) - Real.sin (v 0 * y + v 1)) ^ 2)
    (fun _ => by fun_prop) |>.congr ?_
  intro j
  filter_upwards with z
  simp [initializationUniformFixedBlockHiddenChordProfileSummand,
    initializationUniformFixedBlockChordCoordinate]

/-- A sine-chord profile summand lies in the sharp elementary interval
`[0, 4]`, pointwise and hence almost everywhere. -/
theorem initializationUniformFixedBlockHiddenChordProfileSummand_mem_Icc
    (n r : ℕ) (x y : ℝ) (j : Fin n) :
    ∀ᵐ z ∂(initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)),
      initializationUniformFixedBlockHiddenChordProfileSummand n r x y j z ∈ Set.Icc 0 4 := by
  filter_upwards with z
  constructor
  · exact sq_nonneg _
  · unfold initializationUniformFixedBlockHiddenChordProfileSummand
    have habs : |Real.sin (z (.innerFrequency j) * x + z (.innerPhase j)) -
        Real.sin (z (.innerFrequency j) * y + z (.innerPhase j))| ≤ 2 := by
      calc
        |Real.sin (z (.innerFrequency j) * x + z (.innerPhase j)) -
            Real.sin (z (.innerFrequency j) * y + z (.innerPhase j))| ≤
            |Real.sin (z (.innerFrequency j) * x + z (.innerPhase j))| +
              |Real.sin (z (.innerFrequency j) * y + z (.innerPhase j))| := by
              simpa only [sub_eq_add_neg, abs_neg] using
                (abs_add_le (Real.sin (z (.innerFrequency j) * x + z (.innerPhase j)))
                  (-Real.sin (z (.innerFrequency j) * y + z (.innerPhase j))))
        _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
        _ = 2 := by norm_num
    have hsq : (Real.sin (z (.innerFrequency j) * x + z (.innerPhase j)) -
        Real.sin (z (.innerFrequency j) * y + z (.innerPhase j))) ^ 2 ≤ (2 : ℝ) ^ 2 := by
      exact sq_le_sq.mpr (by simpa using habs)
    norm_num at hsq ⊢
    exact hsq

end

end MMNNTrain
