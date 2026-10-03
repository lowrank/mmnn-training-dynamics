import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorConditionalResidualSectionFiveGram
import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedChordConditionalAmplitudeEnergy
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureLimitSectionNorm
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureWeightedFiniteFiveMatrix

/-!
Deterministic determinant transfer from a finite weighted reference to the
literal frozen residual five-row Gram.

The stochastic input is deliberately isolated as a simultaneous entrywise
comparison.  The finite reference has entries bounded by two, so an error of
at most `rho` bounds the literal entries by `2 + rho`.  The explicit
five-dimensional determinant Lipschitz estimate then transfers any known
reference determinant floor with loss `600 * rho * (2 + rho)^4`.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- An entrywise comparison with a finite weighted Gaussian-chord reference
transfers its determinant floor to the literal frozen residual five-row Gram. -/
theorem frozenResidualFiveRowGram_det_lower_of_finiteWeightedReference
    {n r M t : ℕ} (e : NonAmplitudeEnvironment n r)
    (v : ℝ → ℝ) (hv : Continuous v)
    (w : C(Set.Icc (-1 : ℝ) 1, ℝ)) {rho d : ℝ}
    (hrho : 0 ≤ rho) (hw : ‖w‖ ≤ 1)
    (hclose : ∀ i j,
      |frozenResidualFiveRowGram (M := M) e v hv i j -
        initializationGaussianChordReferenceWeightedFiveTestMatrix t t w i j| ≤ rho)
    (hdet : d ≤ (initializationGaussianChordReferenceWeightedFiveTestMatrix t t w).det) :
    d - 600 * rho * (2 + rho) ^ 4 ≤
      (frozenResidualFiveRowGram (M := M) e v hv).det := by
  let A := initializationGaussianChordReferenceWeightedFiveTestMatrix t t w
  let B := frozenResidualFiveRowGram (M := M) e v hv
  have hA : ∀ i j, |A i j| ≤ 2 + rho := by
    intro i j
    exact (abs_initializationGaussianChordReferenceWeightedFiveTestMatrix_le_two
      t t w hw i j).trans (by linarith)
  have hB : ∀ i j, |B i j| ≤ 2 + rho := by
    intro i j
    calc
      |B i j| = |(B i j - A i j) + A i j| := by ring_nf
      _ ≤ |B i j - A i j| + |A i j| := abs_add_le _ _
      _ ≤ rho + 2 := by
        gcongr
        · simpa only [A, B] using hclose i j
        · exact abs_initializationGaussianChordReferenceWeightedFiveTestMatrix_le_two
            t t w hw i j
      _ = 2 + rho := by ring
  exact det_lower_of_entrywise_abs_le A B (by linarith) hrho hA hB
    (fun i j ↦ by simpa only [A, B] using hclose i j) hdet

/-- The literal simultaneous-entry event comparing the compactified frozen
Gram with its finite weighted reference. -/
def frozenResidualFiveRowGramFiniteWeightedReferenceEntryEvent
    (n r M t : ℕ) (x y rho : ℝ) : Set (NonAmplitudeEnvironment n r) :=
  {e | ∀ i j,
    |frozenResidualFiveRowGram (M := M) e
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) i j -
      initializationGaussianChordReferenceWeightedFiveTestMatrix t t
        (uniformSineFeatureLimitCompactifiedChordCompactSection x y) i j| ≤ rho}

/-- The determinant event required by the compactified-chord five-Gram tail. -/
def frozenResidualFiveRowGramDeterminantEvent
    (n r M : ℕ) (x y delta : ℝ) : Set (NonAmplitudeEnvironment n r) :=
  {e | delta ≤
    (frozenResidualFiveRowGram (M := M) e
      (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
      (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)).det}

/-- A finite-reference determinant floor turns the simultaneous entry event
into a subset of the literal determinant event consumed by
`measure_compactifiedChordEnergy_le_of_frozenResidualFiveGram_unitSection`. -/
theorem frozenResidualFiveRowGramFiniteWeightedReferenceEntryEvent_subset_detEvent
    {n r M t : ℕ} (x y : ℝ) {rho d : ℝ} (hrho : 0 ≤ rho)
    (hdet : d ≤
      (initializationGaussianChordReferenceWeightedFiveTestMatrix t t
        (uniformSineFeatureLimitCompactifiedChordCompactSection x y)).det) :
    frozenResidualFiveRowGramFiniteWeightedReferenceEntryEvent n r M t x y rho ⊆
      frozenResidualFiveRowGramDeterminantEvent n r M x y
        (d - 600 * rho * (2 + rho) ^ 4) := by
  intro e he
  exact frozenResidualFiveRowGram_det_lower_of_finiteWeightedReference e
    (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
    (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
    (uniformSineFeatureLimitCompactifiedChordCompactSection x y) hrho
    (norm_uniformSineFeatureLimitCompactifiedChordCompactSection_le_one x y) he hdet

end

end MMNNTrain
