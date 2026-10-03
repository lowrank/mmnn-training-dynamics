import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberGaussianChordReferenceFiveTestCofinalLimit
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureDiagonalTargetQuadratic

/-!
The target-basis population-reference limit along arbitrary cofinal width and
rank schedules.  This reuses the cofinal Gaussian-chord kernel limit and the
existing bounded-representative dominated-convergence argument.
-/

namespace MMNNTrain

open Filter MeasureTheory Topology

noncomputable section

namespace RealTrigPolynomial

/-- Each target-reference matrix entry has the diagonal source-integral limit
along every cofinal width/rank schedule. -/
theorem tendsto_targetBasisTestPopulationReference_apply_of_cofinal
    (target : RealTrigPolynomial) (width rank : ℕ → ℕ)
    (hwidth : Tendsto width atTop atTop) (hrank : Tendsto rank atTop atTop)
    (i j : Fin 2) :
    Tendsto (fun t ↦
      initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
        target (width t) (rank t) i j)
      atTop (𝓝 (diagonalTargetBasisTestPopulationReferenceLimit target i j)) := by
  let C : ℝ := target.centeredTargetL2BasisRepresentativeEnvelope
  let D : ℝ := (1 / 2 : ℝ) * C ^ 2
  let nu : Measure ℝ := normalizedIntervalMeasure
  let F : ℕ → ℝ × ℝ → ℝ := fun t p ↦
    initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel (width t) (rank t) p.1 p.2 *
      target.centeredTargetL2BasisRepresentative i p.1 *
        target.centeredTargetL2BasisRepresentative j p.2
  let f : ℝ × ℝ → ℝ := fun p ↦
    diagonalGaussianChordReferenceLimitKernel p.1 p.2 *
      target.centeredTargetL2BasisRepresentative i p.1 *
        target.centeredTargetL2BasisRepresentative j p.2
  let _ : IsFiniteMeasure nu := ⟨by
    dsimp only [nu]
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  have hC : 0 ≤ C := target.centeredTargetL2BasisRepresentativeEnvelope_nonneg
  have hDint : Integrable (fun _ : ℝ × ℝ ↦ D) (nu.prod nu) := integrable_const _
  have hmeas (t : ℕ) : AEStronglyMeasurable (F t) (nu.prod nu) := by
    dsimp only [F, nu]
    have hintegrable :=
      integrable_referenceKernel_targetBasisTestWeighted target (width t) (rank t) i j
    exact hintegrable.aestronglyMeasurable
  have hbound (t : ℕ) (p : ℝ × ℝ) : ‖F t p‖ ≤ D := by
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    rw [abs_of_nonneg
      (initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_nonneg
        (width t) (rank t) p.1 p.2)]
    have hleft : initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel
        (width t) (rank t) p.1 p.2 * |target.centeredTargetL2BasisRepresentative i p.1| ≤
        (1 / 2 : ℝ) * C := by
      exact mul_le_mul
        (initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_le_half
          (width t) (rank t) p.1 p.2)
        (target.abs_centeredTargetL2BasisRepresentative_le_envelope i p.1)
        (abs_nonneg _) (by norm_num)
    calc
      initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel
          (width t) (rank t) p.1 p.2 *
          |target.centeredTargetL2BasisRepresentative i p.1| *
            |target.centeredTargetL2BasisRepresentative j p.2| ≤
          ((1 / 2 : ℝ) * C) * C := by
        exact mul_le_mul hleft
          (target.abs_centeredTargetL2BasisRepresentative_le_envelope j p.2)
          (abs_nonneg _) (mul_nonneg (by norm_num) hC)
      _ = D := by
        dsimp only [D]
        ring
  have hlim (p : ℝ × ℝ) : Tendsto (fun t ↦ F t p) atTop (𝓝 (f p)) := by
    dsimp only [F, f]
    exact ((tendsto_initializationGaussianChordReferenceKernel_of_cofinal
      width rank hwidth hrank p.1 p.2).mul_const
        (target.centeredTargetL2BasisRepresentative i p.1)).mul_const
          (target.centeredTargetL2BasisRepresentative j p.2)
  have hintegral : Tendsto (fun t ↦ ∫ p, F t p ∂nu.prod nu) atTop
      (𝓝 (∫ p, f p ∂nu.prod nu)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ ↦ D) hmeas hDint
    · intro t
      exact Eventually.of_forall fun p ↦ hbound t p
    · exact Eventually.of_forall hlim
  have href (t : ℕ) :
      initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
        target (width t) (rank t) i j =
        ∫ p, F t p ∂nu.prod nu := by
    unfold initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
    change (∫ x, ∫ y,
      initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel
          (width t) (rank t) x y *
        target.centeredTargetL2BasisRepresentative i x *
          target.centeredTargetL2BasisRepresentative j y
      ∂nu ∂nu) = _
    exact (integral_prod _
      (integrable_referenceKernel_targetBasisTestWeighted target (width t) (rank t) i j)).symm
  rw [show (fun t ↦
      initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
        target (width t) (rank t) i j) =
      fun t ↦ ∫ p, F t p ∂nu.prod nu by
        funext t
        exact href t]
  simpa only [diagonalTargetBasisTestPopulationReferenceLimit, f, nu] using hintegral

/-- The complete target-basis population-reference matrix converges along
every cofinal width/rank schedule. -/
theorem tendsto_targetBasisTestPopulationReference_of_cofinal
    (target : RealTrigPolynomial) (width rank : ℕ → ℕ)
    (hwidth : Tendsto width atTop atTop) (hrank : Tendsto rank atTop atTop) :
    Tendsto (fun t ↦
      initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
        target (width t) (rank t))
      atTop (𝓝 (diagonalTargetBasisTestPopulationReferenceLimit target)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  exact tendsto_targetBasisTestPopulationReference_apply_of_cofinal
    target width rank hwidth hrank i j

/-- The target-reference determinant converges to its explicit diagonal limit
along every cofinal width/rank schedule. -/
theorem tendsto_targetBasisTestPopulationReference_det_of_cofinal
    (target : RealTrigPolynomial) (width rank : ℕ → ℕ)
    (hwidth : Tendsto width atTop atTop) (hrank : Tendsto rank atTop atTop) :
    Tendsto (fun t ↦
      (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
        target (width t) (rank t)).det)
      atTop (𝓝 (diagonalTargetBasisTestPopulationReferenceLimit target).det) := by
  exact (continuous_id.matrix_det.tendsto _).comp
    (tendsto_targetBasisTestPopulationReference_of_cofinal target width rank hwidth hrank)

/-- A positive limiting target determinant supplies an eventual fixed floor
along every cofinal width/rank schedule. -/
theorem exists_pos_eventually_targetBasisTestPopulationReference_det_lower_of_cofinal
    (target : RealTrigPolynomial) (width rank : ℕ → ℕ)
    (hwidth : Tendsto width atTop atTop) (hrank : Tendsto rank atTop atTop)
    (hlimit : 0 < (diagonalTargetBasisTestPopulationReferenceLimit target).det) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ t : ℕ in atTop,
      d ≤ (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
        target (width t) (rank t)).det := by
  let D := (diagonalTargetBasisTestPopulationReferenceLimit target).det
  refine ⟨D / 2, by positivity, ?_⟩
  filter_upwards [
    (tendsto_targetBasisTestPopulationReference_det_of_cofinal
      target width rank hwidth hrank).eventually
        (Ioi_mem_nhds (show D / 2 < D by
          dsimp only [D]
          linarith))] with t ht
  exact ht.le

/-- Positive centered target energy supplies the cofinal target-reference
determinant floor needed by the relative-reference tail. -/
theorem
    exists_pos_eventually_targetBasisTestPopulationReference_det_lower_of_centeredTargetL2Energy_pos
    (target : RealTrigPolynomial) (width rank : ℕ → ℕ)
    (hwidth : Tendsto width atTop atTop) (hrank : Tendsto rank atTop atTop)
    (henergy : 0 < target.centeredTargetL2Energy) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ t : ℕ in atTop,
      d ≤ (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
        target (width t) (rank t)).det := by
  apply exists_pos_eventually_targetBasisTestPopulationReference_det_lower_of_cofinal
    target width rank hwidth hrank
  exact det_diagonalTargetBasisTestPopulationReferenceLimit_pos_of_centeredTargetL2Energy_pos
    target henergy

end RealTrigPolynomial

end

end MMNNTrain
