import MMNNTrain.Model.Operators.TangentEnergyFubini

/-!
An upper envelope for the concrete MMNN population gradient.

The result keeps the exact finite tangent kernel.  A uniform absolute kernel
bound controls the actual Euclidean gradient by twice the loss times that
bound; the factor two is exactly the normalization in `populationLoss`.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- A uniform absolute tangent-kernel bound controls the squared norm of the
concrete population gradient by twice that bound times the population loss. -/
theorem trainableNormSq_populationGradient_le_two_mul_tangentKernelEnvelope_mul_populationLoss
    {n r : ℕ} (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    {target : ℝ → ℝ} (htarget : Continuous target) {H : ℝ} (hH : 0 ≤ H)
    (hkernel : ∀ x y, |tangentKernel fixed parameters x y| ≤ H) :
    trainableNormSq (populationGradient fixed parameters target) ≤
      2 * H * populationLoss fixed parameters target := by
  let residualSq : ℝ → ℝ := fun x ↦ residual fixed parameters target x ^ 2
  let productMeasure : Measure (ℝ × ℝ) :=
    normalizedIntervalMeasure.prod normalizedIntervalMeasure
  let _ : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  have hresidualSq : Integrable residualSq normalizedIntervalMeasure := by
    exact integrable_residual_sq_normalizedIntervalMeasure fixed parameters htarget
  have hfst : Integrable (fun p : ℝ × ℝ ↦ residualSq p.1) productMeasure := by
    simpa [productMeasure, residualSq] using
      hresidualSq.comp_fst normalizedIntervalMeasure
  have hsnd : Integrable (fun p : ℝ × ℝ ↦ residualSq p.2) productMeasure := by
    simpa [productMeasure, residualSq] using
      hresidualSq.comp_snd normalizedIntervalMeasure
  have hbound : Integrable (fun p : ℝ × ℝ ↦
      (H / 2) * (residualSq p.1 + residualSq p.2)) productMeasure := by
    exact (hfst.add hsnd).const_mul (H / 2)
  have hpoint (p : ℝ × ℝ) :
      residualTangentKernelIntegrand fixed parameters target p ≤
        (H / 2) * (residualSq p.1 + residualSq p.2) := by
    unfold residualTangentKernelIntegrand
    have habs : |residual fixed parameters target p.1| *
        |residual fixed parameters target p.2| ≤
        (residualSq p.1 + residualSq p.2) / 2 := by
      have hsquare := sq_nonneg
        (|residual fixed parameters target p.1| - |residual fixed parameters target p.2|)
      have hleft : |residual fixed parameters target p.1| ^ 2 =
          residual fixed parameters target p.1 ^ 2 :=
        sq_abs _
      have hright : |residual fixed parameters target p.2| ^ 2 =
          residual fixed parameters target p.2 ^ 2 :=
        sq_abs _
      dsimp [residualSq]
      nlinarith
    calc
      residual fixed parameters target p.1 * residual fixed parameters target p.2 *
          tangentKernel fixed parameters p.1 p.2 ≤
          |residual fixed parameters target p.1 * residual fixed parameters target p.2 *
            tangentKernel fixed parameters p.1 p.2| := le_abs_self _
      _ = |residual fixed parameters target p.1| * |residual fixed parameters target p.2| *
          |tangentKernel fixed parameters p.1 p.2| := by
        rw [abs_mul, abs_mul]
      _ ≤ |residual fixed parameters target p.1| * |residual fixed parameters target p.2| * H := by
        exact mul_le_mul_of_nonneg_left (hkernel p.1 p.2)
          (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ ≤ ((residualSq p.1 + residualSq p.2) / 2) * H := by
        exact mul_le_mul_of_nonneg_right habs hH
      _ = (H / 2) * (residualSq p.1 + residualSq p.2) := by ring
  have henergy :
      ∫ p, residualTangentKernelIntegrand fixed parameters target p ∂productMeasure ≤
        ∫ p, (H / 2) * (residualSq p.1 + residualSq p.2) ∂productMeasure := by
    apply integral_mono
    · simpa [productMeasure] using
        integrable_residualTangentKernelIntegrand fixed parameters htarget
    · exact hbound
    · exact hpoint
  have hmass : normalizedIntervalMeasure.real Set.univ = 1 := by
    rw [Measure.real, normalizedIntervalMeasure_univ]
    norm_num
  have hintegral :
      (∫ p, (H / 2) * (residualSq p.1 + residualSq p.2) ∂productMeasure) =
        H * ∫ x, residualSq x ∂normalizedIntervalMeasure := by
    rw [integral_const_mul, integral_add hfst hsnd, integral_fun_fst, integral_fun_snd, hmass]
    simp only [smul_eq_mul, one_mul]
    ring
  rw [trainableNormSq_populationGradient_eq_product_tangentKernel_energy
    fixed parameters htarget]
  calc
    ∫ p, residualTangentKernelIntegrand fixed parameters target p
        ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure) =
        ∫ p, residualTangentKernelIntegrand fixed parameters target p ∂productMeasure := by
      rfl
    _ ≤ ∫ p, (H / 2) * (residualSq p.1 + residualSq p.2) ∂productMeasure := henergy
    _ = H * ∫ x, residualSq x ∂normalizedIntervalMeasure := hintegral
    _ = 2 * H * populationLoss fixed parameters target := by
      unfold populationLoss populationNormSq
      dsimp [residualSq]
      ring

end

end MMNNTrain
