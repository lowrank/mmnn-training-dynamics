import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianCovarianceTangentComparison

/-!
# Local integral error for the post-kick Gaussian parametrix

This module isolates the deterministic local-integration step.  A quadratic
nonlinear-kernel error and a Lipschitz profile error are split algebraically
and integrated against the first three absolute Gaussian moments.  All
analytic hypotheses are explicit, so the result can be composed with a
concrete post-kick chord estimate without asserting the final covariance
defect.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- Algebraic separation of kernel and profile errors. -/
theorem abs_kernel_mul_profile_sub_reference_le
    (K G p p0 : ℝ) (hG : 0 ≤ G) :
    |K * p - G * p0| ≤ |K - G| * |p| + G * |p - p0| := by
  rw [show K * p - G * p0 = (K - G) * p + G * (p - p0) by ring]
  calc
    |(K - G) * p + G * (p - p0)| ≤
        |(K - G) * p| + |G * (p - p0)| := abs_add_le _ _
    _ = |K - G| * |p| + G * |p - p0| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hG]

/-- A quadratic kernel comparison and a Lipschitz profile comparison give a
pointwise majorant involving Gaussian weights of orders one through three. -/
theorem abs_kernel_profile_local_error_le_gaussian_moments
    (K G p : ℝ → ℝ) (p0 C1 C2 scale : ℝ)
    (hscale : 0 < scale) (_hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (u : ℝ) (hG : 0 ≤ G u)
    (hkernel : |K u - G u| ≤ C2 * |u| ^ 2 * G u)
    (hprofile : |p u - p0| ≤ C1 * |u| / scale) :
    |K u * p u - G u * p0| ≤
      (C1 / scale) * (|u| * G u) +
        (C2 * |p0|) * (|u| ^ 2 * G u) +
          (C1 * C2 / scale) * (|u| ^ 3 * G u) := by
  have hp : |p u| ≤ |p0| + C1 * |u| / scale := by
    calc
      |p u| = |(p u - p0) + p0| := by ring_nf
      _ ≤ |p u - p0| + |p0| := abs_add_le _ _
      _ ≤ C1 * |u| / scale + |p0| := add_le_add_left hprofile _
      _ = |p0| + C1 * |u| / scale := add_comm _ _
  calc
    |K u * p u - G u * p0| ≤
        |K u - G u| * |p u| + G u * |p u - p0| :=
      abs_kernel_mul_profile_sub_reference_le (K u) (G u) (p u) p0 hG
    _ ≤ (C2 * |u| ^ 2 * G u) *
          (|p0| + C1 * |u| / scale) + G u * (C1 * |u| / scale) := by
      gcongr
    _ = (C1 / scale) * (|u| * G u) +
          (C2 * |p0|) * (|u| ^ 2 * G u) +
            (C1 * C2 / scale) * (|u| ^ 3 * G u) := by
      field_simp [ne_of_gt hscale]
      ring_nf

/-- Local integration of the preceding pointwise estimate.  The measure is
Lebesgue measure restricted to `[-U,U]`; the right side exposes exactly the
first, second, and third absolute moments of the reference Gaussian weight. -/
theorem abs_integral_kernel_profile_local_error_le_gaussian_moments
    (K G p : ℝ → ℝ) (p0 C1 C2 scale U : ℝ)
    (hscale : 0 < scale) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (hG : ∀ u, |u| ≤ U → 0 ≤ G u)
    (hkernel : ∀ u, |u| ≤ U →
      |K u - G u| ≤ C2 * |u| ^ 2 * G u)
    (hprofile : ∀ u, |u| ≤ U →
      |p u - p0| ≤ C1 * |u| / scale)
    (hint1 : Integrable (fun u : ℝ ↦ |u| * G u)
      (volume.restrict (Icc (-U) U)))
    (hint2 : Integrable (fun u : ℝ ↦ |u| ^ 2 * G u)
      (volume.restrict (Icc (-U) U)))
    (hint3 : Integrable (fun u : ℝ ↦ |u| ^ 3 * G u)
      (volume.restrict (Icc (-U) U))) :
    |∫ u, (K u * p u - G u * p0) ∂(volume.restrict (Icc (-U) U))| ≤
      (C1 / scale) *
          (∫ u, |u| * G u ∂(volume.restrict (Icc (-U) U))) +
        (C2 * |p0|) *
          (∫ u, |u| ^ 2 * G u ∂(volume.restrict (Icc (-U) U))) +
        (C1 * C2 / scale) *
          (∫ u, |u| ^ 3 * G u ∂(volume.restrict (Icc (-U) U))) := by
  let μ : Measure ℝ := volume.restrict (Icc (-U) U)
  let majorant : ℝ → ℝ := fun u ↦
    (C1 / scale) * (|u| * G u) +
      (C2 * |p0|) * (|u| ^ 2 * G u) +
        (C1 * C2 / scale) * (|u| ^ 3 * G u)
  have hmajorant : Integrable majorant μ := by
    dsimp only [majorant, μ]
    exact ((hint1.const_mul _).add (hint2.const_mul _)).add (hint3.const_mul _)
  have hsplit : (∫ u, majorant u ∂μ) =
      (C1 / scale) * (∫ u, |u| * G u ∂μ) +
        (C2 * |p0|) * (∫ u, |u| ^ 2 * G u ∂μ) +
          (C1 * C2 / scale) * (∫ u, |u| ^ 3 * G u ∂μ) := by
    have h12 : Integrable (fun u : ℝ ↦
        (C1 / scale) * (|u| * G u) +
          (C2 * |p0|) * (|u| ^ 2 * G u)) μ :=
      (hint1.const_mul _).add (hint2.const_mul _)
    have h3 : Integrable (fun u : ℝ ↦
        (C1 * C2 / scale) * (|u| ^ 3 * G u)) μ := hint3.const_mul _
    dsimp only [majorant]
    rw [integral_add h12 h3]
    rw [integral_add (hint1.const_mul _) (hint2.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul]
  have hpointwise : ∀ᵐ u ∂μ,
      ‖K u * p u - G u * p0‖ ≤ majorant u := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    rw [Real.norm_eq_abs]
    apply abs_kernel_profile_local_error_le_gaussian_moments
      K G p p0 C1 C2 scale hscale hC1 hC2 u
    · apply hG u
      exact abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
    · apply hkernel u
      exact abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
    · apply hprofile u
      exact abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
  rw [← Real.norm_eq_abs]
  calc
    ‖∫ u, (K u * p u - G u * p0) ∂(volume.restrict (Icc (-U) U))‖ ≤
        ∫ u, majorant u ∂μ := by
      exact norm_integral_le_of_norm_le hmajorant hpointwise
    _ = (C1 / scale) *
          (∫ u, |u| * G u ∂(volume.restrict (Icc (-U) U))) +
        (C2 * |p0|) *
          (∫ u, |u| ^ 2 * G u ∂(volume.restrict (Icc (-U) U))) +
        (C1 * C2 / scale) *
          (∫ u, |u| ^ 3 * G u ∂(volume.restrict (Icc (-U) U))) := by
      simpa only [μ] using hsplit

/-- Two-weight pointwise local error estimate.  The reference kernel `G0`
controls the profile-variation term, while the potentially broader weight
`G1` controls the nonlinear kernel error. -/
theorem abs_kernel_profile_local_error_le_twoWeight_gaussian_moments
    (K G0 G1 p : ℝ → ℝ) (p0 C1 C2 scale : ℝ)
    (hscale : 0 < scale) (_hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (u : ℝ) (hG0 : 0 ≤ G0 u) (hG1 : 0 ≤ G1 u)
    (hkernel : |K u - G0 u| ≤ C2 * |u| ^ 2 * G1 u)
    (hprofile : |p u - p0| ≤ C1 * |u| / scale) :
    |K u * p u - G0 u * p0| ≤
      (C1 / scale) * (|u| * G0 u) +
        (C2 * |p0|) * (|u| ^ 2 * G1 u) +
          (C1 * C2 / scale) * (|u| ^ 3 * G1 u) := by
  have hp : |p u| ≤ |p0| + C1 * |u| / scale := by
    calc
      |p u| = |(p u - p0) + p0| := by ring_nf
      _ ≤ |p u - p0| + |p0| := abs_add_le _ _
      _ ≤ C1 * |u| / scale + |p0| := add_le_add_left hprofile _
      _ = |p0| + C1 * |u| / scale := add_comm _ _
  calc
    |K u * p u - G0 u * p0| ≤
        |K u - G0 u| * |p u| + G0 u * |p u - p0| :=
      abs_kernel_mul_profile_sub_reference_le (K u) (G0 u) (p u) p0 hG0
    _ ≤ (C2 * |u| ^ 2 * G1 u) *
          (|p0| + C1 * |u| / scale) + G0 u * (C1 * |u| / scale) := by
      gcongr
    _ = (C1 / scale) * (|u| * G0 u) +
          (C2 * |p0|) * (|u| ^ 2 * G1 u) +
            (C1 * C2 / scale) * (|u| ^ 3 * G1 u) := by
      field_simp [ne_of_gt hscale]
      ring_nf

/-- Local integral estimate with separate reference and kernel-error weights.
The first absolute moment belongs to `G0`; the second and third moments belong
to `G1`. -/
theorem abs_integral_kernel_profile_local_error_le_twoWeight_gaussian_moments
    (K G0 G1 p : ℝ → ℝ) (p0 C1 C2 scale U : ℝ)
    (hscale : 0 < scale) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (hG0 : ∀ u, |u| ≤ U → 0 ≤ G0 u)
    (hG1 : ∀ u, |u| ≤ U → 0 ≤ G1 u)
    (hkernel : ∀ u, |u| ≤ U →
      |K u - G0 u| ≤ C2 * |u| ^ 2 * G1 u)
    (hprofile : ∀ u, |u| ≤ U →
      |p u - p0| ≤ C1 * |u| / scale)
    (hint0one : Integrable (fun u : ℝ ↦ |u| * G0 u)
      (volume.restrict (Icc (-U) U)))
    (hint1two : Integrable (fun u : ℝ ↦ |u| ^ 2 * G1 u)
      (volume.restrict (Icc (-U) U)))
    (hint1three : Integrable (fun u : ℝ ↦ |u| ^ 3 * G1 u)
      (volume.restrict (Icc (-U) U))) :
    |∫ u, (K u * p u - G0 u * p0) ∂(volume.restrict (Icc (-U) U))| ≤
      (C1 / scale) *
          (∫ u, |u| * G0 u ∂(volume.restrict (Icc (-U) U))) +
        (C2 * |p0|) *
          (∫ u, |u| ^ 2 * G1 u ∂(volume.restrict (Icc (-U) U))) +
        (C1 * C2 / scale) *
          (∫ u, |u| ^ 3 * G1 u ∂(volume.restrict (Icc (-U) U))) := by
  let μ : Measure ℝ := volume.restrict (Icc (-U) U)
  let majorant : ℝ → ℝ := fun u ↦
    (C1 / scale) * (|u| * G0 u) +
      (C2 * |p0|) * (|u| ^ 2 * G1 u) +
        (C1 * C2 / scale) * (|u| ^ 3 * G1 u)
  have hmajorant : Integrable majorant μ := by
    dsimp only [majorant, μ]
    exact ((hint0one.const_mul _).add (hint1two.const_mul _)).add
      (hint1three.const_mul _)
  have hsplit : (∫ u, majorant u ∂μ) =
      (C1 / scale) * (∫ u, |u| * G0 u ∂μ) +
        (C2 * |p0|) * (∫ u, |u| ^ 2 * G1 u ∂μ) +
          (C1 * C2 / scale) * (∫ u, |u| ^ 3 * G1 u ∂μ) := by
    have h12 : Integrable (fun u : ℝ ↦
        (C1 / scale) * (|u| * G0 u) +
          (C2 * |p0|) * (|u| ^ 2 * G1 u)) μ :=
      (hint0one.const_mul _).add (hint1two.const_mul _)
    have h3 : Integrable (fun u : ℝ ↦
        (C1 * C2 / scale) * (|u| ^ 3 * G1 u)) μ := hint1three.const_mul _
    dsimp only [majorant]
    rw [integral_add h12 h3]
    rw [integral_add (hint0one.const_mul _) (hint1two.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul]
  have hpointwise : ∀ᵐ u ∂μ,
      ‖K u * p u - G0 u * p0‖ ≤ majorant u := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    have huU : |u| ≤ U :=
      abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rw [Real.norm_eq_abs]
    exact abs_kernel_profile_local_error_le_twoWeight_gaussian_moments
      K G0 G1 p p0 C1 C2 scale hscale hC1 hC2 u
        (hG0 u huU) (hG1 u huU) (hkernel u huU) (hprofile u huU)
  rw [← Real.norm_eq_abs]
  calc
    ‖∫ u, (K u * p u - G0 u * p0) ∂(volume.restrict (Icc (-U) U))‖ ≤
        ∫ u, majorant u ∂μ := by
      exact norm_integral_le_of_norm_le hmajorant hpointwise
    _ = (C1 / scale) *
          (∫ u, |u| * G0 u ∂(volume.restrict (Icc (-U) U))) +
        (C2 * |p0|) *
          (∫ u, |u| ^ 2 * G1 u ∂(volume.restrict (Icc (-U) U))) +
        (C1 * C2 / scale) *
          (∫ u, |u| ^ 3 * G1 u ∂(volume.restrict (Icc (-U) U))) := by
      simpa only [μ] using hsplit

end

end MMNNTrain
