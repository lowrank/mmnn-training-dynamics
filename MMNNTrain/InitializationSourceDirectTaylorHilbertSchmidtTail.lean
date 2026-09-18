import MMNNTrain.InitializationSourceDirectTaylorH10HilbertSchmidtBound
import MMNNTrain.InitializationDirectTaylorEuclideanGram
import MMNNTrain.InitializationStrictComplementHilbertSchmidtReduction

/-!
The literal direct-Taylor remainder columns give a Hilbert--Schmidt tail for
the ambient source-minus-Legendre-compression map.  This file performs only
finite coordinate bookkeeping; it does not estimate the displayed remainder
sum as a function of the degree or initialization environment.
-/

namespace MMNNTrain

open MeasureTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

/-- On a Euclidean coordinate basis vector, the direct-Taylor error has
exactly one standardized concrete remainder column in every field component. -/
theorem norm_sq_sourceInitialAmplitudeL2HilbertEuclidean_sub_directTaylorCompression_basisFun
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) (k : Fin n) :
    ‖(sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e -
        (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompressionAmbient e M).
          toContinuousLinearMap)
        (EuclideanSpace.basisFun (Fin n) ℝ k)‖ ^ 2 =
      ∑ q, (|(Real.sqrt (n : ℝ))⁻¹| *
        ‖initialAmplitudeDirectTaylorRemainderL2 e q k M‖) ^ 2 := by
  have hcoordinate : (EuclideanSpace.equiv (Fin n) ℝ)
      (EuclideanSpace.basisFun (Fin n) ℝ k) = Pi.single k 1 := by
    rw [EuclideanSpace.basisFun_apply]
    rfl
  have hfield :
      (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e -
          (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompressionAmbient e M).
            toContinuousLinearMap)
          (EuclideanSpace.basisFun (Fin n) ℝ k) =
        WithLp.toLp 2 (fun q ↦ (Real.sqrt (n : ℝ))⁻¹ •
          initialAmplitudeDirectTaylorRemainderL2 e q k M) := by
    rw [sub_apply,
      sourceInitialAmplitudeL2HilbertEuclidean_sub_directTaylorCompression_eq_sum e M,
      hcoordinate]
    apply PiLp.ext
    intro q
    change (PiLp.projₗ (𝕜 := ℝ)
      (β := fun _ : Option (Fin r) ↦ Lp ℝ 2 normalizedIntervalMeasure) 2 q)
        (∑ q', shiftedLegendreHilbertSingleLinearMap q'
          (∑ k', ((Real.sqrt (n : ℝ))⁻¹ * Pi.single k 1 k') •
            initialAmplitudeDirectTaylorRemainderL2 e q' k' M)) = _
    rw [map_sum, Finset.sum_eq_single q]
    · rw [shiftedLegendreHilbertSingleLinearMap_apply]
      change PiLp.single
        (β := fun _ : Option (Fin r) ↦ Lp ℝ 2 normalizedIntervalMeasure) 2 q
          (∑ k', ((Real.sqrt (n : ℝ))⁻¹ * Pi.single k 1 k') •
            initialAmplitudeDirectTaylorRemainderL2 e q k' M) q = _
      rw [PiLp.single_eq_same]
      simp [Pi.single_apply]
    · intro q' _ hq'
      rw [shiftedLegendreHilbertSingleLinearMap_apply]
      change PiLp.single
        (β := fun _ : Option (Fin r) ↦ Lp ℝ 2 normalizedIntervalMeasure) 2 q'
          (∑ k', ((Real.sqrt (n : ℝ))⁻¹ * Pi.single k 1 k') •
            initialAmplitudeDirectTaylorRemainderL2 e q' k' M) q = 0
      rw [PiLp.single_eq_of_ne 2 (Ne.symm hq')]
    · simp
  rw [hfield, PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro q _
  rw [norm_smul, Real.norm_eq_abs]

/-- The direct-Taylor ambient error has Hilbert--Schmidt norm bounded by the
square root of the literal finite standardized remainder-column sum. -/
theorem euclideanBasisHilbertSchmidtNorm_sourceInitialAmplitude_sub_directTaylorCompression_le
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    euclideanBasisHilbertSchmidtNorm
      (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e -
        (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompressionAmbient e M).
          toContinuousLinearMap) ≤
      Real.sqrt (∑ q, ∑ k,
        (|(Real.sqrt (n : ℝ))⁻¹| *
          ‖initialAmplitudeDirectTaylorRemainderL2 e q k M‖) ^ 2) := by
  have hsq : euclideanBasisHilbertSchmidtNorm
      (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e -
        (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompressionAmbient e M).
          toContinuousLinearMap) ^ 2 =
      ∑ q, ∑ k,
        (|(Real.sqrt (n : ℝ))⁻¹| *
          ‖initialAmplitudeDirectTaylorRemainderL2 e q k M‖) ^ 2 := by
    rw [euclideanBasisHilbertSchmidtNorm_sq]
    calc
      ∑ k : Fin n,
          ‖(sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e -
              (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompressionAmbient e M).
                toContinuousLinearMap)
              (EuclideanSpace.basisFun (Fin n) ℝ k)‖ ^ 2 =
          ∑ k : Fin n, ∑ q,
            (|(Real.sqrt (n : ℝ))⁻¹| *
              ‖initialAmplitudeDirectTaylorRemainderL2 e q k M‖) ^ 2 := by
            apply Finset.sum_congr rfl
            intro k _
            exact
              norm_sq_sourceInitialAmplitudeL2HilbertEuclidean_sub_directTaylorCompression_basisFun
                e M k
      _ = ∑ q, ∑ k,
          (|(Real.sqrt (n : ℝ))⁻¹| *
            ‖initialAmplitudeDirectTaylorRemainderL2 e q k M‖) ^ 2 := Finset.sum_comm
  apply le_of_sq_le_sq
  · rw [Real.sq_sqrt]
    · exact le_of_eq hsq
    · exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · exact Real.sqrt_nonneg _

/-- The shifted-Legendre compression is no worse in coordinate
Hilbert--Schmidt norm than the explicit direct-Taylor candidate. -/
theorem euclideanBasisHilbertSchmidtNorm_sourceInitialAmplitude_sub_compression_le_directTaylor
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    euclideanBasisHilbertSchmidtNorm
      (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e -
        sourceShiftedLegendreL2HilbertEuclideanCompressionAmbient e M) ≤
      euclideanBasisHilbertSchmidtNorm
        (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e -
          (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompressionAmbient e M).
            toContinuousLinearMap) := by
  apply le_of_sq_le_sq
  · rw [euclideanBasisHilbertSchmidtNorm_sq, euclideanBasisHilbertSchmidtNorm_sq]
    apply Finset.sum_le_sum
    intro k _
    have hcoordinate :
        ‖(sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e -
            sourceShiftedLegendreL2HilbertEuclideanCompressionAmbient e M)
            (EuclideanSpace.basisFun (Fin n) ℝ k)‖ ≤
          ‖(sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e -
              (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompressionAmbient e M).
                toContinuousLinearMap)
              (EuclideanSpace.basisFun (Fin n) ℝ k)‖ := by
      change ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
          (EuclideanSpace.basisFun (Fin n) ℝ k) -
          sourceShiftedLegendreL2HilbertEuclideanCompressionAmbient e M
            (EuclideanSpace.basisFun (Fin n) ℝ k)‖ ≤
        ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
          (EuclideanSpace.basisFun (Fin n) ℝ k) -
          sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompressionAmbient e M
            (EuclideanSpace.basisFun (Fin n) ℝ k)‖
      apply norm_sub_sourceShiftedLegendreL2HilbertEuclideanCompressionAmbient_le e M
        (EuclideanSpace.basisFun (Fin n) ℝ k)
        ((sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompressionAmbient e M)
          (EuclideanSpace.basisFun (Fin n) ℝ k))
      rw [sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompressionAmbient_apply]
      exact (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompression e M
        (EuclideanSpace.basisFun (Fin n) ℝ k)).property
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hcoordinate
  · unfold euclideanBasisHilbertSchmidtNorm
    exact norm_nonneg _

/-- The literal standardized remainder-column sum is bounded by the squared
smooth-core `H^10` jet Hilbert--Schmidt norm. -/
theorem sourceInitialAmplitudeDirectTaylorRemainder_sum_le_H10JetHSNorm_sq
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) (hM : 10 ≤ M) :
    ∑ q, ∑ k,
      (|(Real.sqrt (n : ℝ))⁻¹| *
        ‖initialAmplitudeDirectTaylorRemainderL2 e q k M‖) ^ 2 ≤
      sourceInitialAmplitudeDirectTaylorRemainderH10JetHSNorm
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 M hM ^ 2 := by
  have hcolumn (q : Option (Fin r)) (k : Fin n) :
      (|(Real.sqrt (n : ℝ))⁻¹| *
        ‖initialAmplitudeDirectTaylorRemainderL2 e q k M‖) ^ 2 ≤
        ‖sourceInitialAmplitudeDirectTaylorRemainderH10Jet
          (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
          (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 q k M hM‖ ^ 2 := by
    have hnorm := norm_smul_initialAmplitudeDirectTaylorRemainderL2_le_sourceH10Jet
      e q k M hM
    calc
      (|(Real.sqrt (n : ℝ))⁻¹| *
          ‖initialAmplitudeDirectTaylorRemainderL2 e q k M‖) ^ 2 =
          ‖(Real.sqrt (n : ℝ))⁻¹ •
            initialAmplitudeDirectTaylorRemainderL2 e q k M‖ ^ 2 := by
              rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖sourceInitialAmplitudeDirectTaylorRemainderH10Jet
          (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
          (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 q k M hM‖ ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hnorm
  calc
    (∑ q, ∑ k,
        (|(Real.sqrt (n : ℝ))⁻¹| *
          ‖initialAmplitudeDirectTaylorRemainderL2 e q k M‖) ^ 2) ≤
        ∑ q, ∑ k,
          ‖sourceInitialAmplitudeDirectTaylorRemainderH10Jet
            (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
            (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 q k M hM‖ ^ 2 := by
          apply Finset.sum_le_sum
          intro q _
          exact Finset.sum_le_sum fun k _ ↦ hcolumn q k
    _ = sourceInitialAmplitudeDirectTaylorRemainderH10JetHSNorm
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 M hM ^ 2 := by
          rw [sourceInitialAmplitudeDirectTaylorRemainderH10JetHSNorm, Real.sq_sqrt]
          · simp only [Fintype.sum_prod_type]
          · exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The ambient source-minus-Legendre-compression Hilbert--Schmidt tail is
controlled by the finite standardized smooth-core `H^10` jet quantity. -/
theorem euclideanBasisHilbertSchmidtNorm_sourceInitialAmplitude_sub_compression_le_H10JetHSNorm
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) (hM : 10 ≤ M) :
    euclideanBasisHilbertSchmidtNorm
      (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e -
        sourceShiftedLegendreL2HilbertEuclideanCompressionAmbient e M) ≤
      sourceInitialAmplitudeDirectTaylorRemainderH10JetHSNorm
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 M hM := by
  have hsum := sourceInitialAmplitudeDirectTaylorRemainder_sum_le_H10JetHSNorm_sq e M hM
  have hsumNonneg : 0 ≤ ∑ q, ∑ k,
      (|(Real.sqrt (n : ℝ))⁻¹| *
        ‖initialAmplitudeDirectTaylorRemainderL2 e q k M‖) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hroot : Real.sqrt (∑ q, ∑ k,
      (|(Real.sqrt (n : ℝ))⁻¹| *
        ‖initialAmplitudeDirectTaylorRemainderL2 e q k M‖) ^ 2) ≤
      sourceInitialAmplitudeDirectTaylorRemainderH10JetHSNorm
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 M hM := by
    apply le_of_sq_le_sq
    · rw [Real.sq_sqrt hsumNonneg]
      exact hsum
    · unfold sourceInitialAmplitudeDirectTaylorRemainderH10JetHSNorm
      exact Real.sqrt_nonneg _
  exact
    (euclideanBasisHilbertSchmidtNorm_sourceInitialAmplitude_sub_compression_le_directTaylor
      e M).trans
      ((euclideanBasisHilbertSchmidtNorm_sourceInitialAmplitude_sub_directTaylorCompression_le e M).
        trans hroot)

/-- The literal direct-Taylor remainder sum supplies the ambient tail needed
by the strict actual-complement Hilbert--Schmidt reduction. -/
theorem sourceInitialAmplitude_comp_strictHighComplement_directTaylorRemainder_hs_le
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (tau : ℝ) (htau : 0 ≤ tau) :
    euclideanBasisHilbertSchmidtNorm
      ((sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e).comp
        (Matrix.toEuclideanCLM (sourceActualCompressionStrictHighComplementMatrix
          (M := M) e tau))) ≤
      Real.sqrt (∑ q, ∑ k,
        (|(Real.sqrt (n : ℝ))⁻¹| *
          ‖initialAmplitudeDirectTaylorRemainderL2 e q k M‖) ^ 2) +
        tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) := by
  apply euclideanBasisHilbertSchmidtNorm_sourceInitialAmplitude_comp_strictHighComplement_le
    e tau _ htau
  exact (euclideanBasisHilbertSchmidtNorm_sourceInitialAmplitude_sub_compression_le_directTaylor
    e M).trans
      (euclideanBasisHilbertSchmidtNorm_sourceInitialAmplitude_sub_directTaylorCompression_le e M)

/-- The strict actual complement is controlled by the finite standardized
smooth-core `H^10` jet Hilbert--Schmidt quantity, with no residual tail
premise.  This is a deterministic bridge, not a degree-rate claim. -/
theorem sourceInitialAmplitude_comp_strictHighComplement_H10Jet_hs_le
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (tau : ℝ) (htau : 0 ≤ tau)
    (hM : 10 ≤ M) :
    euclideanBasisHilbertSchmidtNorm
      ((sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e).comp
        (Matrix.toEuclideanCLM (sourceActualCompressionStrictHighComplementMatrix
          (M := M) e tau))) ≤
      sourceInitialAmplitudeDirectTaylorRemainderH10JetHSNorm
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 M hM +
        tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) := by
  apply euclideanBasisHilbertSchmidtNorm_sourceInitialAmplitude_comp_strictHighComplement_le
    e tau _ htau
  exact euclideanBasisHilbertSchmidtNorm_sourceInitialAmplitude_sub_compression_le_H10JetHSNorm
    e M hM

end

end MMNNTrain
