import MMNNTrain.Initialization.Compression.Spectral.InitializationActualCompressionSpectralCutoff
import MMNNTrain.Initialization.Compression.Spectral.InitializationAmplitudeCompressionApproximation
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Normed.Lp.PiLp

/-!
Finite-coordinate Hilbert--Schmidt bookkeeping for the actual strict
spectral complement.

The only analytic input to the final reduction is a Hilbert--Schmidt tail for
the ambient source-minus-compression error.  Right composition by the actual
complement, the strict cutoff estimate, and the finite Legendre output
dimension supply all remaining bounds deterministically.
-/

namespace MMNNTrain

open scoped InnerProduct Matrix.Norms.L2Operator

noncomputable section

/-- The Hilbert--Schmidt norm of a map out of the Euclidean amplitude space,
written using its canonical coordinate orthonormal basis. -/
noncomputable def euclideanBasisHilbertSchmidtNorm {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : InitialAmplitudeEuclideanSpace n →L[ℝ] E) : ℝ :=
  ‖WithLp.toLp 2 (fun k : Fin n ↦
    T (EuclideanSpace.basisFun (Fin n) ℝ k))‖

/-- The squared coordinate Hilbert--Schmidt norm is the literal finite sum
of squared basis images. -/
theorem euclideanBasisHilbertSchmidtNorm_sq {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : InitialAmplitudeEuclideanSpace n →L[ℝ] E) :
    euclideanBasisHilbertSchmidtNorm T ^ 2 =
      ∑ k : Fin n, ‖T (EuclideanSpace.basisFun (Fin n) ℝ k)‖ ^ 2 := by
  simp only [euclideanBasisHilbertSchmidtNorm, PiLp.norm_sq_eq_of_L2]

/-- Coordinate Hilbert--Schmidt norm obeys the triangle inequality. -/
theorem euclideanBasisHilbertSchmidtNorm_add_le {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S T : InitialAmplitudeEuclideanSpace n →L[ℝ] E) :
    euclideanBasisHilbertSchmidtNorm (S + T) ≤
      euclideanBasisHilbertSchmidtNorm S + euclideanBasisHilbertSchmidtNorm T := by
  change ‖WithLp.toLp 2 (fun k : Fin n ↦
    (S + T) (EuclideanSpace.basisFun (Fin n) ℝ k))‖ ≤ _
  rw [show (fun k : Fin n ↦ (S + T) (EuclideanSpace.basisFun (Fin n) ℝ k)) =
      (fun k ↦ S (EuclideanSpace.basisFun (Fin n) ℝ k)) +
        fun k ↦ T (EuclideanSpace.basisFun (Fin n) ℝ k) by rfl,
    WithLp.toLp_add]
  exact norm_add_le _ _

/-- A coordinate Hilbert--Schmidt bound controls the value of a source map
on every Euclidean input.  This is the finite Cauchy--Schwarz step used to
turn a width-normalized map comparison into a field comparison. -/
theorem norm_apply_le_norm_mul_euclideanBasisHilbertSchmidtNorm
    {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : InitialAmplitudeEuclideanSpace n →L[ℝ] E)
    (xi : InitialAmplitudeEuclideanSpace n) :
    ‖T xi‖ ≤ ‖xi‖ * euclideanBasisHilbertSchmidtNorm T := by
  have hrepresentation :
      T xi = ∑ k, xi k • T (EuclideanSpace.basisFun (Fin n) ℝ k) := by
    nth_rw 1 [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr xi]
    simp only [map_sum, map_smul, EuclideanSpace.basisFun_repr]
  have hxi : ∑ k : Fin n, |xi k| ^ 2 = ‖xi‖ ^ 2 := by
    rw [show (∑ k : Fin n, |xi k| ^ 2) = ∑ k : Fin n, xi k ^ 2 by
      apply Finset.sum_congr rfl
      intro k _
      rw [sq_abs]]
    rw [EuclideanSpace.real_norm_sq_eq]
  have hhs_nonneg : 0 ≤ euclideanBasisHilbertSchmidtNorm T := by
    exact norm_nonneg _
  rw [hrepresentation]
  calc
    ‖∑ k, xi k • T (EuclideanSpace.basisFun (Fin n) ℝ k)‖ ≤
        ∑ k, ‖xi k • T (EuclideanSpace.basisFun (Fin n) ℝ k)‖ :=
      norm_sum_le _ _
    _ = ∑ k, |xi k| * ‖T (EuclideanSpace.basisFun (Fin n) ℝ k)‖ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [norm_smul, Real.norm_eq_abs]
    _ ≤ √(∑ k, |xi k| ^ 2) *
        √(∑ k, ‖T (EuclideanSpace.basisFun (Fin n) ℝ k)‖ ^ 2) := by
      exact Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
        (fun k ↦ |xi k|)
        (fun k ↦ ‖T (EuclideanSpace.basisFun (Fin n) ℝ k)‖)
    _ = ‖xi‖ * euclideanBasisHilbertSchmidtNorm T := by
      rw [hxi, ← euclideanBasisHilbertSchmidtNorm_sq,
        Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _),
        Real.sqrt_sq_eq_abs, abs_of_nonneg hhs_nonneg]

/-- Inclusion of a subspace into its ambient normed space preserves the
coordinate Hilbert--Schmidt norm. -/
theorem euclideanBasisHilbertSchmidtNorm_subtypeL_comp_eq
    {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Submodule ℝ E) (T : InitialAmplitudeEuclideanSpace n →L[ℝ] U) :
    euclideanBasisHilbertSchmidtNorm (U.subtypeL.comp T) =
      euclideanBasisHilbertSchmidtNorm T := by
  have hsq : euclideanBasisHilbertSchmidtNorm (U.subtypeL.comp T) ^ 2 =
      euclideanBasisHilbertSchmidtNorm T ^ 2 := by
    rw [euclideanBasisHilbertSchmidtNorm_sq, euclideanBasisHilbertSchmidtNorm_sq]
    apply Finset.sum_congr rfl
    intro k _
    rfl
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact h
  · have hleft : 0 ≤ euclideanBasisHilbertSchmidtNorm (U.subtypeL.comp T) := by
      unfold euclideanBasisHilbertSchmidtNorm
      exact norm_nonneg _
    have hright : 0 ≤ euclideanBasisHilbertSchmidtNorm T := by
      unfold euclideanBasisHilbertSchmidtNorm
      exact norm_nonneg _
    linarith

/-- For a finite-dimensional output space, coordinate Hilbert--Schmidt mass
may equivalently be summed over the adjoint images of an output basis. -/
theorem euclideanBasisHilbertSchmidtNorm_sq_eq_sum_adjoint_apply
    {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (T : InitialAmplitudeEuclideanSpace n →L[ℝ] E) :
    euclideanBasisHilbertSchmidtNorm T ^ 2 =
      ∑ j : Fin (Module.finrank ℝ E), ‖(T†) (stdOrthonormalBasis ℝ E j)‖ ^ 2 := by
  calc
    euclideanBasisHilbertSchmidtNorm T ^ 2 =
        LinearMap.trace ℝ (InitialAmplitudeEuclideanSpace n)
          ((T†).toLinearMap ∘ₗ T.toLinearMap) := by
            rw [euclideanBasisHilbertSchmidtNorm_sq]
            symm
            rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin n) ℝ)]
            apply Finset.sum_congr rfl
            intro k _
            simp only [LinearMap.comp_apply]
            change inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ k)
              ((T†) (T (EuclideanSpace.basisFun (Fin n) ℝ k))) = _
            simpa only [real_inner_self_eq_norm_sq] using
              (ContinuousLinearMap.adjoint_inner_right T
                (EuclideanSpace.basisFun (Fin n) ℝ k)
                (T (EuclideanSpace.basisFun (Fin n) ℝ k)))
    _ = LinearMap.trace ℝ E (T.toLinearMap ∘ₗ (T†).toLinearMap) :=
      LinearMap.trace_comp_comm' T.toLinearMap (T†).toLinearMap
    _ = ∑ j : Fin (Module.finrank ℝ E), ‖(T†) (stdOrthonormalBasis ℝ E j)‖ ^ 2 := by
      rw [LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ E)]
      apply Finset.sum_congr rfl
      intro j _
      simp only [LinearMap.comp_apply]
      change inner ℝ (stdOrthonormalBasis ℝ E j)
        (T ((T†) (stdOrthonormalBasis ℝ E j))) = _
      simpa only [ContinuousLinearMap.adjoint_adjoint, real_inner_self_eq_norm_sq] using
        (ContinuousLinearMap.adjoint_inner_right (T†)
          (stdOrthonormalBasis ℝ E j)
          ((T†) (stdOrthonormalBasis ℝ E j)))

/-- Right composition by a pointwise norm contraction cannot increase the
coordinate Hilbert--Schmidt norm.  Its proof moves to the finite range of
the left map, so no finite-dimensional hypothesis on the ambient output is
needed. -/
theorem euclideanBasisHilbertSchmidtNorm_comp_le_of_forall_norm_le
    {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : InitialAmplitudeEuclideanSpace n →L[ℝ] E)
    (Q : InitialAmplitudeEuclideanSpace n →L[ℝ] InitialAmplitudeEuclideanSpace n)
    (hQ : ∀ x, ‖Q x‖ ≤ ‖x‖) :
    euclideanBasisHilbertSchmidtNorm (A.comp Q) ≤ euclideanBasisHilbertSchmidtNorm A := by
  let B : InitialAmplitudeEuclideanSpace n →L[ℝ] A.range := A.rangeRestrict
  have hA : A = A.range.subtypeL.comp B := by
    ext x
    rfl
  have hAQ : A.comp Q = A.range.subtypeL.comp (B.comp Q) := by
    ext x
    rfl
  have hnormQ : ‖Q‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound Q zero_le_one
    intro x
    simpa only [one_mul] using hQ x
  have hadjointNorm : ‖Q†‖ ≤ 1 := by
    simpa only [LinearIsometryEquiv.norm_map] using hnormQ
  have hQadjoint (x : InitialAmplitudeEuclideanSpace n) : ‖(Q†) x‖ ≤ ‖x‖ := by
    calc
      ‖(Q†) x‖ ≤ ‖Q†‖ * ‖x‖ := (Q†).le_opNorm _
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hadjointNorm (norm_nonneg _)
      _ = ‖x‖ := one_mul _
  have hB : euclideanBasisHilbertSchmidtNorm (B.comp Q) ≤
      euclideanBasisHilbertSchmidtNorm B := by
    apply le_of_sq_le_sq
    · rw [euclideanBasisHilbertSchmidtNorm_sq_eq_sum_adjoint_apply,
        euclideanBasisHilbertSchmidtNorm_sq_eq_sum_adjoint_apply]
      calc
        ∑ j : Fin (Module.finrank ℝ A.range),
            ‖((B.comp Q)†) (stdOrthonormalBasis ℝ A.range j)‖ ^ 2 =
            ∑ j : Fin (Module.finrank ℝ A.range),
              ‖(Q†) ((B†) (stdOrthonormalBasis ℝ A.range j))‖ ^ 2 := by
                apply Finset.sum_congr rfl
                intro j _
                simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply]
        _ ≤ ∑ j : Fin (Module.finrank ℝ A.range),
            ‖(B†) (stdOrthonormalBasis ℝ A.range j)‖ ^ 2 := by
              apply Finset.sum_le_sum
              intro j _
              exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hQadjoint _)
    · unfold euclideanBasisHilbertSchmidtNorm
      exact norm_nonneg _
  calc
    euclideanBasisHilbertSchmidtNorm (A.comp Q) =
        euclideanBasisHilbertSchmidtNorm (A.range.subtypeL.comp (B.comp Q)) := by
          rw [← hAQ]
    _ = euclideanBasisHilbertSchmidtNorm (B.comp Q) :=
      euclideanBasisHilbertSchmidtNorm_subtypeL_comp_eq A.range (B.comp Q)
    _ ≤ euclideanBasisHilbertSchmidtNorm B := hB
    _ = euclideanBasisHilbertSchmidtNorm (A.range.subtypeL.comp B) :=
      (euclideanBasisHilbertSchmidtNorm_subtypeL_comp_eq A.range B).symm
    _ = euclideanBasisHilbertSchmidtNorm A := by rw [← hA]

/-- A pointwise operator bound controls the coordinate Hilbert--Schmidt norm
by the square root of the finite output dimension. -/
theorem euclideanBasisHilbertSchmidtNorm_le_mul_sqrt_finrank_of_forall_norm_le
    {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (T : InitialAmplitudeEuclideanSpace n →L[ℝ] E)
    {tau : ℝ} (htau : 0 ≤ tau) (hT : ∀ x, ‖T x‖ ≤ tau * ‖x‖) :
    euclideanBasisHilbertSchmidtNorm T ≤ tau * Real.sqrt (Module.finrank ℝ E) := by
  have hnorm : ‖T‖ ≤ tau :=
    ContinuousLinearMap.opNorm_le_bound T htau hT
  have hadjointNorm : ‖T†‖ ≤ tau := by
    simpa only [LinearIsometryEquiv.norm_map] using hnorm
  have hpoint (j : Fin (Module.finrank ℝ E)) :
      ‖(T†) (stdOrthonormalBasis ℝ E j)‖ ≤ tau := by
    calc
      ‖(T†) (stdOrthonormalBasis ℝ E j)‖ ≤
          ‖T†‖ * ‖stdOrthonormalBasis ℝ E j‖ := (T†).le_opNorm _
      _ = ‖T†‖ := by rw [(stdOrthonormalBasis ℝ E).norm_eq_one, mul_one]
      _ ≤ tau := hadjointNorm
  have hsq : euclideanBasisHilbertSchmidtNorm T ^ 2 ≤
      (Module.finrank ℝ E : ℝ) * tau ^ 2 := by
    rw [euclideanBasisHilbertSchmidtNorm_sq_eq_sum_adjoint_apply]
    calc
      ∑ j : Fin (Module.finrank ℝ E), ‖(T†) (stdOrthonormalBasis ℝ E j)‖ ^ 2 ≤
          ∑ _j : Fin (Module.finrank ℝ E), tau ^ 2 := by
            apply Finset.sum_le_sum
            intro j _
            exact (sq_le_sq₀ (norm_nonneg _) htau).mpr (hpoint j)
      _ = (Module.finrank ℝ E : ℝ) * tau ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have htarget : (tau * Real.sqrt (Module.finrank ℝ E)) ^ 2 =
      (Module.finrank ℝ E : ℝ) * tau ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  apply le_of_sq_le_sq
  · rw [htarget]
    exact hsq
  · exact mul_nonneg htau (Real.sqrt_nonneg _)

/-- A supplied natural output-dimension bound gives the usual finite-rank
Hilbert--Schmidt estimate. -/
theorem euclideanBasisHilbertSchmidtNorm_le_mul_sqrt_of_forall_norm_le
    {n d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (T : InitialAmplitudeEuclideanSpace n →L[ℝ] E)
    {tau : ℝ} (htau : 0 ≤ tau) (hT : ∀ x, ‖T x‖ ≤ tau * ‖x‖)
    (hdim : Module.finrank ℝ E ≤ d) :
    euclideanBasisHilbertSchmidtNorm T ≤ tau * Real.sqrt (d : ℝ) := by
  have hdimReal : (Module.finrank ℝ E : ℝ) ≤ d := by
    exact_mod_cast hdim
  calc
    euclideanBasisHilbertSchmidtNorm T ≤
        tau * Real.sqrt (Module.finrank ℝ E) :=
      euclideanBasisHilbertSchmidtNorm_le_mul_sqrt_finrank_of_forall_norm_le T htau hT
    _ ≤ tau * Real.sqrt (d : ℝ) := by
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdimReal) htau

/-- The actual strict complement has Hilbert--Schmidt mass at most its
threshold times the square root of the Legendre output dimension. -/
theorem euclideanBasisHilbertSchmidtNorm_sourceCompression_comp_strictHighComplement_le
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (tau : ℝ) (htau : 0 ≤ tau) :
    euclideanBasisHilbertSchmidtNorm
      ((sourceShiftedLegendreL2HilbertEuclideanCompression e M).comp
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
          (sourceActualCompressionStrictHighComplementMatrix
          (M := M) e tau))) ≤
      tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) := by
  let _ : FiniteDimensional ℝ (shiftedLegendreL2HilbertSubspace r M) :=
    finiteDimensional_shiftedLegendreL2HilbertSubspace r M
  apply euclideanBasisHilbertSchmidtNorm_le_mul_sqrt_of_forall_norm_le _ htau
  · intro x
    change ‖sourceShiftedLegendreL2HilbertEuclideanCompression e M
      ((sourceActualCompressionStrictHighComplementMatrix (M := M) e tau).toEuclideanLin x)‖ ≤
        tau * ‖x‖
    exact norm_sourceCompression_strictHighComplement_apply_le e tau htau x
  · exact finrank_shiftedLegendreL2HilbertSubspace_le r M

/-- An ambient compression tail plus the strict-complement spectral bound
controls the full source map on that complement.  The tail premise is the
only non-deterministic input: later analytic work must establish it. -/
theorem euclideanBasisHilbertSchmidtNorm_sourceInitialAmplitude_comp_strictHighComplement_le
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (tau rho : ℝ) (htau : 0 ≤ tau)
    (hTail : euclideanBasisHilbertSchmidtNorm
      (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e -
        sourceShiftedLegendreL2HilbertEuclideanCompressionAmbient e M) ≤ rho) :
    euclideanBasisHilbertSchmidtNorm
      ((sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e).comp
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
          (sourceActualCompressionStrictHighComplementMatrix
          (M := M) e tau))) ≤
      rho + tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) := by
  let Q := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
    (sourceActualCompressionStrictHighComplementMatrix (M := M) e tau)
  let L := sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
  let C := sourceShiftedLegendreL2HilbertEuclideanCompression e M
  let U := shiftedLegendreL2HilbertSubspace r M
  have htailProjected : euclideanBasisHilbertSchmidtNorm
      ((L - sourceShiftedLegendreL2HilbertEuclideanCompressionAmbient e M).comp Q) ≤ rho := by
    apply (euclideanBasisHilbertSchmidtNorm_comp_le_of_forall_norm_le
      (L - sourceShiftedLegendreL2HilbertEuclideanCompressionAmbient e M) Q _).trans hTail
    intro x
    change ‖(sourceActualCompressionStrictHighComplementMatrix
      (M := M) e tau).toEuclideanLin x‖ ≤ ‖x‖
    exact norm_sourceActualCompressionStrictHighComplement_apply_le e tau x
  have hcompression :
      euclideanBasisHilbertSchmidtNorm
        ((sourceShiftedLegendreL2HilbertEuclideanCompressionAmbient e M).comp Q) ≤
        tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) := by
    change euclideanBasisHilbertSchmidtNorm ((U.subtypeL.comp C).comp Q) ≤ _
    rw [ContinuousLinearMap.comp_assoc,
      euclideanBasisHilbertSchmidtNorm_subtypeL_comp_eq]
    exact euclideanBasisHilbertSchmidtNorm_sourceCompression_comp_strictHighComplement_le
      e tau htau
  have hsplit : L.comp Q =
      (L - sourceShiftedLegendreL2HilbertEuclideanCompressionAmbient e M).comp Q +
        (sourceShiftedLegendreL2HilbertEuclideanCompressionAmbient e M).comp Q := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [ContinuousLinearMap.comp_apply, sub_apply, add_apply]
    abel
  calc
    euclideanBasisHilbertSchmidtNorm (L.comp Q) =
        euclideanBasisHilbertSchmidtNorm
          ((L - sourceShiftedLegendreL2HilbertEuclideanCompressionAmbient e M).comp Q +
            (sourceShiftedLegendreL2HilbertEuclideanCompressionAmbient e M).comp Q) := by
              rw [hsplit]
    _ ≤ euclideanBasisHilbertSchmidtNorm
          ((L - sourceShiftedLegendreL2HilbertEuclideanCompressionAmbient e M).comp Q) +
        euclideanBasisHilbertSchmidtNorm
          ((sourceShiftedLegendreL2HilbertEuclideanCompressionAmbient e M).comp Q) :=
      euclideanBasisHilbertSchmidtNorm_add_le _ _
    _ ≤ rho + tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) := by
      exact add_le_add htailProjected hcompression

end

end MMNNTrain
