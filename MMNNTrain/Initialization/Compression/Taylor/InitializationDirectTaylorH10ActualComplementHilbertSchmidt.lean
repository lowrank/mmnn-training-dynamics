import MMNNTrain.Initialization.Compression.Taylor.InitializationDirectTaylorH10StrictComplementHilbertSchmidt
import MMNNTrain.Initialization.Compression.Taylor.InitializationDirectTaylorH10Operator

/-!
The rank-effective `H^10` mass of the full direct-Taylor source complement.

The direct polynomial part is small on the native strict complement by the
spectral cutoff.  The analytic Taylor remainder is controlled by its existing
Hilbert--Schmidt column norm and the complement is an orthogonal contraction.
Putting those two facts in one common Hilbert space yields the deterministic
operator estimate consumed by a conditional Gaussian tail argument.
-/

namespace MMNNTrain

noncomputable section

/-- The direct polynomial `H^10` source operator with the Euclidean amplitude
domain and the ambient jet-field codomain. -/
noncomputable def sourceInitialAmplitudeDirectTaylorH10JetEuclideanContinuousLinearMap
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    InitialAmplitudeEuclideanSpace n →L[ℝ] InitialAmplitudeH10JetHilbertField r :=
  (directTaylorH10HilbertSubspace r M).subtypeL.comp
    (sourceInitialAmplitudeDirectTaylorH10JetEuclideanCompression e M).toContinuousLinearMap

set_option maxHeartbeats 1000000 in
/-- The full-Hilbert-space strict-high operator is controlled by its
old/new cross operator with the compressed initialized field. -/
theorem opNorm_comp_sourceDirectTaylorH10StrictHighProjection_le
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) {tau : ℝ}
    (htau : 0 < tau) {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F]
    (T : InitialAmplitudeEuclideanSpace n →L[ℝ] F) :
    ‖T.comp (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        (sourceDirectTaylorH10StrictHighProjectionMatrix e M tau))‖ ≤
      tau⁻¹ * ‖T.comp
        (sourceInitialAmplitudeDirectTaylorH10JetEuclideanContinuousLinearMap e M).adjoint‖ := by
  let K : Submodule ℝ (InitialAmplitudeEuclideanSpace n) := LinearMap.range
    (sourceDirectTaylorH10GramPositiveCutoff e M (tau ^ 2)).toEuclideanLin
  let _ : CompleteSpace K := FiniteDimensional.complete ℝ K
  let P : InitialAmplitudeEuclideanSpace n →L[ℝ] InitialAmplitudeEuclideanSpace n :=
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
      (sourceDirectTaylorH10StrictHighProjectionMatrix e M tau)
  let S := sourceInitialAmplitudeDirectTaylorH10JetEuclideanContinuousLinearMap e M
  have hPlinear :
      (sourceDirectTaylorH10StrictHighProjectionMatrix e M tau).toEuclideanLin =
        K.starProjection.toLinearMap := by
    simpa only [K] using
      (sourceDirectTaylorH10StrictHighProjectionMatrix_toEuclideanLin_eq e M tau)
  have hP : P = K.starProjection := by
    apply ContinuousLinearMap.ext
    intro x
    exact congrArg (fun f : Module.End ℝ (InitialAmplitudeEuclideanSpace n) ↦ f x) hPlinear
  have hPadjoint : P.adjoint = P := by
    rw [hP]
    exact LinearMap.IsSymmetric.clm_adjoint_eq K.starProjection_isSymmetric
  have hhigh (x : InitialAmplitudeEuclideanSpace n) :
      tau * ‖P x‖ ≤ ‖S x‖ := by
    have hlower : tau ^ 2 * ‖P x‖ ^ 2 ≤ ‖S (P x)‖ ^ 2 := by
      change tau ^ 2 *
          ‖(sourceDirectTaylorH10StrictHighProjectionMatrix e M tau).toEuclideanLin x‖ ^ 2 ≤
        ‖(sourceInitialAmplitudeDirectTaylorH10JetEuclideanCompression e M
          ((sourceDirectTaylorH10StrictHighProjectionMatrix e M tau).toEuclideanLin x) :
            InitialAmplitudeH10JetHilbertField r)‖ ^ 2
      rw [Submodule.norm_coe]
      exact sq_norm_sourceDirectTaylorH10Compression_strictHighProjection_lower e M tau x
    have hcontract : ‖S (P x)‖ ≤ ‖S x‖ := by
      change ‖(sourceInitialAmplitudeDirectTaylorH10JetEuclideanCompression e M
          ((sourceDirectTaylorH10StrictHighProjectionMatrix e M tau).toEuclideanLin x) :
            InitialAmplitudeH10JetHilbertField r)‖ ≤
        ‖(sourceInitialAmplitudeDirectTaylorH10JetEuclideanCompression e M x :
            InitialAmplitudeH10JetHilbertField r)‖
      rw [Submodule.norm_coe, Submodule.norm_coe]
      exact norm_sourceDirectTaylorH10Compression_strictHighProjection_le e M tau x
    have hsquare : (tau * ‖P x‖) ^ 2 ≤ ‖S x‖ ^ 2 := by
      rw [mul_pow]
      calc
        tau ^ 2 * ‖P x‖ ^ 2 ≤ ‖S (P x)‖ ^ 2 := hlower
        _ ≤ ‖S x‖ ^ 2 := by
          nlinarith [hcontract, norm_nonneg (S (P x)), norm_nonneg (S x)]
    exact (sq_le_sq₀ (mul_nonneg htau.le (norm_nonneg _)) (norm_nonneg _)).mp hsquare
  have hAdjointBound :
      ‖(T.comp P).adjoint‖ ≤ tau⁻¹ * ‖S.comp T.adjoint‖ := by
    apply ContinuousLinearMap.opNorm_le_bound (T.comp P).adjoint
      (mul_nonneg (inv_nonneg.mpr htau.le) (norm_nonneg _))
    intro y
    rw [ContinuousLinearMap.adjoint_comp, hPadjoint]
    calc
      ‖P (T.adjoint y)‖ ≤ ‖S (T.adjoint y)‖ / tau := by
        apply (le_div_iff₀ htau).2
        simpa [mul_comm] using hhigh (T.adjoint y)
      _ = tau⁻¹ * ‖S.comp T.adjoint y‖ := by
        rw [ContinuousLinearMap.comp_apply, div_eq_mul_inv]
        ring
      _ ≤ tau⁻¹ * (‖S.comp T.adjoint‖ * ‖y‖) :=
        mul_le_mul_of_nonneg_left ((S.comp T.adjoint).le_opNorm y)
          (inv_nonneg.mpr htau.le)
      _ = (tau⁻¹ * ‖S.comp T.adjoint‖) * ‖y‖ := by ring
  have hcrossNorm : ‖S.comp T.adjoint‖ = ‖T.comp S.adjoint‖ := by
    calc
      ‖S.comp T.adjoint‖ = ‖(T.comp S.adjoint).adjoint‖ := by
        rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
      _ = ‖T.comp S.adjoint‖ := ContinuousLinearMap.adjoint.norm_map _
  calc
    ‖T.comp P‖ = ‖(T.comp P).adjoint‖ :=
      (ContinuousLinearMap.adjoint.norm_map _).symm
    _ ≤ tau⁻¹ * ‖S.comp T.adjoint‖ := hAdjointBound
    _ = tau⁻¹ * ‖T.comp S.adjoint‖ := by rw [hcrossNorm]

/-- The analytic direct-Taylor remainder operator with the Euclidean amplitude
domain and the common ambient `H^10` jet-field codomain. -/
noncomputable def sourceInitialAmplitudeDirectTaylorRemainderH10JetEuclideanContinuousLinearMap
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) (hM : 10 ≤ M) :
    InitialAmplitudeEuclideanSpace n →L[ℝ] InitialAmplitudeH10JetHilbertField r :=
  (sourceInitialAmplitudeDirectTaylorRemainderH10JetLinearMap e M hM).toContinuousLinearMap.comp
    (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap

/-- The full source `H^10` operator is, by construction, its direct Taylor
polynomial operator plus the literal Taylor remainder operator. -/
noncomputable def sourceInitialAmplitudeDirectTaylorFullH10JetEuclideanContinuousLinearMap
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) (hM : 10 ≤ M) :
    InitialAmplitudeEuclideanSpace n →L[ℝ] InitialAmplitudeH10JetHilbertField r :=
  sourceInitialAmplitudeDirectTaylorH10JetEuclideanContinuousLinearMap e M +
    sourceInitialAmplitudeDirectTaylorRemainderH10JetEuclideanContinuousLinearMap e M hM

/-- The Euclidean remainder map sends a standard coordinate vector to its
literal assembled remainder-jet column. -/
theorem sourceInitialAmplitudeDirectTaylorRemainderH10JetEuclideanContinuousLinearMap_basisFun
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) (hM : 10 ≤ M) (k : Fin n) :
    sourceInitialAmplitudeDirectTaylorRemainderH10JetEuclideanContinuousLinearMap e M hM
        (EuclideanSpace.basisFun (Fin n) ℝ k) =
      sourceInitialAmplitudeDirectTaylorRemainderH10JetFieldColumn e M hM k := by
  change sourceInitialAmplitudeDirectTaylorRemainderH10JetLinearMap e M hM
      ((EuclideanSpace.equiv (Fin n) ℝ) (EuclideanSpace.basisFun (Fin n) ℝ k)) = _
  have hcoordinate : (EuclideanSpace.equiv (Fin n) ℝ)
      (EuclideanSpace.basisFun (Fin n) ℝ k) = Pi.single k 1 := by
    rw [EuclideanSpace.basisFun_apply]
    rfl
  rw [hcoordinate, sourceInitialAmplitudeDirectTaylorRemainderH10JetLinearMap_apply]
  simp [Pi.single_apply]

/-- The coordinate Hilbert--Schmidt norm of the Euclidean remainder map is
exactly the already defined Taylor-remainder column norm. -/
theorem directTaylorH10Remainder_hs_eq
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) (hM : 10 ≤ M) :
    euclideanBasisHilbertSchmidtNorm
      (sourceInitialAmplitudeDirectTaylorRemainderH10JetEuclideanContinuousLinearMap e M hM) =
      sourceInitialAmplitudeDirectTaylorRemainderH10JetOperatorHSNorm e M hM := by
  have hsq : euclideanBasisHilbertSchmidtNorm
      (sourceInitialAmplitudeDirectTaylorRemainderH10JetEuclideanContinuousLinearMap e M hM) ^ 2 =
      sourceInitialAmplitudeDirectTaylorRemainderH10JetOperatorHSNorm e M hM ^ 2 := by
    rw [euclideanBasisHilbertSchmidtNorm_sq]
    unfold sourceInitialAmplitudeDirectTaylorRemainderH10JetOperatorHSNorm
    rw [Real.sq_sqrt (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)]
    apply Finset.sum_congr rfl
    intro k _
    rw [sourceInitialAmplitudeDirectTaylorRemainderH10JetEuclideanContinuousLinearMap_basisFun]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact h
  · have hleft : 0 ≤ euclideanBasisHilbertSchmidtNorm
        (sourceInitialAmplitudeDirectTaylorRemainderH10JetEuclideanContinuousLinearMap e M hM) := by
      unfold euclideanBasisHilbertSchmidtNorm
      exact norm_nonneg _
    have hright : 0 ≤ sourceInitialAmplitudeDirectTaylorRemainderH10JetOperatorHSNorm e M hM := by
      unfold sourceInitialAmplitudeDirectTaylorRemainderH10JetOperatorHSNorm
      exact Real.sqrt_nonneg _
    linarith

/-- The ambient direct polynomial map has the same rank-effective
strict-complement Hilbert--Schmidt bound as its finite-subspace version. -/
theorem euclideanBasisHilbertSchmidtNorm_sourceDirectTaylorH10Jet_comp_strictHighComplement_le
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (tau : ℝ) (htau : 0 ≤ tau) :
    euclideanBasisHilbertSchmidtNorm
      ((sourceInitialAmplitudeDirectTaylorH10JetEuclideanContinuousLinearMap e M).comp
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
          (sourceDirectTaylorH10StrictHighComplementMatrix e M tau))) ≤
      tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) := by
  unfold sourceInitialAmplitudeDirectTaylorH10JetEuclideanContinuousLinearMap
  rw [ContinuousLinearMap.comp_assoc, euclideanBasisHilbertSchmidtNorm_subtypeL_comp_eq]
  exact directTaylorH10Compression_strictComplement_hs_le e tau htau

/-- Orthogonal complementing cannot increase the Hilbert--Schmidt mass of
the analytic Taylor remainder. -/
theorem directTaylorH10Remainder_strictComplement_hs_le
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (tau : ℝ) (hM : 10 ≤ M) :
    euclideanBasisHilbertSchmidtNorm
      ((sourceInitialAmplitudeDirectTaylorRemainderH10JetEuclideanContinuousLinearMap e M hM).comp
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
          (sourceDirectTaylorH10StrictHighComplementMatrix e M tau))) ≤
      sourceInitialAmplitudeDirectTaylorRemainderH10JetOperatorHSNorm e M hM := by
  calc
    euclideanBasisHilbertSchmidtNorm
        ((sourceInitialAmplitudeDirectTaylorRemainderH10JetEuclideanContinuousLinearMap e M hM).comp
          (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
            (sourceDirectTaylorH10StrictHighComplementMatrix e M tau))) ≤
        euclideanBasisHilbertSchmidtNorm
          (sourceInitialAmplitudeDirectTaylorRemainderH10JetEuclideanContinuousLinearMap e M hM) :=
      euclideanBasisHilbertSchmidtNorm_comp_le_of_forall_norm_le _ _ (fun x ↦ by
        change ‖(sourceDirectTaylorH10StrictHighComplementMatrix e M tau).toEuclideanLin x‖ ≤
          ‖x‖
        exact norm_sourceDirectTaylorH10StrictHighComplement_apply_le e M tau x)
    _ = sourceInitialAmplitudeDirectTaylorRemainderH10JetOperatorHSNorm e M hM :=
      directTaylorH10Remainder_hs_eq e M hM

/-- The full direct-Taylor source on the native strict complement has the
rank-effective `H^10` Hilbert--Schmidt envelope needed for a fiberwise
Gaussian tail. -/
theorem directTaylorH10Full_strictComplement_hs_le
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (tau : ℝ) (hM : 10 ≤ M)
    (htau : 0 ≤ tau) :
    euclideanBasisHilbertSchmidtNorm
      ((sourceInitialAmplitudeDirectTaylorFullH10JetEuclideanContinuousLinearMap e M hM).comp
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
          (sourceDirectTaylorH10StrictHighComplementMatrix e M tau))) ≤
      tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) +
        sourceInitialAmplitudeDirectTaylorRemainderH10JetOperatorHSNorm e M hM := by
  let D := sourceInitialAmplitudeDirectTaylorH10JetEuclideanContinuousLinearMap e M
  let R := sourceInitialAmplitudeDirectTaylorRemainderH10JetEuclideanContinuousLinearMap e M hM
  let Q := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
    (sourceDirectTaylorH10StrictHighComplementMatrix e M tau)
  have hsplit : (D + R).comp Q = D.comp Q + R.comp Q := by
    ext x
    rfl
  change euclideanBasisHilbertSchmidtNorm ((D + R).comp Q) ≤ _
  rw [hsplit]
  exact (euclideanBasisHilbertSchmidtNorm_add_le _ _).trans
    (add_le_add
      (euclideanBasisHilbertSchmidtNorm_sourceDirectTaylorH10Jet_comp_strictHighComplement_le
        e tau htau)
      (directTaylorH10Remainder_strictComplement_hs_le e tau hM))

end

end MMNNTrain
