import MMNNTrain.InitializationDirectTaylorH10StrictComplementHilbertSchmidt
import MMNNTrain.InitializationDirectTaylorH10Operator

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
