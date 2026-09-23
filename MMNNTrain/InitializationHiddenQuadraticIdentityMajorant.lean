import MMNNTrain.InitializationHiddenQuadraticSpectralRemainderCertificate
import MMNNTrain.InitializationHiddenQuadraticEnergyMajorant
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Matrix.PosDef

/-!
The scalar-identity quadratic majorant for the literal hidden-kick remainder.

An entrywise bound `K` on the five quadratic coefficient matrices gives a
single, environment-independent positive semidefinite majorant.  The two
finite Cauchy--Schwarz steps retain the global Euclidean energy of the
standardized amplitude:

`‖R ξ‖₂ ≤ √5 K (√n)⁻² n ‖ξ‖₂²`.

For positive width the normalization factor is one.  Thus the majorant is the
scalar identity `√5 K I`, not the much larger coordinatewise-amplitude-box
radius.  It is deliberately coarse in the five output directions, so it does
not replace a sharper chaos estimate when the manuscript-scale tail needs
one.  Its advantage is that it has a universal diagonalizer and hence plugs
directly into the existing spectral Gaussian-tail certificate.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real

noncomputable section

/-- The exact scalar obtained by applying Cauchy--Schwarz to the two source
amplitude indices and then to the five output coordinates.  Keeping
`(√n)⁻² n` makes the declaration valid also at zero width. -/
def sourceInitialHiddenKickQuadraticIdentityMajorantScalar (n : ℕ) (K : ℝ) : ℝ :=
  Real.sqrt (5 : ℝ) * K * (Real.sqrt (n : ℝ))⁻¹ ^ 2 * (n : ℝ)

/-- The fixed PSD matrix used as the global quadratic majorant. -/
def sourceInitialHiddenKickQuadraticIdentityMajorantMatrix (n : ℕ) (K : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  sourceInitialHiddenKickQuadraticIdentityMajorantScalar n K • 1

/-- Nonnegativity of the scalar identity coefficient under the supplied
entrywise coefficient envelope. -/
theorem sourceInitialHiddenKickQuadraticIdentityMajorantScalar_nonneg
    (n : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    0 ≤ sourceInitialHiddenKickQuadraticIdentityMajorantScalar n K := by
  unfold sourceInitialHiddenKickQuadraticIdentityMajorantScalar
  exact mul_nonneg
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hK) (sq_nonneg _)) (Nat.cast_nonneg n)

/-- The scalar-identity majorant is positive semidefinite. -/
theorem posSemidef_sourceInitialHiddenKickQuadraticIdentityMajorantMatrix
    (n : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    (sourceInitialHiddenKickQuadraticIdentityMajorantMatrix n K).PosSemidef := by
  unfold sourceInitialHiddenKickQuadraticIdentityMajorantMatrix
  exact Matrix.PosSemidef.one.smul
    (sourceInitialHiddenKickQuadraticIdentityMajorantScalar_nonneg n hK)

/-- Coordinate form of the scalar-identity majorant matrix. -/
theorem sourceInitialHiddenKickQuadraticIdentityMajorantMatrix_apply
    (n : ℕ) (K : ℝ) (k l : Fin n) :
    sourceInitialHiddenKickQuadraticIdentityMajorantMatrix n K k l =
      if k = l then sourceInitialHiddenKickQuadraticIdentityMajorantScalar n K else 0 := by
  classical
  by_cases hkl : k = l
  · subst l
    simp [sourceInitialHiddenKickQuadraticIdentityMajorantMatrix]
  · simp [sourceInitialHiddenKickQuadraticIdentityMajorantMatrix, hkl]

/-- The identity majorant has the expected scalar action.  This is the
trivial diagonal spectral data used below. -/
theorem sourceInitialHiddenKickQuadraticIdentityMajorantMatrix_mulVec
    (n : ℕ) (K : ℝ) (x : Fin n → ℝ) :
    (sourceInitialHiddenKickQuadraticIdentityMajorantMatrix n K).mulVec x =
      sourceInitialHiddenKickQuadraticIdentityMajorantScalar n K • x := by
  unfold sourceInitialHiddenKickQuadraticIdentityMajorantMatrix
  rw [Matrix.smul_mulVec, Matrix.one_mulVec]

/-- The matrix-form API used by the spectral tail is exactly the scalar times
the standardized-amplitude energy for this identity majorant. -/
theorem sourceInitialHiddenQuadraticMatrixForm_identityMajorant_eq
    (n : ℕ) (K : ℝ) (xi : InitialAmplitudeEuclideanSpace n) :
    sourceInitialHiddenQuadraticMatrixForm
      (sourceInitialHiddenKickQuadraticIdentityMajorantMatrix n K) xi =
      sourceInitialHiddenKickQuadraticIdentityMajorantScalar n K * ‖xi‖ ^ 2 := by
  unfold sourceInitialHiddenKickQuadraticIdentityMajorantMatrix
  rw [sourceInitialHiddenQuadraticMatrixForm_smul,
    sourceInitialHiddenQuadraticMatrixForm_one]

/-- In diagonal coordinates, the identity majorant is the sum of one common
eigenvalue times the coordinate squares. -/
theorem sourceInitialHiddenQuadraticMatrixForm_identityMajorant_eq_sum
    (n : ℕ) (K : ℝ) (xi : InitialAmplitudeEuclideanSpace n) :
    sourceInitialHiddenQuadraticMatrixForm
      (sourceInitialHiddenKickQuadraticIdentityMajorantMatrix n K) xi =
      ∑ k, sourceInitialHiddenKickQuadraticIdentityMajorantScalar n K * xi k ^ 2 := by
  rw [sourceInitialHiddenQuadraticMatrixForm_identityMajorant_eq,
    EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]

/-- The entrywise coefficient envelope gives one coordinate of the literal
quadratic remainder a global-energy bound. -/
theorem abs_sourceInitialHiddenKickQuadraticLiteralRemainder_apply_le_identityEnergy
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (e : NonAmplitudeEnvironment n r) (xi : InitialAmplitudeEuclideanSpace n)
    {K : ℝ} (hK : 0 ≤ K)
    (hcoeff : ∀ j k l,
      |initialHiddenKickScoreQuadraticCoefficient e (v j) (a j) k l| ≤ K)
    (j : Fin 5) :
    |sourceInitialHiddenKickQuadraticLiteralRemainder target v a e xi j| ≤
      K * (Real.sqrt (n : ℝ))⁻¹ ^ 2 * (n : ℝ) * ‖xi‖ ^ 2 := by
  let s : ℝ := (Real.sqrt (n : ℝ))⁻¹
  have hs : 0 ≤ s := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hCauchy : (∑ k, |xi k|) ^ 2 ≤ (n : ℝ) * ‖xi‖ ^ 2 := by
    calc
      (∑ k, |xi k|) ^ 2 ≤ (n : ℝ) * ∑ k, xi k ^ 2 := by
        simpa only [Finset.card_univ, Fintype.card_fin, sq_abs] using
          (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun k ↦ |xi k|))
      _ = (n : ℝ) * ‖xi‖ ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq]
  have hterm (k l : Fin n) :
      |(s * xi k) * (s * xi l) *
          initialHiddenKickScoreQuadraticCoefficient e (v j) (a j) k l| ≤
        |s * xi k| * |s * xi l| * K := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hcoeff j k l)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hdouble :
      (∑ k, ∑ l, |s * xi k| * |s * xi l| * K) =
        K * s ^ 2 * (∑ k, |xi k|) ^ 2 := by
    have habs (k : Fin n) : |s * xi k| = s * |xi k| := by
      rw [abs_mul, abs_of_nonneg hs]
    simp_rw [habs]
    calc
      (∑ k, ∑ l, (s * |xi k|) * (s * |xi l|) * K) =
          (∑ k, ∑ l, (s * |xi k|) * (s * |xi l|)) * K := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.sum_mul]
      _ = ((∑ k, s * |xi k|) * ∑ l, s * |xi l|) * K := by
        rw [Fintype.sum_mul_sum]
      _ = (s * ∑ k, |xi k|) * (s * ∑ l, |xi l|) * K := by
        have hsum : (∑ k : Fin n, s * |xi k|) = s * ∑ k, |xi k| := by
          rw [Finset.mul_sum]
        simp only [hsum]
      _ = K * s ^ 2 * (∑ k, |xi k|) ^ 2 := by ring
  rw [sourceInitialHiddenKickQuadraticLiteralRemainder_apply]
  calc
    |∑ k, ∑ l,
        ((Real.sqrt (n : ℝ))⁻¹ * xi k) * ((Real.sqrt (n : ℝ))⁻¹ * xi l) *
          initialHiddenKickScoreQuadraticCoefficient e (v j) (a j) k l| ≤
        ∑ k, |∑ l,
          ((Real.sqrt (n : ℝ))⁻¹ * xi k) * ((Real.sqrt (n : ℝ))⁻¹ * xi l) *
            initialHiddenKickScoreQuadraticCoefficient e (v j) (a j) k l| :=
      Finset.abs_sum_le_sum_abs _ Finset.univ
    _ ≤ ∑ k, ∑ l,
        |((Real.sqrt (n : ℝ))⁻¹ * xi k) * ((Real.sqrt (n : ℝ))⁻¹ * xi l) *
          initialHiddenKickScoreQuadraticCoefficient e (v j) (a j) k l| := by
      apply Finset.sum_le_sum
      intro k _
      exact Finset.abs_sum_le_sum_abs _ Finset.univ
    _ ≤ ∑ k, ∑ l, |s * xi k| * |s * xi l| * K := by
      apply Finset.sum_le_sum
      intro k _
      apply Finset.sum_le_sum
      intro l _
      simpa only [s] using hterm k l
    _ = K * s ^ 2 * (∑ k, |xi k|) ^ 2 := hdouble
    _ ≤ K * s ^ 2 * ((n : ℝ) * ‖xi‖ ^ 2) := by
      exact mul_le_mul_of_nonneg_left hCauchy (mul_nonneg hK (sq_nonneg s))
    _ = K * (Real.sqrt (n : ℝ))⁻¹ ^ 2 * (n : ℝ) * ‖xi‖ ^ 2 := by
      simp only [s]
      ring

/-- An entrywise coefficient envelope is therefore majorized by one fixed
PSD quadratic form in the entire standardized amplitude. -/
theorem norm_sourceInitialHiddenKickQuadraticLiteralRemainder_le_identityMajorant
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (e : NonAmplitudeEnvironment n r) (xi : InitialAmplitudeEuclideanSpace n)
    {K : ℝ} (hK : 0 ≤ K)
    (hcoeff : ∀ j k l,
      |initialHiddenKickScoreQuadraticCoefficient e (v j) (a j) k l| ≤ K) :
    ‖sourceInitialHiddenKickQuadraticLiteralRemainder target v a e xi‖ ≤
      sourceInitialHiddenQuadraticMatrixForm
        (sourceInitialHiddenKickQuadraticIdentityMajorantMatrix n K) xi := by
  let Q : ℝ := K * (Real.sqrt (n : ℝ))⁻¹ ^ 2 * (n : ℝ) * ‖xi‖ ^ 2
  have hQ : 0 ≤ Q := by
    exact mul_nonneg
      (mul_nonneg (mul_nonneg hK (sq_nonneg _)) (Nat.cast_nonneg n)) (sq_nonneg _)
  have hcoordinate (j : Fin 5) :
      |sourceInitialHiddenKickQuadraticLiteralRemainder target v a e xi j| ≤ Q := by
    simpa only [Q] using
      abs_sourceInitialHiddenKickQuadraticLiteralRemainder_apply_le_identityEnergy
        target v a e xi hK hcoeff j
  have hright : 0 ≤ Real.sqrt (5 : ℝ) * Q :=
    mul_nonneg (Real.sqrt_nonneg _) hQ
  have hnorm : ‖sourceInitialHiddenKickQuadraticLiteralRemainder target v a e xi‖ ≤
      Real.sqrt (5 : ℝ) * Q := by
    apply (sq_le_sq₀ (norm_nonneg _) hright).mp
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      ∑ j, (sourceInitialHiddenKickQuadraticLiteralRemainder target v a e xi j) ^ 2 ≤
          ∑ _j : Fin 5, Q ^ 2 := by
        apply Finset.sum_le_sum
        intro j _
        rw [← sq_abs]
        exact (sq_le_sq₀ (abs_nonneg _) hQ).mpr (hcoordinate j)
      _ = (Real.sqrt (5 : ℝ) * Q) ^ 2 := by
        simp only [Fin.sum_univ_five]
        conv_rhs =>
          rw [mul_pow, Real.sq_sqrt (by norm_num : 0 ≤ (5 : ℝ))]
        dsimp only [Q]
        ring
  calc
    ‖sourceInitialHiddenKickQuadraticLiteralRemainder target v a e xi‖ ≤
        Real.sqrt (5 : ℝ) * Q := hnorm
    _ = sourceInitialHiddenQuadraticMatrixForm
        (sourceInitialHiddenKickQuadraticIdentityMajorantMatrix n K) xi := by
      rw [sourceInitialHiddenQuadraticMatrixForm_identityMajorant_eq]
      dsimp only [Q]
      unfold sourceInitialHiddenKickQuadraticIdentityMajorantScalar
      ring

/-- At positive width, the normalization in the identity majorant cancels
exactly. -/
theorem sourceInitialHiddenKickQuadraticIdentityMajorantScalar_eq_sqrt_five_mul_of_ne_zero
    (n : ℕ) {K : ℝ} (hn : n ≠ 0) :
    sourceInitialHiddenKickQuadraticIdentityMajorantScalar n K = Real.sqrt (5 : ℝ) * K := by
  have hn_real : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hscale : (Real.sqrt (n : ℝ))⁻¹ ^ 2 * (n : ℝ) = 1 := by
    rw [inv_pow, Real.sq_sqrt hn_real.le, inv_mul_cancel₀ (ne_of_gt hn_real)]
  unfold sourceInitialHiddenKickQuadraticIdentityMajorantScalar
  calc
    Real.sqrt (5 : ℝ) * K * (Real.sqrt (n : ℝ))⁻¹ ^ 2 * (n : ℝ) =
        Real.sqrt (5 : ℝ) * K * ((Real.sqrt (n : ℝ))⁻¹ ^ 2 * (n : ℝ)) := by ring
    _ = Real.sqrt (5 : ℝ) * K := by rw [hscale, mul_one]

/-- The positive-width version has the advertised economical global-energy
constant `√5 K`. -/
theorem norm_sourceInitialHiddenKickQuadraticLiteralRemainder_le_sqrt_five_mul_energy
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (e : NonAmplitudeEnvironment n r) (xi : InitialAmplitudeEuclideanSpace n)
    {K : ℝ} (hn : n ≠ 0) (hK : 0 ≤ K)
    (hcoeff : ∀ j k l,
      |initialHiddenKickScoreQuadraticCoefficient e (v j) (a j) k l| ≤ K) :
    ‖sourceInitialHiddenKickQuadraticLiteralRemainder target v a e xi‖ ≤
      Real.sqrt (5 : ℝ) * K * ‖xi‖ ^ 2 := by
  calc
    ‖sourceInitialHiddenKickQuadraticLiteralRemainder target v a e xi‖ ≤
        sourceInitialHiddenQuadraticMatrixForm
          (sourceInitialHiddenKickQuadraticIdentityMajorantMatrix n K) xi :=
      norm_sourceInitialHiddenKickQuadraticLiteralRemainder_le_identityMajorant
        target v a e xi hK hcoeff
    _ = sourceInitialHiddenKickQuadraticIdentityMajorantScalar n K * ‖xi‖ ^ 2 :=
      sourceInitialHiddenQuadraticMatrixForm_identityMajorant_eq n K xi
    _ = Real.sqrt (5 : ℝ) * K * ‖xi‖ ^ 2 := by
      rw [sourceInitialHiddenKickQuadraticIdentityMajorantScalar_eq_sqrt_five_mul_of_ne_zero n hn]

/-- The scalar identity has a universal spectral diagonalization: the
diagonalizer is the identity, every eigenvalue is the majorant scalar, and
the required law invariance is literal equality of the standardized-amplitude
random variable. -/
noncomputable def sourceInitialHiddenKickQuadraticIdentityMajorantSpectralDiagonalization
    (n r : ℕ) (K : ℝ) (hK : 0 ≤ K) :
    HasSourceInitialHiddenQuadraticSpectralDiagonalization n r
      (sourceInitialHiddenKickQuadraticIdentityMajorantMatrix n K) where
  posSemidef := posSemidef_sourceInitialHiddenKickQuadraticIdentityMajorantMatrix n hK
  diagonalizer := LinearIsometryEquiv.refl ℝ (InitialAmplitudeEuclideanSpace n)
  eigenvalue := fun _ ↦ sourceInitialHiddenKickQuadraticIdentityMajorantScalar n K
  eigenvalue_nonneg := fun _ ↦
    sourceInitialHiddenKickQuadraticIdentityMajorantScalar_nonneg n hK
  diagonalizes := by
    intro xi
    simpa only [LinearIsometryEquiv.coe_refl, id_eq] using
      sourceInitialHiddenQuadraticMatrixForm_identityMajorant_eq_sum n K xi
  invariant := by
    refine ⟨?_, ?_⟩
    · simpa only [LinearIsometryEquiv.coe_refl, id_eq] using
        (initialization_standardizedOutputAmplitudeEuclideanVector_hasGaussianLaw n r).aemeasurable
    · simp only [LinearIsometryEquiv.coe_refl, id_eq]

/-- The scalar-identity majorant installs directly in the spectral remainder
certificate.  Consequently a uniform entrywise coefficient envelope, the
finite row-Gram determinant/trace inputs, and a Chernoff-domain choice are
the only premises left for this route. -/
noncomputable def
    hasSourceInitialHiddenKickQuadraticFiveCovarianceCertificateOn_of_identityMajorant
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (E : Set (NonAmplitudeEnvironment n r)) (sigma delta d T c K : ℝ)
    (hn : n ≠ 0) (hc : 0 ≤ c) (hK : 0 ≤ K)
    (htarget : Continuous target) (hv : ∀ j, Continuous (v j))
    (hcoeff : ∀ e ∈ E, ∀ j k l,
      |initialHiddenKickScoreQuadraticCoefficient e (v j) (a j) k l| ≤ K)
    (hcv : ∀ k : Fin n,
      c * sourceInitialHiddenKickQuadraticIdentityMajorantScalar n K * (1 / 3 : ℝ) < 1)
    (hdet : ∀ e ∈ E,
      d ≤ (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target v a e).det)
    (htrace : ∀ e ∈ E,
      (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target v a e).trace ≤ T)
    (hT : 0 < T) (hsigma : sigma ^ 2 ≤ (1 / 3 : ℝ) * (d / T ^ 4)) :
    HasSourceInitialHiddenKickQuadraticFiveCovarianceCertificateOn n r target v a E sigma delta
      (Real.exp (-(c * delta / 2)) *
        ∏ _k : Fin n,
          (Real.sqrt (1 - c *
            sourceInitialHiddenKickQuadraticIdentityMajorantScalar n K * (1 / 3 : ℝ)))⁻¹) := by
  simpa only [sourceInitialHiddenKickQuadraticIdentityMajorantSpectralDiagonalization] using
    hasSourceInitialHiddenKickQuadraticFiveCovarianceCertificateOn_of_spectralRemainder
      target v a E sigma delta d T c
      (sourceInitialHiddenKickQuadraticIdentityMajorantMatrix n K)
      (sourceInitialHiddenKickQuadraticIdentityMajorantSpectralDiagonalization n r K hK)
      hn hc htarget hv
      (fun e he xi ↦
        norm_sourceInitialHiddenKickQuadraticLiteralRemainder_le_identityMajorant
          target v a e xi hK (hcoeff e he))
      hcv hdet htrace hT hsigma

end

end MMNNTrain
