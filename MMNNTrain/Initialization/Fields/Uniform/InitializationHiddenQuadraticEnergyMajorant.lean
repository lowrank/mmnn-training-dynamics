import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenQuadraticGeneralGaussianTail
import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenQuadraticRankCertificateCandidate
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
The coefficient-energy majorant for the literal hidden-kick quadratic
remainder.

For every one of the five quadratic score coordinates, write `C_j` for its
literal `n × n` coefficient matrix.  Cauchy--Schwarz followed by
`2ab ≤ a² + b²` gives

`|R_j ξ| ≤ (2n)⁻¹ (‖ξ‖² + ‖C_j ξ‖²)`.

Summing the five coordinate bounds dominates the Euclidean norm of the
remainder.  Consequently the exact positive-semidefinite matrix

`Q = (2n)⁻¹ (5 I + ∑_j C_jᵀ C_j)`

is a deterministic majorant.  We retain the literal `(√n)⁻² / 2`
normalization so the declarations are also total at zero width.  This is the
algebraic part of the quadratic-Gaussian tail route: no entrywise coefficient
envelope, amplitude box, or probability estimate occurs here.  The remaining
tail work is only the spectral diagonalization and its quantitative eigenvalue
calibration on the intended environment event.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The literal coefficient matrix of the `j`th degree-two hidden-kick score. -/
def sourceInitialHiddenKickQuadraticCoefficientMatrix
    {n r : ℕ} (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (e : NonAmplitudeEnvironment n r) (j : Fin 5) : Matrix (Fin n) (Fin n) ℝ :=
  fun k l ↦ initialHiddenKickScoreQuadraticCoefficient e (v j) (a j) k l

/-- The finite PSD matrix controlling the Euclidean norm of the exact
five-coordinate quadratic hidden-kick remainder. -/
def sourceInitialHiddenKickQuadraticEnergyMajorantMatrix
    {n r : ℕ} (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (e : NonAmplitudeEnvironment n r) : Matrix (Fin n) (Fin n) ℝ :=
  ((Real.sqrt (n : ℝ))⁻¹ ^ 2 / 2) •
    ((5 : ℝ) • 1 + ∑ j, (sourceInitialHiddenKickQuadraticCoefficientMatrix v a e j).transpose *
      sourceInitialHiddenKickQuadraticCoefficientMatrix v a e j)

/-- The literal coordinate formula is the coefficient-matrix quadratic form. -/
theorem sourceInitialHiddenKickQuadraticLiteralRemainder_apply_eq_quadraticForm
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (e : NonAmplitudeEnvironment n r) (xi : InitialAmplitudeEuclideanSpace n) (j : Fin 5) :
    sourceInitialHiddenKickQuadraticLiteralRemainder target v a e xi j =
      (Real.sqrt (n : ℝ))⁻¹ ^ 2 * inner ℝ xi
        ((sourceInitialHiddenKickQuadraticCoefficientMatrix v a e j).toEuclideanLin xi) := by
  rw [sourceInitialHiddenKickQuadraticLiteralRemainder_apply]
  rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply]
  simp only [WithLp.ofLp_toLp, star_trivial, dotProduct, Matrix.mulVec,
    sourceInitialHiddenKickQuadraticCoefficientMatrix]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- Matrix forms are additive in their matrix argument. -/
theorem sourceInitialHiddenQuadraticMatrixForm_add
    {n : ℕ} (Q Q' : Matrix (Fin n) (Fin n) ℝ) (xi : InitialAmplitudeEuclideanSpace n) :
    sourceInitialHiddenQuadraticMatrixForm (Q + Q') xi =
      sourceInitialHiddenQuadraticMatrixForm Q xi +
        sourceInitialHiddenQuadraticMatrixForm Q' xi := by
  simp [sourceInitialHiddenQuadraticMatrixForm, inner_add_right]

/-- Matrix forms are homogeneous in their matrix argument. -/
theorem sourceInitialHiddenQuadraticMatrixForm_smul
    {n : ℕ} (c : ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (xi : InitialAmplitudeEuclideanSpace n) :
    sourceInitialHiddenQuadraticMatrixForm (c • Q) xi =
      c * sourceInitialHiddenQuadraticMatrixForm Q xi := by
  simp [sourceInitialHiddenQuadraticMatrixForm, real_inner_smul_right]

/-- Matrix forms commute with finite sums of matrices. -/
theorem sourceInitialHiddenQuadraticMatrixForm_sum
    {n : ℕ} {ι : Type*} [Fintype ι] (Q : ι → Matrix (Fin n) (Fin n) ℝ)
    (xi : InitialAmplitudeEuclideanSpace n) :
    sourceInitialHiddenQuadraticMatrixForm (∑ i, Q i) xi =
      ∑ i, sourceInitialHiddenQuadraticMatrixForm (Q i) xi := by
  classical
  simp [sourceInitialHiddenQuadraticMatrixForm, inner_sum]

/-- The identity matrix form is the Euclidean squared norm. -/
theorem sourceInitialHiddenQuadraticMatrixForm_one
    {n : ℕ} (xi : InitialAmplitudeEuclideanSpace n) :
    sourceInitialHiddenQuadraticMatrixForm (1 : Matrix (Fin n) (Fin n) ℝ) xi = ‖xi‖ ^ 2 := by
  unfold sourceInitialHiddenQuadraticMatrixForm
  simpa only [Matrix.toLpLin_one, LinearMap.id_apply] using (real_inner_self_eq_norm_sq xi)

/-- The transpose-times-self matrix form is exactly the squared image norm. -/
theorem sourceInitialHiddenQuadraticMatrixForm_transpose_mul_eq_norm_sq
    {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (xi : InitialAmplitudeEuclideanSpace n) :
    sourceInitialHiddenQuadraticMatrixForm (C.transpose * C) xi =
      ‖C.toEuclideanLin xi‖ ^ 2 := by
  unfold sourceInitialHiddenQuadraticMatrixForm
  rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
  let A : InitialAmplitudeEuclideanSpace n →L[ℝ] InitialAmplitudeEuclideanSpace n :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)) C
  have hadj : A.adjoint =
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)) C.transpose := by
    apply ContinuousLinearMap.coe_injective
    rw [← ContinuousLinearMap.adjoint_toLinearMap]
    change LinearMap.adjoint (Matrix.toEuclideanLin C) = Matrix.toEuclideanLin C.transpose
    exact (Matrix.toEuclideanLin_conjTranspose_eq_adjoint C).symm
  have hmul : (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)) (C.transpose * C) =
      A.adjoint.comp A := by
    rw [hadj]
    apply ContinuousLinearMap.coe_injective
    ext x i
    change (Matrix.mulVec (C.transpose * C) x.ofLp) i =
      (Matrix.mulVec C.transpose (Matrix.mulVec C x.ofLp)) i
    simp only [Matrix.mulVec, Matrix.mul_apply]
    change (∑ k, (∑ l, C l i * C l k) * x.ofLp k) =
      ∑ k, C k i * (∑ l, C k l * x.ofLp l)
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro k _
    ring
  change inner ℝ xi
      (((Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)) (C.transpose * C)) xi) =
    ‖A xi‖ ^ 2
  rw [hmul]
  simpa using
    (ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_right A xi).symm

/-- The coefficient-energy majorant has the exact five-row energy form. -/
theorem sourceInitialHiddenKickQuadraticEnergyMajorantMatrixForm_eq
    {n r : ℕ} (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (e : NonAmplitudeEnvironment n r) (xi : InitialAmplitudeEuclideanSpace n) :
    sourceInitialHiddenQuadraticMatrixForm
      (sourceInitialHiddenKickQuadraticEnergyMajorantMatrix v a e) xi =
      (Real.sqrt (n : ℝ))⁻¹ ^ 2 / 2 *
        (5 * ‖xi‖ ^ 2 + ∑ j,
          ‖(sourceInitialHiddenKickQuadraticCoefficientMatrix v a e j).toEuclideanLin xi‖ ^ 2) := by
  unfold sourceInitialHiddenKickQuadraticEnergyMajorantMatrix
  rw [sourceInitialHiddenQuadraticMatrixForm_smul,
    sourceInitialHiddenQuadraticMatrixForm_add,
    sourceInitialHiddenQuadraticMatrixForm_smul,
    sourceInitialHiddenQuadraticMatrixForm_one,
    sourceInitialHiddenQuadraticMatrixForm_sum]
  simp_rw [sourceInitialHiddenQuadraticMatrixForm_transpose_mul_eq_norm_sq]

/-- The coefficient-energy matrix is positive semidefinite without any
coefficient envelope: it is a nonnegative scalar times `5 I + ∑ C_jᵀ C_j`. -/
theorem posSemidef_sourceInitialHiddenKickQuadraticEnergyMajorantMatrix
    {n r : ℕ} (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (e : NonAmplitudeEnvironment n r) :
    (sourceInitialHiddenKickQuadraticEnergyMajorantMatrix v a e).PosSemidef := by
  classical
  unfold sourceInitialHiddenKickQuadraticEnergyMajorantMatrix
  refine (Matrix.PosSemidef.add (Matrix.PosSemidef.one.smul (by norm_num))
    (Matrix.posSemidef_sum Finset.univ fun j _ ↦ ?_)).smul (by positivity)
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.posSemidef_conjTranspose_mul_self
      (sourceInitialHiddenKickQuadraticCoefficientMatrix v a e j))

/-- Cauchy--Schwarz and AM--GM control one literal quadratic coordinate by
the source energy and the energy of its literal coefficient matrix. -/
theorem abs_sourceInitialHiddenKickQuadraticLiteralRemainder_apply_le_coefficientEnergy
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (e : NonAmplitudeEnvironment n r) (xi : InitialAmplitudeEuclideanSpace n) (j : Fin 5) :
    |sourceInitialHiddenKickQuadraticLiteralRemainder target v a e xi j| ≤
      (Real.sqrt (n : ℝ))⁻¹ ^ 2 / 2 *
        (‖xi‖ ^ 2 +
          ‖(sourceInitialHiddenKickQuadraticCoefficientMatrix v a e j).toEuclideanLin xi‖ ^ 2) := by
  rw [sourceInitialHiddenKickQuadraticLiteralRemainder_apply_eq_quadraticForm]
  rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
  have hinner :
      |inner ℝ xi
          ((sourceInitialHiddenKickQuadraticCoefficientMatrix v a e j).toEuclideanLin xi)| ≤
        ‖xi‖ *
          ‖(sourceInitialHiddenKickQuadraticCoefficientMatrix v a e j).toEuclideanLin xi‖ := by
      simpa only [Real.norm_eq_abs] using
      (norm_inner_le_norm (𝕜 := ℝ) xi
        ((sourceInitialHiddenKickQuadraticCoefficientMatrix v a e j).toEuclideanLin xi))
  calc
    (Real.sqrt (n : ℝ))⁻¹ ^ 2 *
        |inner ℝ xi
          ((sourceInitialHiddenKickQuadraticCoefficientMatrix v a e j).toEuclideanLin xi)| ≤
        (Real.sqrt (n : ℝ))⁻¹ ^ 2 *
          (‖xi‖ *
            ‖(sourceInitialHiddenKickQuadraticCoefficientMatrix v a e j).toEuclideanLin xi‖) :=
      mul_le_mul_of_nonneg_left hinner (sq_nonneg _)
    _ = (Real.sqrt (n : ℝ))⁻¹ ^ 2 / 2 *
        (2 * (‖xi‖ *
          ‖(sourceInitialHiddenKickQuadraticCoefficientMatrix v a e j).toEuclideanLin xi‖)) := by
      ring
    _ ≤ (Real.sqrt (n : ℝ))⁻¹ ^ 2 / 2 *
        (‖xi‖ ^ 2 +
          ‖(sourceInitialHiddenKickQuadraticCoefficientMatrix v a e j).toEuclideanLin xi‖ ^ 2) := by
      apply mul_le_mul_of_nonneg_left
      · simpa [mul_assoc] using
          (two_mul_le_add_sq
            (‖xi‖) (‖(sourceInitialHiddenKickQuadraticCoefficientMatrix v a e j).toEuclideanLin xi‖))
      · positivity

/-- The exact Euclidean norm of the literal five-score quadratic remainder is
majorized by the coefficient-energy PSD matrix.  This discharges the
majorant premise in the spectral quadratic-Gaussian tail route. -/
theorem norm_sourceInitialHiddenKickQuadraticLiteralRemainder_le_energyMajorant
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (e : NonAmplitudeEnvironment n r) (xi : InitialAmplitudeEuclideanSpace n) :
    ‖sourceInitialHiddenKickQuadraticLiteralRemainder target v a e xi‖ ≤
      sourceInitialHiddenQuadraticMatrixForm
        (sourceInitialHiddenKickQuadraticEnergyMajorantMatrix v a e) xi := by
  let q : Fin 5 → ℝ := fun j ↦
    (Real.sqrt (n : ℝ))⁻¹ ^ 2 / 2 *
      (‖xi‖ ^ 2 +
        ‖(sourceInitialHiddenKickQuadraticCoefficientMatrix v a e j).toEuclideanLin xi‖ ^ 2)
  have hq_nonneg (j : Fin 5) : 0 ≤ q j := by
    unfold q
    exact mul_nonneg (div_nonneg (sq_nonneg _) (by norm_num))
      (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hcoordinate (j : Fin 5) :
      |sourceInitialHiddenKickQuadraticLiteralRemainder target v a e xi j| ≤ q j := by
    simpa only [q] using
      abs_sourceInitialHiddenKickQuadraticLiteralRemainder_apply_le_coefficientEnergy
        target v a e xi j
  have hnorm : ‖sourceInitialHiddenKickQuadraticLiteralRemainder target v a e xi‖ ≤ ∑ j, q j := by
    apply (sq_le_sq₀ (norm_nonneg _)
      (Finset.sum_nonneg fun j _ ↦ hq_nonneg j)).mp
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      ∑ j, (sourceInitialHiddenKickQuadraticLiteralRemainder target v a e xi j) ^ 2 =
          ∑ j, |sourceInitialHiddenKickQuadraticLiteralRemainder target v a e xi j| ^ 2 := by
        apply Finset.sum_congr rfl
        intro j _
        rw [sq_abs]
      _ ≤ ∑ j, (q j) ^ 2 := by
        apply Finset.sum_le_sum
        intro j _
        exact (sq_le_sq₀ (abs_nonneg _) (hq_nonneg j)).mpr (hcoordinate j)
      _ ≤ (∑ j, q j) ^ 2 :=
        by simpa using
          (Finset.sum_sq_le_sq_sum_of_nonneg
            (s := (Finset.univ : Finset (Fin 5))) (fun j _ ↦ hq_nonneg j))
  calc
    ‖sourceInitialHiddenKickQuadraticLiteralRemainder target v a e xi‖ ≤ ∑ j, q j := hnorm
    _ = sourceInitialHiddenQuadraticMatrixForm
        (sourceInitialHiddenKickQuadraticEnergyMajorantMatrix v a e) xi := by
      symm
      rw [sourceInitialHiddenKickQuadraticEnergyMajorantMatrixForm_eq]
      simp only [q]
      rw [mul_add, Finset.mul_sum]
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      ring

/-- The trace of one transpose-times-self coefficient matrix is its literal
coefficient-square energy. -/
theorem sourceInitialHiddenKickQuadraticCoefficientMatrix_transpose_mul_trace_eq_sum_sq
    {n r : ℕ} (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (e : NonAmplitudeEnvironment n r) (j : Fin 5) :
    ((sourceInitialHiddenKickQuadraticCoefficientMatrix v a e j).transpose *
      sourceInitialHiddenKickQuadraticCoefficientMatrix v a e j).trace =
      ∑ k, ∑ l, (sourceInitialHiddenKickQuadraticCoefficientMatrix v a e j l k) ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- The majorant trace is exactly its five identity slack directions plus the
literal sum of coefficient squares.  Thus a low trace is a concrete finite
coefficient-energy estimate, not an abstract PSD-majorant hypothesis. -/
theorem sourceInitialHiddenKickQuadraticEnergyMajorantMatrix_trace_eq
    {n r : ℕ} (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (e : NonAmplitudeEnvironment n r) :
    (sourceInitialHiddenKickQuadraticEnergyMajorantMatrix v a e).trace =
      (Real.sqrt (n : ℝ))⁻¹ ^ 2 / 2 *
        (5 * (n : ℝ) + ∑ j, ∑ k, ∑ l,
          (sourceInitialHiddenKickQuadraticCoefficientMatrix v a e j l k) ^ 2) := by
  classical
  unfold sourceInitialHiddenKickQuadraticEnergyMajorantMatrix
  rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one,
    Matrix.trace_sum]
  simp only [smul_eq_mul, Fintype.card_fin]
  simp_rw [sourceInitialHiddenKickQuadraticCoefficientMatrix_transpose_mul_trace_eq_sum_sq]

/-- The spectral tail for the literal quadratic remainder with its concrete
coefficient-energy majorant.  Unlike the generic route, this theorem has no
separate PSD-majorant or remainder-majorization premise; only the spectral
diagonalization and Chernoff-domain calibration remain. -/
theorem measureReal_literalQuadraticRemainder_ge_chernoff_of_energyMajorant
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (e : NonAmplitudeEnvironment n r)
    (spectral : HasSourceInitialHiddenQuadraticSpectralDiagonalization n r
      (sourceInitialHiddenKickQuadraticEnergyMajorantMatrix v a e))
    (threshold c : ℝ) (hn : n ≠ 0) (hc : 0 ≤ c)
    (hcv : ∀ k, c * spectral.eigenvalue k * (1 / 3 : ℝ) < 1) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      {z | threshold ≤ ‖sourceInitialHiddenKickQuadraticLiteralRemainder target v a e
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖} ≤
      Real.exp (-(c * threshold / 2)) *
        ∏ k, (Real.sqrt (1 - c * spectral.eigenvalue k * (1 / 3 : ℝ)))⁻¹ := by
  exact measureReal_literalQuadraticRemainder_ge_chernoff_of_spectralMajorant
    target v a e (sourceInitialHiddenKickQuadraticEnergyMajorantMatrix v a e)
    spectral threshold c hn hc
    (norm_sourceInitialHiddenKickQuadraticLiteralRemainder_le_energyMajorant target v a e)
    hcv

end

end MMNNTrain
