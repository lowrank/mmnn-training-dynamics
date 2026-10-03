import MMNNTrain.Scaffold.LinearAlgebra.FiniteMatrixGramProjector
import MMNNTrain.Model.Operators.FiniteSourceRidgeQuadraticSpectral
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
Measurability of finite-source ridge energies.

For a measurable finite-source field, the covariance-resolvent energy on its
range is a finite Gram-ridge quadratic form.  The total matrix inverse is Borel
even away from the positive-ridge stratum; positivity is used separately to
identify that formula with the genuine Gram resolvent.  This avoids asking for
measurability of inversion on an ambient infinite-dimensional Hilbert space.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The Euclidean matrix of the source Gram shift. -/
noncomputable def finiteRankGramShiftMatrix
    {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : InitialAmplitudeEuclideanSpace n →L[ℝ] H) (mu : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm (finiteRankGramShift T mu)

/-- A source Gram-shift matrix entry is an inner product of two source columns,
plus the constant ridge contribution. -/
theorem finiteRankGramShiftMatrix_entry
    {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : InitialAmplitudeEuclideanSpace n →L[ℝ] H) (mu : ℝ) (i j : Fin n) :
    finiteRankGramShiftMatrix T mu i j =
      inner ℝ (T (EuclideanSpace.basisFun (Fin n) ℝ i))
        (T (EuclideanSpace.basisFun (Fin n) ℝ j)) +
        mu * inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ i)
          (EuclideanSpace.basisFun (Fin n) ℝ j) := by
  let B := finiteRankGramShiftMatrix T mu
  have hcoordinate :
      inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ i)
        ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) B)
          (EuclideanSpace.basisFun (Fin n) ℝ j)) = B i j := by
    rw [Matrix.inner_toEuclideanCLM]
    simp [dotProduct, Matrix.mulVec]
  calc
    finiteRankGramShiftMatrix T mu i j = B i j := rfl
    _ = inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ i)
        ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) B)
          (EuclideanSpace.basisFun (Fin n) ℝ j)) := hcoordinate.symm
    _ = inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ i)
        (finiteRankGramShift T mu (EuclideanSpace.basisFun (Fin n) ℝ j)) := by
      simp only [B, finiteRankGramShiftMatrix,
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).apply_symm_apply]
    _ = inner ℝ (T (EuclideanSpace.basisFun (Fin n) ℝ i))
        (T (EuclideanSpace.basisFun (Fin n) ℝ j)) +
        mu * inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ i)
          (EuclideanSpace.basisFun (Fin n) ℝ j) := by
      simp only [finiteRankGramShift, ContinuousLinearMap.comp_apply, add_apply, smul_apply,
        ContinuousLinearMap.id_apply, inner_add_right, real_inner_smul_right]
      rw [← ContinuousLinearMap.adjoint_inner_right]

/-- Coordinatewise measurability of a finite source field makes its Gram-ridge
matrix measurable. -/
theorem measurable_finiteRankGramShiftMatrix
    {X : Type*} [MeasurableSpace X] {n : ℕ} {H : Type*} [MeasurableSpace H]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [BorelSpace H] [SecondCountableTopology H]
    (T : X → InitialAmplitudeEuclideanSpace n →L[ℝ] H) (mu : ℝ)
    (hcolumn : ∀ k : Fin n, Measurable fun x ↦
      T x (EuclideanSpace.basisFun (Fin n) ℝ k)) :
    Measurable fun x ↦ finiteRankGramShiftMatrix (T x) mu := by
  refine measurable_pi_lambda _ ?_
  intro i
  refine measurable_pi_lambda _ ?_
  intro j
  have hinner : Measurable (fun x ↦ inner ℝ
      (T x (EuclideanSpace.basisFun (Fin n) ℝ i))
      (T x (EuclideanSpace.basisFun (Fin n) ℝ j))) := by
    exact (hcolumn i).inner (hcolumn j)
  change @Measurable X ℝ _ Real.measurableSpace _ at hinner
  have hmu : Measurable (fun _ : X => mu) := measurable_const
  have hbasis : Measurable (fun _ : X => inner ℝ
      (EuclideanSpace.basisFun (Fin n) ℝ i)
      (EuclideanSpace.basisFun (Fin n) ℝ j)) := measurable_const
  have htarget : Measurable (fun c =>
      inner ℝ (T c (EuclideanSpace.basisFun (Fin n) ℝ i))
        (T c (EuclideanSpace.basisFun (Fin n) ℝ j)) +
      mu * inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ i)
        (EuclideanSpace.basisFun (Fin n) ℝ j)) := by
    convert hinner.add (hmu.mul hbasis) using 1
    funext x
    rfl
  simpa only [finiteRankGramShiftMatrix_entry] using htarget

/-- A positive finite Gram ridge has a nonsingular coordinate matrix. -/
theorem isUnit_det_finiteRankGramShiftMatrix
    {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : InitialAmplitudeEuclideanSpace n →L[ℝ] H) {mu : ℝ} (hmu : 0 < mu) :
    IsUnit (finiteRankGramShiftMatrix T mu).det := by
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  exact (finiteRankGramShift_isUnit T hmu).map
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm.toMonoidHom

/-- The intrinsic finite-source Gram resolvent is represented by the ordinary
inverse of its Euclidean Gram-shift matrix. -/
theorem finiteRankGramResolvent_eq_toEuclideanCLM_inv
    {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : InitialAmplitudeEuclideanSpace n →L[ℝ] H) {mu : ℝ} (hmu : 0 < mu)
    (u : InitialAmplitudeEuclideanSpace n) :
    finiteRankGramResolvent T mu hmu u =
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        (finiteRankGramShiftMatrix T mu)⁻¹) u := by
  let B := finiteRankGramShiftMatrix T mu
  let v := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) B⁻¹) u
  have hdet : IsUnit B.det := by
    simpa only [B] using isUnit_det_finiteRankGramShiftMatrix T hmu
  have hsolve : finiteRankGramShift T mu v = u := by
    change finiteRankGramShift T mu
      ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) B⁻¹) u) = u
    rw [← show (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) B) =
        finiteRankGramShift T mu by
      simp only [B, finiteRankGramShiftMatrix,
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).apply_symm_apply]]
    change ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) B) *
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) B⁻¹)) u = u
    rw [← map_mul, Matrix.mul_nonsing_inv B hdet, map_one]
    rfl
  calc
    finiteRankGramResolvent T mu hmu u =
        finiteRankGramResolvent T mu hmu (finiteRankGramShift T mu v) := by rw [hsolve]
    _ = v := by
      unfold finiteRankGramResolvent
      have hinverse := congrArg (fun A :
          InitialAmplitudeEuclideanSpace n →L[ℝ] InitialAmplitudeEuclideanSpace n ↦ A v)
        (finiteRankGramShift_isUnit T hmu).val_inv_mul
      simpa only [← Units.inv_eq_val_inv, mul_apply_eq_comp, one_apply_eq_self] using hinverse
    _ = (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
      (finiteRankGramShiftMatrix T mu)⁻¹) u := rfl

/-- The finite matrix formula for the source Gram-ridge quadratic energy. -/
noncomputable def finiteRankGramRidgeEnergyMatrixForm
    {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : InitialAmplitudeEuclideanSpace n →L[ℝ] H) (mu : ℝ)
    (u : InitialAmplitudeEuclideanSpace n) : ℝ :=
  inner ℝ ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
    (finiteRankGramShiftMatrix T mu)⁻¹) u)
      ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        (finiteRankGramShiftMatrix T mu)) u) -
    mu * inner ℝ ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
      (finiteRankGramShiftMatrix T mu)⁻¹) u) u

/-- On the range of a finite source field, covariance ridge energy is exactly
the measurable Euclidean Gram-ridge quadratic form. -/
theorem finiteRankCovarianceResolvent_quadratic_eq_finiteRankGramRidgeEnergyMatrixForm
    {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : InitialAmplitudeEuclideanSpace n →L[ℝ] H) {mu : ℝ} (hmu : 0 < mu)
    (u : InitialAmplitudeEuclideanSpace n) :
    inner ℝ (finiteRankCovarianceResolvent T mu hmu (T u)) (T u) =
      finiteRankGramRidgeEnergyMatrixForm T mu u := by
  rw [finiteRankCovarianceResolvent_quadratic_range_eq_sourceGram,
    finiteRankGramResolvent_eq_toEuclideanCLM_inv]
  unfold finiteRankGramRidgeEnergyMatrixForm
  have hshift : finiteRankGramShift T mu u =
      ContinuousLinearMap.adjoint T (T u) + mu • u := by
    rfl
  have hmatrix :
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        (finiteRankGramShiftMatrix T mu)) = finiteRankGramShift T mu := by
    simp only [finiteRankGramShiftMatrix,
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).apply_symm_apply]
  rw [hmatrix, hshift]
  simp only [inner_add_right, real_inner_smul_right]
  ring

private theorem measurable_uncurry_matrix_action
    {X : Type*} [MeasurableSpace X] {n : ℕ}
    (A : X → Matrix (Fin n) (Fin n) ℝ) (hA : Measurable A) :
    Measurable fun xu : X × InitialAmplitudeEuclideanSpace n ↦
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (A xu.1)) xu.2 := by
  have hcoord : Measurable fun xu : X × InitialAmplitudeEuclideanSpace n ↦
      Matrix.mulVec (A xu.1) (WithLp.ofLp xu.2) := by
    refine measurable_pi_lambda _ fun i ↦ ?_
    change Measurable fun xu : X × InitialAmplitudeEuclideanSpace n ↦
      ∑ j, (A xu.1) i j * (WithLp.ofLp xu.2) j
    apply Finset.measurable_sum
    intro j hj
    have hof : Measurable (fun xu : X × InitialAmplitudeEuclideanSpace n ↦
        (WithLp.ofLp xu.2) j) :=
      (measurable_pi_apply j).comp
        ((WithLp.measurable_ofLp 2 (Fin n → ℝ)).comp measurable_snd)
    have hentry : Measurable (fun xu : X × InitialAmplitudeEuclideanSpace n ↦
        (A xu.1) i j) :=
      (hA.eval_matrix (i := i) (j := j)).comp measurable_fst
    convert hentry.mul hof using 1
    funext xu
    rfl
  have htoLp : Measurable fun xu : X × InitialAmplitudeEuclideanSpace n ↦
      WithLp.toLp 2 (Matrix.mulVec (A xu.1) (WithLp.ofLp xu.2)) :=
    (WithLp.measurable_toLp 2 (Fin n → ℝ)).comp hcoord
  convert htoLp using 1
  funext xu
  rw [Matrix.toEuclideanCLM_toLp]

set_option maxHeartbeats 800000 in
private theorem measurable_uncurry_matrixRidgeEnergy
    {X : Type*} [MeasurableSpace X] {n : ℕ}
    (A : X → Matrix (Fin n) (Fin n) ℝ) (mu : ℝ) (hA : Measurable A) :
    Measurable fun xu : X × InitialAmplitudeEuclideanSpace n ↦
      inner ℝ ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        (A xu.1)⁻¹) xu.2)
        ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (A xu.1)) xu.2) -
      mu * inner ℝ ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        (A xu.1)⁻¹) xu.2) xu.2 := by
  have hinverse : Measurable fun x ↦ (A x)⁻¹ := measurable_matrix_inv.comp hA
  have haction : Measurable fun xu : X × InitialAmplitudeEuclideanSpace n ↦
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        (A xu.1)⁻¹) xu.2 :=
    measurable_uncurry_matrix_action (fun x ↦ (A x)⁻¹) hinverse
  have hgram : Measurable fun xu : X × InitialAmplitudeEuclideanSpace n ↦
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        (A xu.1)) xu.2 :=
    measurable_uncurry_matrix_action A hA
  have hfirst : Measurable fun xu : X × InitialAmplitudeEuclideanSpace n ↦
      inner ℝ ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        (A xu.1)⁻¹) xu.2)
        ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
          (A xu.1)) xu.2) :=
    haction.inner hgram
  have hsecond : Measurable fun xu : X × InitialAmplitudeEuclideanSpace n ↦
      inner ℝ ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        (A xu.1)⁻¹) xu.2) xu.2 :=
    haction.inner measurable_snd
  convert hfirst.sub
      ((measurable_const : Measurable fun _ : X × InitialAmplitudeEuclideanSpace n => mu).mul
        hsecond) using 1
  funext xu
  rfl

/-- The finite Gram-ridge energy is jointly measurable in a measurable source
field and its Euclidean input. -/
theorem measurable_uncurry_finiteRankGramRidgeEnergyMatrixForm
    {X : Type*} [MeasurableSpace X] {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : X → InitialAmplitudeEuclideanSpace n →L[ℝ] H) (mu : ℝ)
    (hmatrix : Measurable fun x ↦ finiteRankGramShiftMatrix (T x) mu) :
    Measurable fun xu : X × InitialAmplitudeEuclideanSpace n ↦
      finiteRankGramRidgeEnergyMatrixForm (T xu.1) mu xu.2 := by
  simpa only [finiteRankGramRidgeEnergyMatrixForm] using
    measurable_uncurry_matrixRidgeEnergy
      (fun x ↦ finiteRankGramShiftMatrix (T x) mu) mu hmatrix

/-- The covariance-resolvent energy of a measurable finite source field is
jointly measurable on its exposed parameter and source-input pair. -/
theorem measurable_uncurry_finiteRankCovarianceResolvent_rangeEnergy
    {X : Type*} [MeasurableSpace X] {n : ℕ} {H : Type*} [MeasurableSpace H]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [BorelSpace H] [SecondCountableTopology H]
    (T : X → InitialAmplitudeEuclideanSpace n →L[ℝ] H) {mu : ℝ} (hmu : 0 < mu)
    (hcolumn : ∀ k : Fin n, Measurable fun x ↦
      T x (EuclideanSpace.basisFun (Fin n) ℝ k)) :
    Measurable fun xu : X × InitialAmplitudeEuclideanSpace n ↦
      inner ℝ (finiteRankCovarianceResolvent (T xu.1) mu hmu (T xu.1 xu.2))
        (T xu.1 xu.2) := by
  have hgramMatrix := measurable_finiteRankGramShiftMatrix T mu hcolumn
  have hmatrix := measurable_uncurry_finiteRankGramRidgeEnergyMatrixForm T mu hgramMatrix
  let E : X × InitialAmplitudeEuclideanSpace n → ℝ := fun xu ↦
    inner ℝ (finiteRankCovarianceResolvent (T xu.1) mu hmu (T xu.1 xu.2))
      (T xu.1 xu.2)
  have hE : E = fun xu ↦ finiteRankGramRidgeEnergyMatrixForm (T xu.1) mu xu.2 := by
    funext xu
    exact finiteRankCovarianceResolvent_quadratic_eq_finiteRankGramRidgeEnergyMatrixForm
      (T xu.1) hmu xu.2
  rw [show (fun xu : X × InitialAmplitudeEuclideanSpace n ↦
      inner ℝ (finiteRankCovarianceResolvent (T xu.1) mu hmu (T xu.1 xu.2))
        (T xu.1 xu.2)) = E by rfl, hE]
  exact hmatrix

end

end MMNNTrain
