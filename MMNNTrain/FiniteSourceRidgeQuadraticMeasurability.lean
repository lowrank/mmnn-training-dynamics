import MMNNTrain.FiniteMatrixGramProjector
import MMNNTrain.FiniteSourceRidgeQuadraticSpectral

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
  Matrix.toEuclideanCLM.symm (finiteRankGramShift T mu)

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
        (Matrix.toEuclideanCLM B (EuclideanSpace.basisFun (Fin n) ℝ j)) = B i j := by
    rw [EuclideanSpace.basisFun_inner, Matrix.toLpLin_apply]
    simp [Matrix.mulVec]
  calc
    finiteRankGramShiftMatrix T mu i j = B i j := rfl
    _ = inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ i)
        (Matrix.toEuclideanCLM B (EuclideanSpace.basisFun (Fin n) ℝ j)) := hcoordinate.symm
    _ = inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ i)
        (finiteRankGramShift T mu (EuclideanSpace.basisFun (Fin n) ℝ j)) := by
      simp only [B, finiteRankGramShiftMatrix, Matrix.toEuclideanCLM.apply_symm_apply]
    _ = inner ℝ (T (EuclideanSpace.basisFun (Fin n) ℝ i))
        (T (EuclideanSpace.basisFun (Fin n) ℝ j)) +
        mu * inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ i)
          (EuclideanSpace.basisFun (Fin n) ℝ j) := by
      rw [finiteRankGramShift, ContinuousLinearMap.comp_apply, add_apply, smul_apply,
        ContinuousLinearMap.id_apply, inner_add_right, real_inner_smul_right,
        ← ContinuousLinearMap.adjoint_inner_right]

/-- Coordinatewise measurability of a finite source field makes its Gram-ridge
matrix measurable. -/
theorem measurable_finiteRankGramShiftMatrix
    {X : Type*} [MeasurableSpace X] {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : X → InitialAmplitudeEuclideanSpace n →L[ℝ] H) (mu : ℝ)
    (hcolumn : ∀ k : Fin n, Measurable fun x ↦
      T x (EuclideanSpace.basisFun (Fin n) ℝ k)) :
    Measurable fun x ↦ finiteRankGramShiftMatrix (T x) mu := by
  refine measurable_pi_lambda _ ?_
  intro i
  refine measurable_pi_lambda _ ?_
  intro j
  rw [finiteRankGramShiftMatrix_entry]
  exact (hcolumn i).inner (hcolumn j) |>.add measurable_const

/-- A positive finite Gram ridge has a nonsingular coordinate matrix. -/
theorem isUnit_det_finiteRankGramShiftMatrix
    {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : InitialAmplitudeEuclideanSpace n →L[ℝ] H) {mu : ℝ} (hmu : 0 < mu) :
    IsUnit (finiteRankGramShiftMatrix T mu).det := by
  apply Matrix.isUnit_iff_isUnit_det.mp
  exact (finiteRankGramShift_isUnit T hmu).map Matrix.toEuclideanCLM.symm.toMonoidHom

/-- The intrinsic finite-source Gram resolvent is represented by the ordinary
inverse of its Euclidean Gram-shift matrix. -/
theorem finiteRankGramResolvent_eq_toEuclideanCLM_inv
    {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : InitialAmplitudeEuclideanSpace n →L[ℝ] H) {mu : ℝ} (hmu : 0 < mu)
    (u : InitialAmplitudeEuclideanSpace n) :
    finiteRankGramResolvent T mu hmu u =
      Matrix.toEuclideanCLM (finiteRankGramShiftMatrix T mu)⁻¹ u := by
  let B := finiteRankGramShiftMatrix T mu
  let v := Matrix.toEuclideanCLM B⁻¹ u
  have hdet : IsUnit B.det := by
    simpa only [B] using isUnit_det_finiteRankGramShiftMatrix T hmu
  have hsolve : finiteRankGramShift T mu v = u := by
    change finiteRankGramShift T mu (Matrix.toEuclideanCLM B⁻¹ u) = u
    rw [← show Matrix.toEuclideanCLM B = finiteRankGramShift T mu by
      simp only [B, finiteRankGramShiftMatrix, Matrix.toEuclideanCLM.apply_symm_apply]]
    change (Matrix.toEuclideanCLM B * Matrix.toEuclideanCLM B⁻¹) u = u
    rw [← map_mul, Matrix.mul_nonsing_inv B hdet, map_one]
    rfl
  calc
    finiteRankGramResolvent T mu hmu u =
        finiteRankGramResolvent T mu hmu (finiteRankGramShift T mu v) := by rw [hsolve]
    _ = v := by
      unfold finiteRankGramResolvent
      have hinverse := congrArg (fun A :
          InitialAmplitudeEuclideanSpace n →L[ℝ] InitialAmplitudeEuclideanSpace n ↦ A v)
        (finiteRankGramShift_isUnit T hmu).unit.inv_val
      simpa only [← Units.inv_eq_val_inv, mul_apply_eq_comp, one_apply_eq_self] using hinverse
    _ = Matrix.toEuclideanCLM (finiteRankGramShiftMatrix T mu)⁻¹ u := rfl

/-- The finite matrix formula for the source Gram-ridge quadratic energy. -/
noncomputable def finiteRankGramRidgeEnergyMatrixForm
    {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : InitialAmplitudeEuclideanSpace n →L[ℝ] H) (mu : ℝ)
    (u : InitialAmplitudeEuclideanSpace n) : ℝ :=
  inner ℝ (Matrix.toEuclideanCLM (finiteRankGramShiftMatrix T mu)⁻¹ u) u

/-- On the range of a finite source field, covariance ridge energy is exactly
the measurable Euclidean Gram-ridge quadratic form. -/
theorem finiteRankCovarianceResolvent_quadratic_eq_finiteRankGramRidgeEnergyMatrixForm
    {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : InitialAmplitudeEuclideanSpace n →L[ℝ] H) {mu : ℝ} (hmu : 0 < mu)
    (u : InitialAmplitudeEuclideanSpace n) :
    inner ℝ (finiteRankCovarianceResolvent T mu hmu (T u)) (T u) =
      finiteRankGramRidgeEnergyMatrixForm T mu u := by
  unfold finiteRankGramRidgeEnergyMatrixForm
  rw [finiteRankCovarianceResolvent_quadratic_range_eq_sourceGram,
    finiteRankGramResolvent_eq_toEuclideanCLM_inv]

/-- The finite Gram-ridge energy is jointly measurable in a measurable source
field and its Euclidean input. -/
theorem measurable_uncurry_finiteRankGramRidgeEnergyMatrixForm
    {X : Type*} [MeasurableSpace X] {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : X → InitialAmplitudeEuclideanSpace n →L[ℝ] H) (mu : ℝ)
    (hcolumn : ∀ k : Fin n, Measurable fun x ↦
      T x (EuclideanSpace.basisFun (Fin n) ℝ k)) :
    Measurable fun xu : X × InitialAmplitudeEuclideanSpace n ↦
      finiteRankGramRidgeEnergyMatrixForm (T xu.1) mu xu.2 := by
  have hmatrix : Measurable fun x ↦ finiteRankGramShiftMatrix (T x) mu :=
    measurable_finiteRankGramShiftMatrix T mu hcolumn
  have hinverse : Measurable fun x ↦ (finiteRankGramShiftMatrix (T x) mu)⁻¹ :=
    measurable_matrix_inv.comp hmatrix
  have haction : Measurable fun xu : X × InitialAmplitudeEuclideanSpace n ↦
      Matrix.toEuclideanCLM (finiteRankGramShiftMatrix (T xu.1) mu)⁻¹ xu.2 :=
    Matrix.continuous_uncurry_toEuclideanCLM.measurable.comp
      ((hinverse.comp measurable_fst).prodMk measurable_snd)
  exact haction.inner measurable_snd

/-- The covariance-resolvent energy of a measurable finite source field is
jointly measurable on its exposed parameter and source-input pair. -/
theorem measurable_uncurry_finiteRankCovarianceResolvent_rangeEnergy
    {X : Type*} [MeasurableSpace X] {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : X → InitialAmplitudeEuclideanSpace n →L[ℝ] H) {mu : ℝ} (hmu : 0 < mu)
    (hcolumn : ∀ k : Fin n, Measurable fun x ↦
      T x (EuclideanSpace.basisFun (Fin n) ℝ k)) :
    Measurable fun xu : X × InitialAmplitudeEuclideanSpace n ↦
      inner ℝ (finiteRankCovarianceResolvent (T xu.1) mu hmu (T xu.1 xu.2))
        (T xu.1 xu.2) := by
  have hmatrix := measurable_uncurry_finiteRankGramRidgeEnergyMatrixForm T mu hcolumn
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
