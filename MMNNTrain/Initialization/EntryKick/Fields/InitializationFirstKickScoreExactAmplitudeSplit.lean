import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightEnvironmentHiddenTaylorNormalResponse

/-!
Exact tangential--normal algebra for the outer-weight carrier that will enter
the frozen first-kick surrogate.  The already formalized first-kick score is
linear plus quadratic in the output-amplitude block; this file instead records
the distinct, exact decomposition of a finite outer-matrix response.  It makes
no claim that the nonlinear score itself is a Gaussian response.
-/

namespace MMNNTrain

noncomputable section

/-- Complementary matrix actions reconstruct every outer-weight matrix exactly. -/
theorem outerWeightMatrixParametricMatrixPairFunctional_fst_add_snd_eq
    {E : Type*} [MeasurableSpace E] (n r : ℕ) (P Q : E → Matrix (Fin r) (Fin r) ℝ)
    (hPQ : ∀ e, P e + Q e = 1) (ew : E × (Fin n → Fin r → ℝ)) :
    (outerWeightMatrixParametricMatrixPairFunctional n r P Q ew).fst +
        (outerWeightMatrixParametricMatrixPairFunctional n r P Q ew).snd = ew.2 := by
  funext k i
  change (P ew.1).mulVec (ew.2 k) i + (Q ew.1).mulVec (ew.2 k) i = ew.2 k i
  calc
    (P ew.1).mulVec (ew.2 k) i + (Q ew.1).mulVec (ew.2 k) i =
        ((P ew.1 + Q ew.1).mulVec (ew.2 k)) i :=
      congrFun (Matrix.add_mulVec (P ew.1) (Q ew.1) (ew.2 k)).symm i
    _ = ew.2 k i := by rw [hPQ ew.1, Matrix.one_mulVec]

/-- The hidden-Taylor tangential and normal matrices reconstruct the literal
initialized outer-weight matrix. -/
theorem initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPair_fst_add_snd_eq
    (n r M : ℕ) (z : InitializationCoordinate n r → ℝ) :
    (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
        n r M z).fst +
        (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M z).snd =
      initializationOuterWeightMatrix n r z := by
  apply outerWeightMatrixParametricMatrixPairFunctional_fst_add_snd_eq
  intro e
  rw [outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix]
  rw [← add_sub_assoc, add_sub_cancel_left]

/-- Every finite response of the actual outer-weight matrix is the exact sum
of its hidden-Taylor tangential response and its normal response.  The latter
is the existing frozen Gaussian carrier once its coefficients are frozen. -/
theorem outerWeightMatrixNormalResponseAction_apply_hiddenTaylorProjectionPair_split
    (n r M q : ℕ) (d : Fin q → Fin n → ℝ) (u : Fin q → Fin r → ℝ)
    (z : InitializationCoordinate n r → ℝ) :
    outerWeightMatrixNormalResponseAction n r q d u (initializationOuterWeightMatrix n r z) =
      outerWeightMatrixNormalResponseAction n r q d u
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r M z).fst +
        outerWeightMatrixNormalResponseAction n r q d u
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r M z).snd := by
  rw [← initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPair_fst_add_snd_eq]
  exact (outerWeightMatrixNormalResponseAction n r q d u).map_add _ _

end

end MMNNTrain
