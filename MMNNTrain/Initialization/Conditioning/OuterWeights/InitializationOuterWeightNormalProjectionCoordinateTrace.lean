import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightEnvironmentHiddenTaylorSubspace
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightStarProjectionMatrix
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Data.Finset.Sort

/-!
Deterministic coordinate mass of the normal complement of the measurable
hidden-Taylor phase space.

The phase space has at most `M + 1` dimensions.  Its normal projector
therefore has a trace that is exactly the remaining dimension.  This is the
dimension-counting input for a later finite coordinate-chart construction; it
does not select coordinates as a function of the random environment.
-/

namespace MMNNTrain

open ContinuousLinearMap

noncomputable section

/-- The hidden-Taylor phase space is the range of an `(M + 1)`-column map, so
its dimension is at most `M + 1`. -/
theorem finrank_outerWeightMatrixEnvironmentHiddenTaylorSubspace_le
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) :
    Module.finrank ℝ (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e) ≤ M + 1 := by
  unfold outerWeightMatrixEnvironmentHiddenTaylorSubspace
  simpa only [finrank_euclideanSpace_fin] using
    (LinearMap.finrank_range_le
      (outerWeightMatrixEnvironmentHiddenTaylorMatrix n r M e).toEuclideanLin)

/-- The squared norm of one normal-projected Euclidean coordinate is the
corresponding diagonal trace contribution. -/
theorem norm_sq_outerWeightNormalProjection_basisFun_eq_inner
    (r : ℕ) (V : Submodule ℝ (OuterWeightRowEuclideanSpace r)) (i : Fin r) :
    ‖outerWeightNormalProjection r V (EuclideanSpace.basisFun (Fin r) ℝ i)‖ ^ 2 =
      inner ℝ ((Vᗮ).starProjection (EuclideanSpace.basisFun (Fin r) ℝ i))
        (EuclideanSpace.basisFun (Fin r) ℝ i) := by
  let _ : CompleteSpace (Vᗮ) := FiniteDimensional.complete ℝ (Vᗮ)
  change ‖(Vᗮ).orthogonalProjectionOnto (EuclideanSpace.basisFun (Fin r) ℝ i)‖ ^ 2 = _
  simpa only [RCLike.re_to_real] using
    (Submodule.re_inner_starProjection_eq_normSq (Vᗮ)
      (EuclideanSpace.basisFun (Fin r) ℝ i)).symm

/-- The coordinate mass of a normal projector is exactly the dimension of its
range.  The proof uses Mathlib's trace formula for an orthonormal basis and
the standard trace of an idempotent projection. -/
theorem sum_norm_sq_outerWeightNormalProjection_basisFun_eq_finrank_orthogonal
    (r : ℕ) (V : Submodule ℝ (OuterWeightRowEuclideanSpace r)) :
    ∑ i : Fin r, ‖outerWeightNormalProjection r V
      (EuclideanSpace.basisFun (Fin r) ℝ i)‖ ^ 2 = (Module.finrank ℝ Vᗮ : ℝ) := by
  let _ : CompleteSpace (Vᗮ) := FiniteDimensional.complete ℝ (Vᗮ)
  have htrace :
      LinearMap.trace ℝ (OuterWeightRowEuclideanSpace r) ((Vᗮ).starProjection.toLinearMap) =
        (Module.finrank ℝ Vᗮ : ℝ) := by
    have hidempotent : IsIdempotentElem (Vᗮ).starProjection.toLinearMap :=
      ContinuousLinearMap.IsIdempotentElem.toLinearMap
        (Vᗮ).isIdempotentElem_starProjection
    have hprojection : LinearMap.IsProj
        (LinearMap.range (Vᗮ).starProjection.toLinearMap)
        (Vᗮ).starProjection.toLinearMap :=
      LinearMap.IsIdempotentElem.isProj_range (Vᗮ).starProjection.toLinearMap hidempotent
    have hrange : LinearMap.range (Vᗮ).starProjection.toLinearMap = Vᗮ :=
      Submodule.range_starProjection (Vᗮ)
    calc
      LinearMap.trace ℝ (OuterWeightRowEuclideanSpace r) ((Vᗮ).starProjection.toLinearMap) =
          (Module.finrank ℝ (LinearMap.range (Vᗮ).starProjection.toLinearMap) : ℝ) :=
        hprojection.trace
      _ = (Module.finrank ℝ Vᗮ : ℝ) := by rw [hrange]
  calc
    ∑ i : Fin r, ‖outerWeightNormalProjection r V
        (EuclideanSpace.basisFun (Fin r) ℝ i)‖ ^ 2 =
        ∑ i : Fin r, inner ℝ ((Vᗮ).starProjection
          (EuclideanSpace.basisFun (Fin r) ℝ i))
          (EuclideanSpace.basisFun (Fin r) ℝ i) := by
            apply Finset.sum_congr rfl
            intro i _
            exact norm_sq_outerWeightNormalProjection_basisFun_eq_inner r V i
    _ = ∑ i : Fin r, inner ℝ (EuclideanSpace.basisFun (Fin r) ℝ i)
        ((Vᗮ).starProjection (EuclideanSpace.basisFun (Fin r) ℝ i)) := by
          apply Finset.sum_congr rfl
          intro i _
          exact real_inner_comm _ _
    _ = LinearMap.trace ℝ (OuterWeightRowEuclideanSpace r)
        ((Vᗮ).starProjection.toLinearMap) := by
          symm
          change LinearMap.trace ℝ (OuterWeightRowEuclideanSpace r)
              ((Vᗮ).starProjection.toLinearMap) =
            ∑ i, inner ℝ (EuclideanSpace.basisFun (Fin r) ℝ i)
              ((Vᗮ).starProjection.toLinearMap (EuclideanSpace.basisFun (Fin r) ℝ i))
          rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin r) ℝ)]
    _ = (Module.finrank ℝ Vᗮ : ℝ) := htrace

/-- If a subspace has dimension at most `d`, its orthogonal complement has at
least the remaining `r - d` dimensions. -/
theorem finrank_orthogonal_ge_sub_of_finrank_le
    (r d : ℕ) (V : Submodule ℝ (OuterWeightRowEuclideanSpace r))
    (hV : Module.finrank ℝ V ≤ d) :
    r - d ≤ Module.finrank ℝ Vᗮ := by
  have hdimension : Module.finrank ℝ V + Module.finrank ℝ Vᗮ = r := by
    simpa only [finrank_euclideanSpace_fin] using
      V.finrank_add_finrank_orthogonal
  omega

/-- The measurable hidden-Taylor phase leaves at least `r - (M + 1)` units of
normal coordinate mass at every environment.  This is deterministic, so it
can be combined later with a finite measurable atlas without any adaptive
coordinate selection. -/
theorem sum_norm_sq_outerWeightMatrixEnvironmentHiddenTaylorNormalProjection_basisFun_ge
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) :
    ((r - (M + 1) : ℕ) : ℝ) ≤
      ∑ i : Fin r, ‖outerWeightNormalProjection r
        (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e)
        (EuclideanSpace.basisFun (Fin r) ℝ i)‖ ^ 2 := by
  have hphase := finrank_outerWeightMatrixEnvironmentHiddenTaylorSubspace_le n r M e
  have hnormal := finrank_orthogonal_ge_sub_of_finrank_le r (M + 1)
    (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e) hphase
  rw [sum_norm_sq_outerWeightNormalProjection_basisFun_eq_finrank_orthogonal]
  exact_mod_cast hnormal

/-- A bounded finite family whose total mass is above `r / 2 + 2` has at least
five entries strictly above `1 / 2`.  This is the only pigeonhole estimate
needed for the normal-coordinate chart construction. -/
theorem five_le_card_filter_half_lt_of_sum_gt
    {r : ℕ} (q : Fin r → ℝ) (hupper : ∀ i, q i ≤ 1)
    (hsum : (r : ℝ) / 2 + 2 < ∑ i, q i) :
    5 ≤ (Finset.univ.filter fun i ↦ (1 / 2 : ℝ) < q i).card := by
  classical
  let S : Finset (Fin r) := Finset.univ.filter fun i ↦ (1 / 2 : ℝ) < q i
  let T : Finset (Fin r) := Finset.univ.filter fun i ↦ ¬ (1 / 2 : ℝ) < q i
  by_contra hfive
  have hS : S.card ≤ 4 := by
    change ¬ 5 ≤ S.card at hfive
    omega
  have hpartition : S.card + T.card = r := by
    simpa only [S, T, Finset.card_univ, Fintype.card_fin] using
      (Finset.card_filter_add_card_filter_not
        (s := Finset.univ) (fun i : Fin r ↦ (1 / 2 : ℝ) < q i))
  have hSsum : (∑ i ∈ S, q i) ≤ (S.card : ℝ) := by
    calc
      (∑ i ∈ S, q i) ≤ ∑ _i ∈ S, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        exact hupper i
      _ = (S.card : ℝ) := by simp
  have hTsum : (∑ i ∈ T, q i) ≤ (T.card : ℝ) / 2 := by
    calc
      (∑ i ∈ T, q i) ≤ ∑ _i ∈ T, (1 / 2 : ℝ) := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' : ¬ (1 / 2 : ℝ) < q i := by
          simpa only [T, Finset.mem_filter, Finset.mem_univ, true_and] using hi
        exact le_of_not_gt hi'
      _ = (T.card : ℝ) / 2 := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        ring
  have htotal : ∑ i, q i ≤ (S.card : ℝ) + (T.card : ℝ) / 2 := by
    calc
      ∑ i, q i = (∑ i ∈ S, q i) + ∑ i ∈ T, q i := by
        simpa only [S, T] using
          (Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun i : Fin r ↦ (1 / 2 : ℝ) < q i) q).symm
      _ ≤ (S.card : ℝ) + (T.card : ℝ) / 2 := add_le_add hSsum hTsum
  have hSreal : (S.card : ℝ) ≤ 4 := by exact_mod_cast hS
  have hpartitionReal : (S.card : ℝ) + (T.card : ℝ) = (r : ℝ) := by
    exact_mod_cast hpartition
  have htotal' : ∑ i, q i ≤ (r : ℝ) / 2 + 2 := by nlinarith
  exact (not_lt_of_ge htotal') hsum

/-- The normal projection of each standard coordinate has squared norm at
most one. -/
theorem norm_sq_outerWeightNormalProjection_basisFun_le_one
    (r : ℕ) (V : Submodule ℝ (OuterWeightRowEuclideanSpace r)) (i : Fin r) :
    ‖outerWeightNormalProjection r V (EuclideanSpace.basisFun (Fin r) ℝ i)‖ ^ 2 ≤ 1 := by
  let _ : CompleteSpace (Vᗮ) := FiniteDimensional.complete ℝ (Vᗮ)
  have hnorm : ‖EuclideanSpace.basisFun (Fin r) ℝ i‖ = 1 :=
    (EuclideanSpace.basisFun (Fin r) ℝ).norm_eq_one i
  have hcontract := (Vᗮ).norm_starProjection_apply_le
    (EuclideanSpace.basisFun (Fin r) ℝ i)
  rw [hnorm] at hcontract
  change ‖(Vᗮ).starProjection (EuclideanSpace.basisFun (Fin r) ℝ i)‖ ^ 2 ≤ 1
  simpa using ((sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr hcontract)

/-- When the width exceeds twice the phase dimension plus the five-chart
reserve, five distinct coordinate covectors have a uniform normal floor.
The selected tuple is a pointwise finite witness only; later probability
arguments must partition by this finite set of fixed tuples. -/
theorem exists_injective_outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinates
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r)
    (hrank : 2 * (M + 3) < r) :
    ∃ a : Fin 5 → Fin r, Function.Injective a ∧ ∀ i,
      (1 / 2 : ℝ) < ‖outerWeightNormalProjection r
        (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e)
        (EuclideanSpace.basisFun (Fin r) ℝ (a i))‖ ^ 2 := by
  let V := outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e
  have hmass : ((r - (M + 1) : ℕ) : ℝ) ≤
      ∑ i : Fin r, ‖outerWeightNormalProjection r V
        (EuclideanSpace.basisFun (Fin r) ℝ i)‖ ^ 2 := by
    simpa only [V] using
      sum_norm_sq_outerWeightMatrixEnvironmentHiddenTaylorNormalProjection_basisFun_ge n r M e
  have hphase : M + 1 ≤ r := by omega
  have hrankReal : (2 : ℝ) * ((M : ℝ) + 3) < (r : ℝ) := by
    exact_mod_cast hrank
  have hmassStrict : (r : ℝ) / 2 + 2 < ((r - (M + 1) : ℕ) : ℝ) := by
    rw [Nat.cast_sub hphase]
    norm_num
    nlinarith
  have hcard : 5 ≤ (Finset.univ.filter fun i : Fin r ↦ (1 / 2 : ℝ) <
      ‖outerWeightNormalProjection r V (EuclideanSpace.basisFun (Fin r) ℝ i)‖ ^ 2).card := by
    apply five_le_card_filter_half_lt_of_sum_gt
    · intro i
      exact norm_sq_outerWeightNormalProjection_basisFun_le_one r V i
    · exact lt_of_lt_of_le hmassStrict hmass
  let S : Finset (Fin r) := Finset.univ.filter fun i ↦ (1 / 2 : ℝ) <
    ‖outerWeightNormalProjection r V (EuclideanSpace.basisFun (Fin r) ℝ i)‖ ^ 2
  change 5 ≤ S.card at hcard
  refine ⟨S.orderEmbOfCardLe hcard, (S.orderEmbOfCardLe hcard).injective, ?_⟩
  intro i
  simpa only [S] using
    (Finset.mem_filter.mp (S.orderEmbOfCardLe_mem hcard i)).2

end

end MMNNTrain
