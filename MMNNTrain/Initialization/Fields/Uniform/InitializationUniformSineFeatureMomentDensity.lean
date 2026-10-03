import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureMomentAlgebra

/-!
Topological propagation of tensor-moment annihilation.

The preceding module handles finite polynomials.  Here, continuity of a
linear functional and Stone--Weierstrass density extend that conclusion to
every continuous source function on the compact training interval.
-/

namespace MMNNTrain

noncomputable section

/-- A continuous linear functional that vanishes on the compact-box
coordinate algebra vanishes on all continuous functions on the training
interval. -/
theorem ContinuousLinearMap.apply_eq_zero_of_apply_eq_zero_on_uniformSineFeatureBoxCoordinate_adjoin
    (L : C(Set.Icc (-1 : ℝ) 1, ℝ) →L[ℝ] ℝ)
    (hvanish : ∀ g : C(Set.Icc (-1 : ℝ) 1, ℝ),
      g ∈ Algebra.adjoin ℝ
        ({uniformSineFeatureBoxCoordinateUnitInterval} : Set C(Set.Icc (-1 : ℝ) 1, ℝ)) →
      L g = 0)
    (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    L f = 0 := by
  by_cases hLzero : L = 0
  · simp [hLzero]
  by_contra hLf
  have hLnormpos : 0 < ‖L‖ := by
    have hnormne : ‖L‖ ≠ 0 := by
      intro hnorm
      exact hLzero ((ContinuousLinearMap.opNorm_zero_iff L).mp hnorm)
    exact lt_of_le_of_ne (norm_nonneg L) (Ne.symm hnormne)
  have hLfnormpos : 0 < ‖L f‖ := norm_pos_iff.mpr hLf
  let epsilon : ℝ := ‖L f‖ / (2 * ‖L‖)
  have hepsilon : 0 < epsilon := by
    dsimp only [epsilon]
    positivity
  obtain ⟨g, hnear⟩ :=
    exists_mem_uniformSineFeatureBoxCoordinateUnitInterval_adjoin_near f hepsilon
  have hLg : L (g : C(Set.Icc (-1 : ℝ) 1, ℝ)) = 0 := hvanish g g.property
  have hnear' : ‖f - (g : C(Set.Icc (-1 : ℝ) 1, ℝ))‖ < epsilon := by
    simpa only [norm_sub_rev] using hnear
  have hbound : ‖L (f - (g : C(Set.Icc (-1 : ℝ) 1, ℝ)) )‖ ≤
      ‖L‖ * ‖f - (g : C(Set.Icc (-1 : ℝ) 1, ℝ))‖ :=
    L.le_opNorm _
  have hstrict : ‖L‖ * ‖f - (g : C(Set.Icc (-1 : ℝ) 1, ℝ))‖ < ‖L f‖ / 2 := by
    calc
      ‖L‖ * ‖f - (g : C(Set.Icc (-1 : ℝ) 1, ℝ))‖ < ‖L‖ * epsilon :=
        mul_lt_mul_of_pos_left hnear' hLnormpos
      _ = ‖L f‖ / 2 := by
        dsimp only [epsilon]
        field_simp [hLnormpos.ne']
  have hrewrite : ‖L f‖ = ‖L (f - (g : C(Set.Icc (-1 : ℝ) 1, ℝ)) )‖ := by
    rw [L.map_sub, hLg, sub_zero]
  rw [← hrewrite] at hbound
  linarith

/-- Vanishing of every tensor power of the compact-box coordinate forces a
continuous linear functional to vanish on every continuous source function. -/
theorem ContinuousLinearMap.apply_eq_zero_of_apply_pow_eq_zero_uniformSineFeatureBoxCoordinate
    (L : C(Set.Icc (-1 : ℝ) 1, ℝ) →L[ℝ] ℝ)
    (hpow : ∀ m : ℕ, L (uniformSineFeatureBoxCoordinateUnitInterval ^ m) = 0)
    (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    L f = 0 := by
  apply MMNNTrain.ContinuousLinearMap.apply_eq_zero_of_apply_eq_zero_on_uniformSineFeatureBoxCoordinate_adjoin L
  intro g hg
  exact MMNNTrain.LinearMap.apply_eq_zero_on_uniformSineFeatureBoxCoordinate_adjoin_of_apply_pow_eq_zero
    L.toLinearMap hpow g hg

end

end MMNNTrain
