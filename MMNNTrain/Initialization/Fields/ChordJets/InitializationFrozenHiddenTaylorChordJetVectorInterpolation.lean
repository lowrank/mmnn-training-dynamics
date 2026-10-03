import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetVectorUniformC1
import MMNNTrain.Model.MathematicalAdapters.CompactifiedChordFiniteGrid

/-!
# Width-free interpolation of the sampled normal chord field

The full chart Hilbert norm controls the Euclidean output vector along each
coordinate of the compactified chord chart. The mean value theorem then gives
an endpoint modulus with no factor depending on output width.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- The sampled output vector has the vector of left chart jets as derivative. -/
theorem hasDerivAt_frozenChordSampledNormalJet_vector_left
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target)
    (x : EuclideanSpace ℝ (Fin n × Fin r)) (u v : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ (WithLp.toLp 2 (fun i : Fin r ↦
        frozenChordSampledNormalJet (M := M) fixed e A target x i 0 (t, v)) :
        EuclideanSpace ℝ (Fin r)))
      (WithLp.toLp 2 (fun i : Fin r ↦
        frozenChordSampledNormalJet (M := M) fixed e A target x i 1 (u, v))) u := by
  have hpi : HasDerivAt
      (fun t : ℝ ↦ fun i : Fin r ↦
        frozenChordSampledNormalJet (M := M) fixed e A target x i 0 (t, v))
      (fun i : Fin r ↦
        frozenChordSampledNormalJet (M := M) fixed e A target x i 1 (u, v)) u :=
    hasDerivAt_pi.mpr (fun i ↦
      (frozenChordSampledNormalJet_jet3Mixed (M := M)
        fixed hn hfrequency e A target htarget x i).jet3.zero_left u v)
  convert (PiLp.hasFDerivAt_toLp (p := 2) (𝕜 := ℝ)
    (fun i : Fin r ↦ frozenChordSampledNormalJet (M := M)
      fixed e A target x i 0 (u, v))).comp_hasDerivAt u hpi using 1 <;> rfl

/-- The sampled output vector has the vector of right chart jets as derivative. -/
theorem hasDerivAt_frozenChordSampledNormalJet_vector_right
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target)
    (x : EuclideanSpace ℝ (Fin n × Fin r)) (u v : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ (WithLp.toLp 2 (fun i : Fin r ↦
        frozenChordSampledNormalJet (M := M) fixed e A target x i 0 (u, t)) :
        EuclideanSpace ℝ (Fin r)))
      (WithLp.toLp 2 (fun i : Fin r ↦
        frozenChordSampledNormalJet (M := M) fixed e A target x i 2 (u, v))) v := by
  have hpi : HasDerivAt
      (fun t : ℝ ↦ fun i : Fin r ↦
        frozenChordSampledNormalJet (M := M) fixed e A target x i 0 (u, t))
      (fun i : Fin r ↦
        frozenChordSampledNormalJet (M := M) fixed e A target x i 2 (u, v)) v :=
    hasDerivAt_pi.mpr (fun i ↦
      (frozenChordSampledNormalJet_jet3Mixed (M := M)
        fixed hn hfrequency e A target htarget x i).jet3.zero_right u v)
  convert (PiLp.hasFDerivAt_toLp (p := 2) (𝕜 := ℝ)
    (fun i : Fin r ↦ frozenChordSampledNormalJet (M := M)
      fixed e A target x i 0 (u, v))).comp_hasDerivAt v hpi using 1 <;> rfl

/-- The vector field is Lipschitz in the first endpoint on the compact chart. -/
theorem frozenChordSampledNormalJet_vector_left_lipschitz
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target)
    (x : EuclideanSpace ℝ (Fin n × Fin r))
    {u₁ u₂ v : ℝ} (hu₁ : u₁ ∈ Icc (-1 : ℝ) 1)
    (hu₂ : u₂ ∈ Icc (-1 : ℝ) 1) (hv : v ∈ Icc (-1 : ℝ) 1) :
    ‖(WithLp.toLp 2 (fun i : Fin r ↦
        frozenChordSampledNormalJet (M := M) fixed e A target x i 0 (u₂, v)) :
        EuclideanSpace ℝ (Fin r)) -
      (WithLp.toLp 2 (fun i : Fin r ↦
        frozenChordSampledNormalJet (M := M) fixed e A target x i 0 (u₁, v)) :
        EuclideanSpace ℝ (Fin r))‖ ≤
      9 * ‖frozenChordJetChartSynthesis (M := M)
        fixed hn hfrequency e A target htarget
          (chordJetNormalSourceProjection n r M e x)‖ * |u₂ - u₁| := by
  let C := 9 * ‖frozenChordJetChartSynthesis (M := M)
    fixed hn hfrequency e A target htarget
      (chordJetNormalSourceProjection n r M e x)‖
  have h := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t : ℝ ↦ (WithLp.toLp 2 (fun i : Fin r ↦
      frozenChordSampledNormalJet (M := M) fixed e A target x i 0 (t, v)) :
      EuclideanSpace ℝ (Fin r)))
    (f' := fun t : ℝ ↦ (WithLp.toLp 2 (fun i : Fin r ↦
      frozenChordSampledNormalJet (M := M) fixed e A target x i 1 (t, v)) :
      EuclideanSpace ℝ (Fin r)))
    (C := C)
    (fun t ht ↦ (hasDerivAt_frozenChordSampledNormalJet_vector_left
      fixed hn hfrequency e A target htarget x t v).hasDerivWithinAt)
    (fun t ht ↦ frozenChordSampledNormalJet_vector_uniformC1_le_chartSynthesis
      fixed hn hfrequency e A target htarget x ht hv 1 (Or.inr (Or.inl rfl)))
    hu₁ hu₂
  simpa only [Real.norm_eq_abs] using h

/-- The vector field is Lipschitz in the second endpoint on the compact chart. -/
theorem frozenChordSampledNormalJet_vector_right_lipschitz
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target)
    (x : EuclideanSpace ℝ (Fin n × Fin r))
    {u v₁ v₂ : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1)
    (hv₁ : v₁ ∈ Icc (-1 : ℝ) 1) (hv₂ : v₂ ∈ Icc (-1 : ℝ) 1) :
    ‖(WithLp.toLp 2 (fun i : Fin r ↦
        frozenChordSampledNormalJet (M := M) fixed e A target x i 0 (u, v₂)) :
        EuclideanSpace ℝ (Fin r)) -
      (WithLp.toLp 2 (fun i : Fin r ↦
        frozenChordSampledNormalJet (M := M) fixed e A target x i 0 (u, v₁)) :
        EuclideanSpace ℝ (Fin r))‖ ≤
      9 * ‖frozenChordJetChartSynthesis (M := M)
        fixed hn hfrequency e A target htarget
          (chordJetNormalSourceProjection n r M e x)‖ * |v₂ - v₁| := by
  let C := 9 * ‖frozenChordJetChartSynthesis (M := M)
    fixed hn hfrequency e A target htarget
      (chordJetNormalSourceProjection n r M e x)‖
  have h := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t : ℝ ↦ (WithLp.toLp 2 (fun i : Fin r ↦
      frozenChordSampledNormalJet (M := M) fixed e A target x i 0 (u, t)) :
      EuclideanSpace ℝ (Fin r)))
    (f' := fun t : ℝ ↦ (WithLp.toLp 2 (fun i : Fin r ↦
      frozenChordSampledNormalJet (M := M) fixed e A target x i 2 (u, t)) :
      EuclideanSpace ℝ (Fin r)))
    (C := C)
    (fun t ht ↦ (hasDerivAt_frozenChordSampledNormalJet_vector_right
      fixed hn hfrequency e A target htarget x u t).hasDerivWithinAt)
    (fun t ht ↦ frozenChordSampledNormalJet_vector_uniformC1_le_chartSynthesis
      fixed hn hfrequency e A target htarget x hu ht 2 (Or.inr (Or.inr rfl)))
    hv₁ hv₂
  simpa only [Real.norm_eq_abs] using h

/-- A width-free two-endpoint modulus for the entire projected output vector. -/
theorem frozenChordSampledNormalJet_vector_endpoint_lipschitz
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target)
    (x : EuclideanSpace ℝ (Fin n × Fin r))
    {p q : ℝ × ℝ} (hp₁ : p.1 ∈ Icc (-1 : ℝ) 1)
    (hp₂ : p.2 ∈ Icc (-1 : ℝ) 1)
    (hq₁ : q.1 ∈ Icc (-1 : ℝ) 1)
    (hq₂ : q.2 ∈ Icc (-1 : ℝ) 1) :
    ‖(WithLp.toLp 2 (fun i : Fin r ↦
        frozenChordSampledNormalJet (M := M) fixed e A target x i 0 p) :
        EuclideanSpace ℝ (Fin r)) -
      (WithLp.toLp 2 (fun i : Fin r ↦
        frozenChordSampledNormalJet (M := M) fixed e A target x i 0 q) :
        EuclideanSpace ℝ (Fin r))‖ ≤
      9 * ‖frozenChordJetChartSynthesis (M := M)
        fixed hn hfrequency e A target htarget
          (chordJetNormalSourceProjection n r M e x)‖ *
        (|p.1 - q.1| + |p.2 - q.2|) := by
  let F (s : ℝ × ℝ) : EuclideanSpace ℝ (Fin r) :=
    WithLp.toLp 2 (fun i : Fin r ↦
      frozenChordSampledNormalJet (M := M) fixed e A target x i 0 s)
  let C := 9 * ‖frozenChordJetChartSynthesis (M := M)
    fixed hn hfrequency e A target htarget
      (chordJetNormalSourceProjection n r M e x)‖
  have hleft : ‖F p - F (q.1, p.2)‖ ≤ C * |p.1 - q.1| := by
    exact frozenChordSampledNormalJet_vector_left_lipschitz
      fixed hn hfrequency e A target htarget x hq₁ hp₁ hp₂
  have hright : ‖F (q.1, p.2) - F q‖ ≤ C * |p.2 - q.2| := by
    exact frozenChordSampledNormalJet_vector_right_lipschitz
      fixed hn hfrequency e A target htarget x hq₁ hq₂ hp₂
  change ‖F p - F q‖ ≤ C * (|p.1 - q.1| + |p.2 - q.2|)
  calc
    ‖F p - F q‖ = ‖(F p - F (q.1, p.2)) + (F (q.1, p.2) - F q)‖ := by
      congr 1; abel
    _ ≤ ‖F p - F (q.1, p.2)‖ + ‖F (q.1, p.2) - F q‖ := norm_add_le _ _
    _ ≤ C * |p.1 - q.1| + C * |p.2 - q.2| := add_le_add hleft hright
    _ = C * (|p.1 - q.1| + |p.2 - q.2|) := by ring

/-- Every chart point has a finite-grid point approximating the full output
vector with the same width-free Hilbert-controlled modulus. -/
theorem frozenChordSampledNormalJet_vector_endpoint_grid_interpolation
    {n r M N : ℕ} (fixed : FixedParameters n r) (hn : 0 < n) (hN : 0 < N)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target)
    (x : EuclideanSpace ℝ (Fin n × Fin r))
    {p : ℝ × ℝ} (hp₁ : p.1 ∈ Icc (-1 : ℝ) 1)
    (hp₂ : p.2 ∈ Icc (-1 : ℝ) 1) :
    ∃ q ∈ compactifiedChordEndpointGrid N,
      q.1 ∈ Icc (-1 : ℝ) 1 ∧ q.2 ∈ Icc (-1 : ℝ) 1 ∧
      ‖(WithLp.toLp 2 (fun i : Fin r ↦
          frozenChordSampledNormalJet (M := M) fixed e A target x i 0 p) :
          EuclideanSpace ℝ (Fin r)) -
        (WithLp.toLp 2 (fun i : Fin r ↦
          frozenChordSampledNormalJet (M := M) fixed e A target x i 0 q) :
          EuclideanSpace ℝ (Fin r))‖ ≤
        9 * ‖frozenChordJetChartSynthesis (M := M)
          fixed hn hfrequency e A target htarget
            (chordJetNormalSourceProjection n r M e x)‖ * (4 / N) := by
  obtain ⟨q, hq, hq₁, hq₂, hdist⟩ :=
    compactifiedChordEndpointGrid_covers hN p.1 hp₁ p.2 hp₂
  refine ⟨q, hq, hq₁, hq₂, ?_⟩
  exact (frozenChordSampledNormalJet_vector_endpoint_lipschitz
    fixed hn hfrequency e A target htarget x hp₁ hp₂ hq₁ hq₂).trans
      (mul_le_mul_of_nonneg_left hdist (by positivity))

/-- Fixed-grid Euclidean normal margins extend to all compactified chords
under the width-free sampled-jet mesh error. -/
theorem frozenChordSampledNormalJet_vector_uniformLower_of_grid
    {n r M N : ℕ} (fixed : FixedParameters n r) (hn : 0 < n) (hN : 0 < N)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target)
    (x : EuclideanSpace ℝ (Fin n × Fin r))
    {lower margin : ℝ}
    (hgrid : ∀ q ∈ compactifiedChordEndpointGrid N,
      lower ≤ ‖(WithLp.toLp 2 (fun i : Fin r ↦
        frozenChordSampledNormalJet (M := M) fixed e A target x i 0 q) :
        EuclideanSpace ℝ (Fin r))‖)
    (hmesh : 9 * ‖frozenChordJetChartSynthesis (M := M)
      fixed hn hfrequency e A target htarget
        (chordJetNormalSourceProjection n r M e x)‖ * (4 / N) ≤ lower - margin)
    {p : ℝ × ℝ} (hp₁ : p.1 ∈ Icc (-1 : ℝ) 1)
    (hp₂ : p.2 ∈ Icc (-1 : ℝ) 1) :
    margin ≤ ‖(WithLp.toLp 2 (fun i : Fin r ↦
      frozenChordSampledNormalJet (M := M) fixed e A target x i 0 p) :
      EuclideanSpace ℝ (Fin r))‖ := by
  obtain ⟨q, hq, _hq₁, _hq₂, hclose⟩ :=
    frozenChordSampledNormalJet_vector_endpoint_grid_interpolation
      fixed hn hN hfrequency e A target htarget x hp₁ hp₂
  let F (s : ℝ × ℝ) : EuclideanSpace ℝ (Fin r) :=
    WithLp.toLp 2 (fun i : Fin r ↦
      frozenChordSampledNormalJet (M := M) fixed e A target x i 0 s)
  have htriangle : ‖F q‖ ≤ ‖F p‖ + ‖F p - F q‖ := by
    calc
      ‖F q‖ = ‖F p + (F q - F p)‖ := by congr 1; abel
      _ ≤ ‖F p‖ + ‖F q - F p‖ := norm_add_le _ _
      _ = ‖F p‖ + ‖F p - F q‖ := by rw [norm_sub_rev]
  change ‖F p - F q‖ ≤ _ at hclose
  change margin ≤ ‖F p‖
  linarith [hgrid q hq]

#print axioms frozenChordSampledNormalJet_vector_endpoint_lipschitz
#print axioms frozenChordSampledNormalJet_vector_endpoint_grid_interpolation
#print axioms frozenChordSampledNormalJet_vector_uniformLower_of_grid

end

end MMNNTrain
